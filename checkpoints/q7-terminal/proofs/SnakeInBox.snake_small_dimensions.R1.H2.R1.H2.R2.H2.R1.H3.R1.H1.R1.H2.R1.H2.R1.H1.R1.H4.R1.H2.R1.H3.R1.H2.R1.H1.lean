import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 48933166587913)) (.fork (leaf 39729766433) (leaf 466329117457))) (.fork (.fork (leaf 131404458746023) (leaf 4407807)) (.fork (leaf 747768376060085868192602603558) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 4506053) (leaf 52615184480))) (.fork (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216)) (.fork (leaf 97318524526761) (leaf 4210995))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 54516201) (leaf 4588023)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (.fork (leaf 105014166282395) (leaf 1064700371882249584611865772078)) (.fork (leaf 141304358904001) (leaf 87421576536091)))) (.fork (.fork (.fork (leaf 56318661) (leaf 4391265)) (.fork (leaf 689) (leaf 123709890961569))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 440421933773) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 34636831121435) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))))) :=
  ⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 69825498701911) (leaf 53328528793625)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 67627146567755) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 4522401)))) (.fork (.fork (.fork (leaf 4506029) (leaf 96211495673899)) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 88520954880137)) (.fork (leaf 4506097) (leaf 470893077275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4292893) (leaf 4243787)))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 28039358603267)) (.fork (leaf 141304358510783) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 53330676293657) (leaf 114912723574861)))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 119310502109321)) (.fork (leaf 56367819) (leaf 124801751244899))))) :=
  ⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 140204578889951)) (.fork (leaf 96214717030447) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 123708011454609) (leaf 99513654485029)) (.fork (leaf 52228882915343) (leaf 1109271653573455062324326170688))))) :=
  ⟨⟨⟨(monoC true 9 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 137996964618299) (leaf 4424185)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) :=
  ⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 112706183635021) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 35738356211743))) (.fork (.fork (leaf 4587973) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 53565813))))) :=
  ⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 16480603444543774819) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))) (.fork (.fork (leaf 58384665) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))))) :=
  ⟨⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 4473237))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 623) (leaf 92918464454791)))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 121510062301325)) (.fork (leaf 4358513) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)) (.fork (leaf 4210971) (leaf 106115691372719))))) :=
  ⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 444985893593))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 4391295)))) (.fork (.fork (.fork (leaf 4276505) (leaf 457201197817)) (.fork (leaf 647) (leaf 136905641205941))) (.fork (.fork (leaf 57662313) (leaf 4473267)) (.fork (leaf 575) (leaf 1168683104938148213610415063128))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 70926889607261)) (.fork (leaf 61029808365639) (leaf 50601672770))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))) (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4489725)) (.fork (leaf 96214716899371) (leaf 4211071)))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53823291506)) (.fork (leaf 1005271995260933923337441165334) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 4588017)) (.fork (leaf 57613155) (leaf 132503030833297))))) :=
  ⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509359501333) (.fork (leaf 136904298930329) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 4325697) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 123709085556881))) (.fork (.fork (leaf 137997098901619) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 124801482776611)))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 70927023611969)) (.fork (leaf 132506789388457) (leaf 136901614297269))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (.fork (leaf 101716972740661) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 4506001)) (.fork (leaf 593) (leaf 4276533)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 747768374289135386171611070478) (leaf 70926889525345))) (.fork (.fork (leaf 16079778123998781467) (leaf 458812007165)) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 141302345244833))) (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 80823433846787) (leaf 69826572574767))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 56531679)) (.fork (leaf 4309265) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 54532587) (leaf 114912858284177)) (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 56631493189671) (leaf 55401045))) (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 141304358772929) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 4325759) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 1247920940039705215139034103928) (leaf 128104447402121))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701))) (.fork (.fork (leaf 52822711) (leaf 35736342749201)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 53331750412361)) (.fork (leaf 4538785) (leaf 58006419)))) (.fork (.fork (.fork (leaf 4440573) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332690018385) (leaf 639))) (.fork (.fork (leaf 35737953542169) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 4440557) (leaf 45631544647683)) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 4358525)) (.fork (leaf 121510330736837) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 110512261111943))) (.fork (.fork (leaf 53330676293649) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (leaf 141304224555201)))) (.fork (.fork (.fork (leaf 4342043) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 70927023743073) (leaf 85214231765019)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653))) (.fork (.fork (leaf 67624193450011) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 134705544077493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171))) (.fork (.fork (leaf 30238650343447) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203)))) (.fork (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 103915996749877)) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4456943)) (.fork (leaf 96218475782191) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 69823350956087)) (.fork (leaf 53331750412365) (leaf 140204444672231)))) (.fork (.fork (.fork (leaf 4456865) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 34637770743823) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 123710025162911) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 136903762026697)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 463241732871))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 4522389) (leaf 55433817))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 435857973953) (leaf 121510062301261))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 822053845287149898848545570828) (leaf 57269049))) (.fork (.fork (leaf 141304224751809) (leaf 35737416605713)) (.fork (leaf 4260225) (leaf 4243739)))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96218744414255) (.fork (leaf 141304358985919) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 52228882915351))) (.fork (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 54431396159491))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55024167) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 58384727) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 452771472107)) (.fork (leaf 69825498701855) (leaf 121510062301381))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 1064700371882245078263190896686) (leaf 141304358969537))))) :=
  ⟨⟨⟨(monoC true 13 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 4342113) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 99513654485043) (leaf 136903761928345)) (.fork (leaf 16223910910703919227) (leaf 102814740209691)))) (.fork (.fork (.fork (leaf 56711925) (leaf 46732801155093)) (.fork (leaf 47245819920) (leaf 4358465))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 70927023825007) (leaf 4440517))) (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 136903762043081) (leaf 18143888236557))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 4276553) (leaf 138004481728683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 85216110813211)) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173)))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 39192829977)) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95110776053773) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 136904298930389))) (.fork (.fork (leaf 89619526868995) (leaf 51129237069837)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4456929) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 4440469) (leaf 55417431)) (.fork (leaf 24740957921293) (leaf 41743278143))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112)) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 4456911))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 141300197744801))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4972590) (leaf 53328528793617))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (.fork (leaf 141304358969585) (leaf 136905775325399)) (.fork (leaf 70926084087873) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 679) (leaf 54155709)) (.fork (leaf 136905775440055) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 846815668756404478836625522758)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 123708011454623)) (.fork (leaf 13745036271621) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 4342045)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 29139004497941) (leaf 4292929)) (.fork (leaf 127008962797667) (leaf 54712833))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 58384687))) (.fork (.fork (leaf 4391293) (leaf 48930482233367)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 136904298930391)) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 140200686117023) (leaf 124801482776643)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 140204578824415))) (.fork (.fork (leaf 70927023743041) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 43891023967)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 441898509007)) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4473305)) (.fork (leaf 140203773255855) (leaf 47830836387863))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702859460661) (.fork (leaf 139103322218709) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 48932092846089)) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 140202833862863)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 4243741) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 4440571) (leaf 121510330671253))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060)) (.fork (leaf 130306155323469) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 136904835915945) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 56875785) (leaf 46734412161093))))) :=
  ⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 68727732084829))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4440501) (leaf 35736342732825))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 1064700371882249584611597336622) (leaf 53332287234073))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 106115557138605) (leaf 4366867)))) (.fork (.fork (.fork (leaf 46173003905) (leaf 69823216607263)) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 643) (leaf 53762445))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4571559) (leaf 58384705)) (.fork (leaf 62129454243913) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 99517815234611) (leaf 51129505521691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917))) (.fork (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 85218258296859) (leaf 136904835899561))) (.fork (.fork (leaf 458677773053) (leaf 871577492225609516479219892256)) (.fork (leaf 657) (leaf 33538661785629))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 585))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 48933166587913)) (.fork (leaf 39729766433) (leaf 466329117457))) (.fork (.fork (leaf 131404458746023) (leaf 4407807)) (.fork (leaf 747768376060085868192602603558) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 4506053) (leaf 52615184480))) (.fork (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216)) (.fork (leaf 97318524526761) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 54516201) (leaf 4588023)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 130303738617901) (leaf 121510599237829)) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 1000319630567095617528907464724) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (.fork (leaf 105014166282395) (leaf 1064700371882249584611865772078)) (.fork (leaf 141304358904001) (leaf 87421576536091)))) (.fork (.fork (.fork (leaf 56318661) (leaf 4391265)) (.fork (leaf 689) (leaf 123709890961569))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 440421933773) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 34636831121435) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 69825498701911) (leaf 53328528793625)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 67627146567755) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 4522401)))) (.fork (.fork (.fork (leaf 4506029) (leaf 96211495673899)) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 88520954880137)) (.fork (leaf 4506097) (leaf 470893077275))))) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 99509627953203))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4292893) (leaf 4243787)))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 28039358603267)) (.fork (leaf 141304358510783) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 53330676293657) (leaf 114912723574861)))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 119310502109321)) (.fork (leaf 56367819) (leaf 124801751244899))))) (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 140204578889951)) (.fork (leaf 96214717030447) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 123708011454609) (leaf 99513654485029)) (.fork (leaf 52228882915343) (leaf 1109271653573455062324326170688)))))) (.fork (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 137996964618299) (leaf 4424185)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 112706183635021) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 35738356211743))) (.fork (.fork (leaf 4587973) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 53565813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 16480603444543774819) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))) (.fork (.fork (leaf 58384665) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))))) (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 4473237))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 623) (leaf 92918464454791)))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 121510062301325)) (.fork (leaf 4358513) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)) (.fork (leaf 4210971) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 444985893593))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 4391295)))) (.fork (.fork (.fork (leaf 4276505) (leaf 457201197817)) (.fork (leaf 647) (leaf 136905641205941))) (.fork (.fork (leaf 57662313) (leaf 4473267)) (.fork (leaf 575) (leaf 1168683104938148213610415063128))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (.fork (leaf 95115071037453) (leaf 70926889607261)) (.fork (leaf 61029808365639) (leaf 50601672770))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))) (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729))))) (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4489725)) (.fork (leaf 96214716899371) (leaf 4211071)))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53823291506)) (.fork (leaf 1005271995260933923337441165334) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 4588017)) (.fork (leaf 57613155) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 99509359501333) (.fork (leaf 136904298930329) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 4325697) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 123709085556881))) (.fork (.fork (leaf 137997098901619) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 437334549187))))) (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 124801482776611)))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 70927023611969)) (.fork (leaf 132506789388457) (leaf 136901614297269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (.fork (leaf 101716972740661) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 4506001)) (.fork (leaf 593) (leaf 4276533)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 747768374289135386171611070478) (leaf 70926889525345))) (.fork (.fork (leaf 16079778123998781467) (leaf 458812007165)) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))))) (.fork (.fork (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 141302345244833))) (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 80823433846787) (leaf 69826572574767))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 56531679)) (.fork (leaf 4309265) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 54532587) (leaf 114912858284177)) (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 56631493189671) (leaf 55401045))) (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 35736342732817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724033613) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 141304358772929) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 4325759) (leaf 54494462076))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 569) (leaf 99509627953173)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347)))))) (.fork (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 1247920940039705215139034103928) (leaf 128104447402121))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701))) (.fork (.fork (leaf 52822711) (leaf 35736342749201)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 53331750412361)) (.fork (leaf 4538785) (leaf 58006419)))) (.fork (.fork (.fork (leaf 4440573) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332690018385) (leaf 639))) (.fork (.fork (leaf 35737953542169) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 4440557) (leaf 45631544647683)) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 4358525)) (.fork (leaf 121510330736837) (leaf 51944013910))))) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 110512261111943))) (.fork (.fork (leaf 53330676293649) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (leaf 141304224555201)))) (.fork (.fork (.fork (leaf 4342043) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 140204578889919)) (.fork (leaf 70927023743073) (leaf 85214231765019)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653))) (.fork (.fork (leaf 67624193450011) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 134705544077493))))) (.fork (.fork (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171))) (.fork (.fork (leaf 30238650343447) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203)))) (.fork (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 103915996749877)) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4456943)) (.fork (leaf 96218475782191) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 69823350956087)) (.fork (leaf 53331750412365) (leaf 140204444672231)))) (.fork (.fork (.fork (leaf 4456865) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 34637770743823) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)))))) (.fork (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 123710025162911) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 136903762026697)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 463241732871))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 4522389) (leaf 55433817))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 435857973953) (leaf 121510062301261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 822053845287149898848545570828) (leaf 57269049))) (.fork (.fork (leaf 141304224751809) (leaf 35737416605713)) (.fork (leaf 4260225) (leaf 4243739)))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))))) (.fork (.fork (.fork (leaf 96218744414255) (.fork (leaf 141304358985919) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 52228882915351))) (.fork (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 55024167) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 58384727) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 452771472107)) (.fork (leaf 69825498701855) (leaf 121510062301381))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 1064700371882245078263190896686) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 4342113) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 99513654485043) (leaf 136903761928345)) (.fork (leaf 16223910910703919227) (leaf 102814740209691)))) (.fork (.fork (.fork (leaf 56711925) (leaf 46732801155093)) (.fork (leaf 47245819920) (leaf 4358465))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))))) (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 70927023825007) (leaf 4440517))) (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 136903762043081) (leaf 18143888236557))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 4276553) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 85216110813211)) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173)))) (.fork (.fork (.fork (leaf 134702322573365) (leaf 39192829977)) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776053773) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 136904298930389))) (.fork (.fork (leaf 89619526868995) (leaf 51129237069837)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4456929) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 138004481400955)))) (.fork (.fork (.fork (leaf 4243757) (leaf 1119166712108022117865006071876)) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 4440469) (leaf 55417431)) (.fork (leaf 24740957921293) (leaf 41743278143)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112)) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 4456911))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 141300197744801))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 452637237995))) (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4972590) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (.fork (leaf 141304358969585) (leaf 136905775325399)) (.fork (leaf 70926084087873) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 679) (leaf 54155709)) (.fork (leaf 136905775440055) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 846815668756404478836625522758)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 123708011454623)) (.fork (leaf 13745036271621) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 4342045)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 29139004497941) (leaf 4292929)) (.fork (leaf 127008962797667) (leaf 54712833))))) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 58384687))) (.fork (.fork (leaf 4391293) (leaf 48930482233367)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 136904298930391)) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 140200686117023) (leaf 124801482776643)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 140204578824415))) (.fork (.fork (leaf 70927023743041) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 43891023967)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 441898509007)) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4473305)) (.fork (leaf 140203773255855) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))))) (.fork (.fork (.fork (.fork (leaf 134702859460661) (.fork (leaf 139103322218709) (leaf 35736342749209))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))))) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 48932092846089)) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 140202833862863)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 4243741) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 4440571) (leaf 121510330671253))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060)) (.fork (leaf 130306155323469) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 136904835915945) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 56875785) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 68727732084829))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4440501) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 1064700371882249584611597336622) (leaf 53332287234073))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 106115557138605) (leaf 4366867)))) (.fork (.fork (.fork (leaf 46173003905) (leaf 69823216607263)) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 643) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4571559) (leaf 58384705)) (.fork (leaf 62129454243913) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 99517815234611) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917))) (.fork (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 85218258296859) (leaf 136904835899561))) (.fork (.fork (leaf 458677773053) (leaf 871577492225609516479219892256)) (.fork (leaf 657) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 585))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 112705378295877) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451737702101558333458,984185451792022408108281878,120139825651606370488344,4375831219882749440977149551060742934579,3961659608259595000986059673658,127596536630518583365,8451416384296620163173814344,8451416384296690531917992010,4586521565243456971681755225444324577386,212692057335377215059296949878408515693,127596536630519107710,8212023098997335974059544704,4001278522268382470115626193025,4476666848432088471460022194306,4476647504438383016675815592067,36775956612,38386765957,38923702406,40534511751,41071448200,43219193993,44830003338,49125494923,51273240716,51810177165,52884050062,53957922959,55568732305,56105668754,56642605203,57179541652,57716478101,58253414550,59327287447,59864223896,60401160345,62548906138,64159715483,64696651932,66307461277,68992143518,170744811679,64987767122653125909587934941344,65205646987418992067228530217121,1901354979491,1907260625060,69233787912823995730330083496120,127989809984170758330,15624128417435860,15575371702440149,1038482444534174224814296,125935917858995441918,303476245283290184458277157,1761687081258,120541450540,170726461742,150605435183,148996395312,146312433969,147384996146,162678575412,54766539061,1742373333691410145766646057126061950341433,133426352442,34482156471225555627140485267067196,114098213181,35846829956394706191107228967960944528429377,118260847290719539523,121467608145554379081,281815159004974887521045105129060307275,121503834853592469838,2444745391444073819199450632027558104895828,244597424051107799771622916636940865878,252573684006177816238196290913606439255,36707420013073708984196578195840609699336554,8153984033592630577723019629,4646865466015383120349840967733432127879,281815158975264327168581929053797486984,265865153430275555696232120871325012361,148461097354,146850484619,150606221708,1840079802765,959924146214113622600290703,7986184479513549693354348944,8119166319671158902572028309,3644632100508856551023087980950,15324652449206682,1797660381597,15320253865824670,1031704150026294503215521,145237709221,1798198038951,1798735696301,126769088193474859439,122729011869162672560,1846523040177,1852427899315,121503641340619854260,1834710438325,15478992077164987,1028742545615871454319038,1025495918658898573234623,1022249291701925692150208,15223485031092675,25151980588367353846827924534792644,14634074856264133,14682453367886278,1786386158023,337644682622688423273093138116352283080,121467801659600867785,15474204284391882,15421421283807691,123125328636371276241,15131114779873746,69235813989854400959545846600148,119089606531404501461,126764729727234609622,38682501290526603175637321275183071092642268,4721985020816235739213540194724495856096,3268289863133344097525284803041,70581075010332554258768285503973,1051739546661867618931177,567179788214572678761046820105851377,3693336544184603123,1051739511868956834992629,15025548778312182,15175076990783991,38682499961379974856291011840240803443446271]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 703165257994922993057910118501227169287366731689946382926073756616204857452814281522151484090902297059447894902639516562097907888375713867773898103535359429112929123609298289091371959329534729043356193250909645461933888430936136066472198836306016435920268435946213788040323290029678761212385193704181257256268148316467838746773650212529750195186390535590920885316591701763547466667860922773964670809911902418119387409048664932793875251844088818255272123962193613572510403173986359973122196868509147915891981551265890142249124675549624936779695498491779862546370924895910919727392024616667235962043478622666216396499003028045021359308329767309370661902579478695935064055087072370588265702270281096241142080565372369267354334776526708720499419844338100159829266476478501609466161942241090656236303975502661389320592932560789618762757306596304026797516511693658405351575946377498882410658405143286737634641147537431322302215072620080451138581306047844845155211440974145113451226591519305009693117868136384600252304067278005572629900010277771508494262838156963765056240534902649673807101874267509598853137314657696072538360762688393652041748861621078608941473301140518545442851160589974187584304144759475583021862922046926061160121929320277901333547347747246833567092865869904388860222049357257357512583346249709731014637646269390620045683131404078652300885559921993600158577385423905629829711937917291678655228117786059456493190281175253418641545258466433877829576402943829071968117322740366384230325916515285174284399142838687511819495663580789572855355486511318740657730494403715985515095302331927243489424201020853150539114788758691854206617360953364947982187066234570999991817418154906982436490822412130817855914593054913247226290764275755435249318613682322970498540280976491203175149639439095259513209258482968738975157137419935028602219889844780461910302190921409868282768112080206714540317262036980364836632168080326722733218125755895074933644974110150439635011826896529224585799861523912416383242528251459116892846053897590410265272099905902955357730406912006738856670291712637525474415330768448101924790152911392519417256088112014310807137568273129913550904806047276459517386016582172755795432420358051699393806768666178164496950872967983173488421216320849328955612448916655760721751530254731160530864619698656801496823685979683093469592430994380251588376891161929953201285653129439689470669451835306433140672145680380350220343598270898952103303179803236475022660378872264922376206582431442101906633228513978473039805044832451648513720272905664348437654101158368092179260206000371826283646440507789642641122033015949911770943595938448882919285169162321076922696481991541981381707345779648453770883361552929013298758172785887373174523326937568318852537015897346049916301331574832473431114144044207348199957112567402280085818983819189344583704696233123486892073105926602453385284233984189435630400037828429547931020703494748111284075815318924889135927487345781421700779730182257627275538208558755399873754448653908089638497849973436941935887208522615954052597612700354009214197547681075549915471260542257978180433530897568795900237398698151225628102697047417258688766649029182001559414853405598530466309781951361918986431541002791710582541042552834211122011321251375364302512895067474562094929609882279328485822620054902923716150603628554582448201240074796771102699562997777866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [8262800935296587160455746054,148458738183,122296565148254540299,127161046494980149773,1051739115552189626389006,8398524109233535368553402895,126372767029025149458,8371927150906203168004215315,128386126751916298801,8451413137669663190292730420,1041729071504341245628987,121503834854666342973,126764681347112178238,123918058929422537280,4971874301383395579727426818625,124314230557874655810,8451413137669733559036908099,121936281575574475332,150607008325,3367337155829698736964179202630,20402606678,1870148244055,41945271053836209382297112546185817,70581075010332608579074835452511,15623750214062691,145237971563,14981562944295532,120674974606304744046,69235813991036703948119510979187,4736615763168766612058005986942802563702,4391827956366860074383419917943131181688,133427139193,14730843690865274,135576195707,69235815202176403069772645077630,69235818830280045900932190638721,147387617933,2439313500914829728055489241521398810153617,15623756119839381,121900248380509000342,54762345111,4179563652427549416711757435544,76006292801014731719675900597689718104484476097179,329669233399475295934678516137870135969,25962128096455789640779783696323236,334986226591506927531424716490396045990,46710264487,148457951912,1038482426519775446143669,1798197318335,1785849221824,122296560900822831809,142011306690,1845984662253,1038482372476579113145070,1845986104047,1857798705904,42269611266746657269405941041074933,220668398865741642719013741211863618295,730416145139295398599856786899428540779917382645846781,244597423456874819511891398246761239296,1031694024579704590013187,301819652241779611036573086726954787327768105747,87698662417539290579647238662725874018695396102938,244597423595527730689330853911855600411,532374232393878095060989582503940895,3803107770711970567280909095712,3070233959825051595828614075169,8451637450077511537241461541,14836409692427046,8507248037779784481425691440,4391781955832168431451995235784107070261,4511412475452810860013337871209338082105,128386078372599272256,67037232481264139153659680363352,66819355034349912225277434499929,4510083247457025944140434064149057737562,4583190787225196317150143452464476689247,15276268031677282,307796251954985169080625504884835319507369956198,301819652241778962078693932387765558623767204712,4479511003553972879063646501762609812339,68364304203378066808351541531515,68146426756463839879969295668092,67928549309549612951587049804669,67710671862635386023204803941246,67492794415721159094822558077823,14735224557114242,4575714142308998702820921643909,124314375698778887048,3169205088571114717585278276490,123161357585078850443,4338039321449963725856814863244,4337971620718603565688125330317,123918058931033346962,4912455596463784758257938600851,303467979844908465599124376,8451637449356935600889205657,38682441475266792854423040459743572257477530,29857420400348812579478538015904667,27585869709377320450984302746440606,2069083619378608670623304015164262036444063,32778473654423031971094801163096992,25962603507745049944881226211824545,36348603640773775629367404450026402,188763032536238681218568994381411783587,25962752096817538778953089885311908,36348613544294089912409603643020197,38620193939783666787487944146785191,25962742118342495460176383590798248,338973910638288843731364207213693211561,3961659608259324778411347678122,4912437462133768681051288769451,321692972949234104031969997296585806764,253902912001965149962775360427838608301,2693854246634682870958395888558,3644650234838908665829292250031,3248480404358026903089244672944,3486193907448908483640414966705,3486193907448872446047302980530,3644650234838872628229737812915,3644650234838908665822849799092,3307908780684086572791647114165,3486193907448908483642562450358,3486193907448908483642564023223,3486156430305742534773857850296,2773092081736095763897082581945,3486193907448908474844321944506,4120135273887592216790255014843,288462110706147077643479683010251002812,4753999269073784576075503768509,4753999269073820604872522732478,4338039321449963725853593113535,327010534009101211001715308070612407232,3961659608259595000986596676545,4120135278462438794664872776642,4674732419752592854441660257219,4753999269073820613668615754692,4753999269073820613670764811205,4912455596463820795857493038022,4912455596463820787054957564871,4912455596463820795857494086600,4912455596463820795851050587081,203386325649000752713786837833012024266,3367337155829644687171580990411,3387146614605051960202073674700,27585315112239720600590357585597389,4753961791930654664802059719630,29856945013239396743135804331037647,28558900489821458297975682028311504,8451637450077511537240413140,65879098458048435083065400857557,14735242274247638,1810011362263,1810548298712,1834173502425,1881960846298,1894310384603,44461379309302662587322272380752860,44785977091124784314196519618745309,44786076203709068153779755927016414,45435113311025921607346067968168927,44461557650050641426996599906440160,42999599746691952033254819246707681,4736716620114328340358944851130610750434,342953480047288922475410613373931754467,352258076017783333585737262795894166500,348270392030428585967025841615053132773,578212002633638396551788109022761958,38803245693227757678421519636638503999542247,2918428407213271075427887035313955492238312,4736724327786593931330864671223300690921,350936555694264008684753275828303762410,356253467677403672176368504069425140715,146312172524,146312958957,44217990394058842542234905365320687,44218069622222537542325996582736881,44218049870799285927118155486925811,44218168734806821381909232891007989,4331965884616524347647231388394232845304,139865723897,139865789434,139865986043,139866051580,346276550036751212157670131024632615934,2820427085540040797950435148373606247339007]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1921107784756281180190557770759586512444202041864814629022044392172659601867297934897539677427316479545937652841849943316396208483274206967541950118505304591797414206217390649052965352990627452297453783277142923584576327816086861886267822025223589757211281850542425587297506314963806062771458820738928142206488168483618464348976210488186644813485174628743968594093485880785315769149630771259878325428023411824786493152228655686017553400038245145931068483917876818534955148507945819337314119852389622057100486659309075440046607771467600849160506227628755617657389817677765007921590318033679894823452553610323257459768702258469398644593797425795327173982040273545635016306131024448928554427912131181112906313215148137237600358755983422901533060158571131494287781053496381528187863939623642708068861267111520191677594250844224944671203904692218005299864923065790973761283376870648432436686920945256776829347761416700113658979887491998385074846049427660901093259897332977765720391171852617756664396865253885453919637755652951947257730523917467957783160704016274877086339126433851667084882560636809473765453053504050519860196526661388368567122342062509851729978082485546464551125657970106260671831109500934981486829014180149918421384431552370743429871139840994625382714300148939820146161064244760945985716201160557204008872657847109617743058708849622889784791310483760934529608489804149661820616207972072969694581997610687250934554765963410622942670558690179201757762113338035059824799349767104975893685513930846859966998306788451573959935544110754131601767976455471561063413462520862068072842999731096619994204767609340297456024666708171475563040414343522721435341485572518215494414558408095868344629926519344991300219376570274941198739297323948163695038125634553661793834532626272900056145658285588989756669431788291075194848157849267415957423470458806835364903312846654791030025125382737953432942738328226583720054072366546372967207977093802427657776895219227853878508107352393315327000644616421817543418727967139034669440469869658343058578344300471252498764371962647185805955066671760674342938735250788206213947811732949548877127614687868115468058202651932661577767351624068641842129602340808506134315048270296988582597040878719072591073974488676081980296144940357511266128504946321808694262317291499804629505150396435587442195473146074980452952868257705766507031358984433763387443202990420724755416718221009055349567416103560835873853635195489279626618586647268888284839936915306275846219111358882291024609471647332824212892007750362220139402861603116350686707855673877704776501367978587690456090451900719281592619581703868491082374814224552631659803594412535874471292110685159451286443101017863605916648566062017924009211066964739827793323186564398359489725649437584711374817623924984972168170366446518783564064262977795521835371213699646240094726770161812567050415591260928694843398094097037756249905692345800334736644453541941242748929071225563121977879744711725854094902424349479044269700250606223095172703235546968754757190384040845921991767447099154003834394159704531567479908394616334890987726407033497920746329858749952879496800393239638293164740565137553800182085342087982423537579375977732001624969285581195638287599553795421044797806194512662050560738491318187110776497516637294519310474881781260573251329042391850793384945738314696907670246292114045394844996362054266649812443670171548374575915408881640780678798646769749508535672997016734692927219777095403009445340924360195064825031744796649304868240862048624155042215308888588807617589227529012241205557122653133050330036868894744509363706751981609884277038940442048793627645919415232466463306212537231286189715428477276)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2836760639152245844196677129530331121488896,42269433000960491897992718200411138,42269789607494636109080268566762500,138791064581,138792113158,41944914447302065171209562179834888,343625801717446971383782336996761867274,145236923403,145240069132,359576944572955039761373216648038552590,150605960207,150606156816,45516064608692549449367529447625746,142551323668,43081085991640702926038158618203160,144158790681,144160363546,356910374003030539140900587506875372572,147386569757,148459656222,44867027501375695995801217406473248,44867086978116139380684467528078370,148998231075,45029346254945352744076045538366501,140937827366,140939400231,42594209048568778996280188279067689,142014452778,4482841781572202090898263413359684621355,125539552712201344045,126332283006326477870,69235813992955435547764557419569,304718471399988941750952542991894161795309474867,123125328637445149749,302800885030518285453318558890430754346619900984,4571900057289818050750850008240311964730,127989809983096886331,8615846824533484254498001980,118693294010553799741,123125280256248845375,20317609429279788282795597513871685812082111750588175426,301819652241782613457116206974009190088104285254,301819652241782937975669865400735973245198603338,4542657041382540230140409335880746472524,4542657041382547483695327023655794906190,124710789224084608081,125539504332078912595,4586521565243464228630873813984763253846,125539552713275216984,4601143073207005451210001295472451392603,4586521565253371375722615702271308928094,127125013299914675296,127989761602974454881,119053577583770801251,120710959421247788134,35977481770104500060447217178067844458452071,7991968198422224904444122217,543245722783679162020904481622955116,120711007801370219631,120674974607915553905,120711007802981028979,8100778310805555430850565238,298786750894781312776087301023988765483144516732,372203636789060907202314665587238900861,362234426820674038155536112635136316543,364892882812243869901343726755697005697,367551338803813701647151340876257694851,368880566799598617520055147936538039429,4476665639506340921022762554503,4476666850645913939685159310473,366884128112706469727761943774568813707,362231830127459264172598619063587607694,364890286119029095918406233184148296849,38620203875944978200125131056845974,3961699507091521096030601090200,281815159004980933183323050765439997081,281815159004980933183323050757386933402,2308629782568803804637782431802339120911515,281815159004980932740529128797250000028,281811264752620426047860531181550572701,40080557174451183692190109838808223,36348613544294975410179333151954081,25962128096456232452716146101064868,25962752021863695240988312292725926,25962752021863695186934120842269864,25962752021862809743218582783792298,25962752021863695240988311486993580,38620203875945421084130078857467054,26773998937976510772478590708946095,40729594281769217737377141439009970,32940752740710725539804434764240052,36348603679460730076663035773031606,165505519041923444823851895927984100543,3005544026357473576047363135114132470994115,3049100169323353699370675084865398802060485,2983765954874533514385707160238499305460935,362234994638955640049776236956856423626,2967429742643968674291387691840130201851085,2967432401262328468139465179081774431311056,2814936044283696096257799260093623957001427,29856826167367814509814035403674837,212681753306747125441132805437084669144,89161948669901344293439142774753027651331595310297,9278111914186125189591546844328878103845934298,7991961705168306560635376862,220668399459952862018772237913366631648,281811994919366157507995793282596869345,20051239430799757416204888411770572072635878150556980451,528804409461391629489746481367848164,69909253375505328485190044751079,8533844406189608695457748201,167569943760169691355383662866805321926313253798518689207540,69691375927705657841269740213494,8207183557210704508539213047,35977477782177123790464190082813712629077243,1807661689774316348168214275873845123880190,28558850972219444088855929193075970,1051738321682768973370635,4601143073197098295116248301415473091856,8615847119681389467405227283,32453915548341664379848678221157652,21332309919940352018181517955319969715885819001523705115,37676167357846448600073208549160509864252700,2414407931172433460730659562255538767098350149932319,2308641084900990620323822835560223750755616,2308641084900990619114897015945594576049441,1051739150345117590459683,8534839054684247048303482152,1051739150345100408493354,4736713131391332170481079675160967386411,28558900526089675608296515823441198,20586999988186800220918522589106031659245739515257656623,1017796322570415821774348220733730021187127873902843184,572681550304903623136524536368698681,35977477782177123790459467716330842983863613,2415138681991098910891607844609280956722970347279678,70580908382810644895949970019649,40242687687381390667784776989447491,4586521565253371361702729918281860060488,11419337388782862133433679385254827665741583690,2989207147565264664949718650439538203858254,165357930152369816940663944247235749253901540015988036965713,212686864563100137711684613937781183826,2415138681991098912189761404680308623905789671740758,4586521565401924166416975551269754967383,3644632099475280368362979759448,2308629786381926526730311248731898985583961,297767842768886324823196557418796848474,281816538684202956582497904739791148379,38944762012252738395109119047931231,744704699419369190650974072876363061222746776940361445699962855743694935393,8425041082045989695397926242,565394975812547989158280073147684197,38944762012252738395126713922524519,367551338764195991251539216343724332393,2308629782568823617723482925987616550819178,69451851452853045021351550752109,1038482426519775445095792,3054531389639961518809994813871279178880369,22068053987224314990913578076607859,8153984328740476376199304564,300838419453043614660466360783769030717504066935,298875953875575435001277741176084150816837834105,70581019603985004606715928286588,128626417177341510816306252857302390105129526072703,1041729107541934894617984,25962752021862366913267822138201474,1048517509358860717888901,69909257002875335211928843457927,2415424210763712664900197061250953437433021163738505,576495772315336434556851234006439306,165382180722250952782516611217998242064680360006034920412557,65252272841234244872074148287887,38803245693227757678420338630653635521320339,554507184524500572511243687988434325,4736716620441173526130781809301693175190,29856826167367962137818616701556120,29856974723800044138110248872809881,572696603652140093654513618131129755,69909257002873137187027163321756,93546453385868145615297075396640019069253811705247,40242836263157024156127160406873504,4736716620163874957330856627724289349025,28558850972219444088855920334706085,25962752021862366913267822138004905,960849641933432878876581883946120675727643201126766000,2529427459355003072871300614233103541489504564909492,69909260629505039838295317288375,8533844848983537250785596857,317876188718921790901629089601302459705138779579,36348613544293647100473243922863548,225978901399467791160198382917081765309,85178064450114499509838274710183618680644041524826530355877310,578212478032840907416926284342531519,570911811031785120832558426624693698,2967432401262328474184094277154920304842179,2967432401262328474184832146917868686906820,3486306342124979222027206399429,8315993670584956700441744839,28558900526089675536221342215968200,570911811031785120832488057880516043,570911751599765191739505286534174158,3179136414621700494063995327952,38803245692984348947671785824559403101492689,70581019603985004606720223253972,70581019604872646338391249360342,346276549967455585358185401227994863064,25962128096455789640779783964759513,751348133574294689969554751514665679442608265607681502,2918428407213271075427886747050593991693791,35340325066742077302880592124989790138769482068415160969949552767923033577,95773347533202228518479786952760821066056670469516512401430590027732464,5546280896577899459006290204145,2836760639152245844195496249663844395685362,103856217870575677161687631866560886220354700925333549645567475,4736718648513749867438674265843366761973,70581019604872646303198287336951,29856964820279730161315023364265465,40242836246231324253244880063862267,317868653718875396469029431593271702896078853631]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 63621819541596764192270911859350497587923297834183892270870838625395085725050851910937290634573695138465675531625964827806114838573693188407059523345255715153598880679980953586789311309079257574401037463626307791711260877630648440046265027547700934731630598928005540889440458059695002264183218508463496597031564756096221593663315160094062218873562986197653989844046586879645403877379329084520124674656243112445606720886831811707742250661933363170373764283805443536493863143128042065897684856909675164616479862034933880359222412705352408698252850280811866974241275911029624360209352724352490869872408488724537347842152961828543362693151087655583146697866292005583122741662554215862941675392270115623048260919714944667253096652451585585701992989249810790775397494107922876185467832614659708326723983822146480312955746908018434799931837888210933680067935449841780739804598987759987364070097423706630073995703743543158204944218688207583534944588253783621430008236066329445168300077637416044118464149208584679320655775153356607864003278731289306647456985927569532100781525053447831041126273286927700058788751398897547051142009280463269987536434640866768777275110326563011770177472287439868474007686391966294328926910443691807663320450098779488404710688523782107357779719328473337334171357168546242305889906320709617902349743957259843222082453455289941693753738633946297657946456236069960616384425199060274652722038840129413175658217487862401734975909403690931015006521809129080850185334414736830266780134042098390547942309253366552855696246575056863131851815680099367960105659920257808423039018314490322100934618327875149823637433065256979704161393590037460002005993537260166685069744072008552340248666351111691823547466326952251921753933668257541754452961038753420594167108431788721992139113391909659800043903569168378237959599281106889393892784137416768947167689974688090642419086789741453506153396634515321365806469834950713077729440368718323608845206537121954392577433235335886367635073583869190381459630429106611363721714356540695106415650515075892140704811285909744899611240814478068345102879046958104486359636003079606305256005888274177586796404098188630111711301965993040245733696544002384003416114537501701013574893478768939439859355711249526090396295916582043699798519040656321142809611827122839653122140807729510337103877563885659839195635251016004950623378664747229506147599165891010975670191185831087862218199841439387904495827596773561781187180757964661892831023001225806630480081704879627457352385485339180460109470919226480081614608634586624561855466205056460494476284996111976478284656666652850835094169102610492875811372390655879460779340308549058638249702551720360838252126603244213202096041248908159137868013350244702661880525999330018965623216419535102771259532021769823811509226044988816646347362732709859876833687829083139563051701532977785272613725552785030877992296609996523706460679591094794325807093442254189737516682256600436318160012239117025034798028592290402957129655618557906544250390110722488040977940045424031389000501247378369562848375780335891131884787727760816155507784472466045484704168859574154950944560052821415389016450931854856652090319441331486413751088219124359568535752769124548496030366459221663075341125199733628697510808951038915584199669900376028655682113348511301291801258580912132474263285483215817290755527633664674708369531328600931568059511162407511083197312198426110772464843603246319897661823702933245081903705595707605222961951686586279016002816836668212258468520956082342952076147298980274630526010556443521088993591038006329288426277505601601184282124737671699246040238428033446730469708201867452989413395047916977806340930746112898098671650500)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [104664517686809551666834736532768143225448512866557029065856512,20051239430799757428834501641529727413243674270572058114,3010975246674081395486682864120012847814149,8262800935152471970232407558,367550364733108006985618606145469158919,528804409461391629453695693847893514,25962445012733952466680137309918732,4391781955673702420702254256763518948878,40242836246230734011486512979809807,40242836246230733993472114470327826,362234994718233369408034506071582578196,368880566759980905943779345092555445786,281812643986190080376190481306280531495,2836710126865199154669524838850506661434934,8615833542823565050775148089,24130440885509397991140030107627313783273264717,19784816082871082278024052087003322686922850152518620761,24309206231140994860516101056755233255442978394,21128776455212704678148909593861314314544682372128347743,21128776455212704678148909593861314314544739547270780515,22068054008985275126069263197410935,49017397747557234666867895563589739361819141037799838649030276,29856974723800339592255804840253062,285804384960600707011213509676953441928,29856974723800044570508589658510985,8153971047084802686198683277,362234832528289651517136359332399617679,3169205088866370713557492831888,1807715524806556623569712538094175615587986,362235156987419769615671374736182613652,2463369306513233416667743952021036716282797149492888,578199712603116866558250497722914458,26937060408415727870973357081532059,2967419105087613117273942953059006972073628,38433064346607223384994553680562180223669920,128386126750305490594,4736724327786591513478630894235364529827,37212286064288032692953225855205247503406760,367550121552175152984178522314863154858,766340221607808317679309904357521815737486264667084460,4331965722307720229812894742704073840301,11577820488559656084175224826219264935505051097087968116606362556082,20455286901040202892215356443699856824958679555854407403,36348613619248818948144110744540911,44786096007121886063168562411607792,93547211823567015887679604295431479640164356200179,36348544258338844324355649970378485,3644650234838350151290476467958,244591987919657471765626490882205587192,25962752060549764136457824438621945,1484768754816504719983741172768680247706303097623516925,1341088528850454624852004050854095286496013141163644671,2308629783948037374292110761820629276825344,8262800934413441773003249409,1631358829650352800327723979126577397204865651989157635,766338759793916995195297587308010089597206027119499015,297767842154857184857697456816582465288,40242836246230734317731287641003785,90989004122507284540415419369194868637386931443467,44866987936865858280562978798573324,2967424424514961720571480360585925724608269,69917103882853906500916520687382,1904775371551987708387362208576237844717921351792645831655277781964497687897282331,95142064858633937787724232379177572160455324706666905181021245070743324,2415508027308760672502909637483127572706920428836637,162052959838264197606868202803069469071846739645600948393758,8424813521714094903640561439,2967431071953203042390838193897754386601760,3049098840014228273622048099681378757351201,2983764625565408088637080175054479260751650,3005542697048348150298736149930112426284835,2415508027308756684818922282735508861285737977190180,11725915898718543675515610200084650902950542103211365757144906438438,94845505444893546238918147644334865699797766190559194771891829138888487,307796251955655624570959485295490880901613459240,37572784662474458884784153264035140257814316,2521466896015284364772571410751289760349036447897392,5729406675551774118466723219812135064980853494319053804538066683926321,38312214258677607990605636835272340555011890,6242850098655195998223359260077192221473404746531863548280579976878135743747895,570911811031785120832593610996782908,29856974723800044570451415052883774,281815159173340778526134768148231231295,5229213482762723910700530931520,27585315107403574456169878897956673,34401264525766285732600836907079491,18912295178803640767595132123908403606624409412,308732883206135861402215165920922113262743557957,310695348783606556238670309128915169075269834566,1354653332519967716377927676898987666746330898083381304019228490,409419329326064485062472993666472088803020446816046488634357803646848310448430986139472,20655857178603070952025716673568274757889445529989781342,35992595757355279197165471778961211963578208,22480545126190711758698715841976545056866867041,35977479111486407679797007712012369456633699,20051239430799790098600182043192051643013601843565401956,362235157135993127840170233060392802149,42270086665949168134544116360845158,34400957528725801118401359754041191,4437086614293658086721343985512,356253467677401254324134727081488979817,3169281252668782003083959244650,281815159470450015469990678557334181739,38803245692984348947674147368062417686665068,91717301461705894771674126523603128642096358922093,4912455596463226243725028267886,36348613582981044359705234965567343,29856964820279730161315023095764848,32453885830527166577005508574844785,334986226591500882459604785584353843058,32453915548341516769867291525781363,15701466940593446144568634381994920666861508468,11419337386788046385995905067534283300813936501,11285532915597106036061934577943480498793486198,11691082462548831510265730944817123415517805637238731835812131116919,126764632968600557432,69017936546041208619382311556985,364893450630520635944731459762251274107,362234994638950804198923845641690584957,26773998929514030035090420015404927,2814936044283696150659608752770706909009793,35988366817918593821295018070251529211844482,34401264523347253393620483181909892,3169243775968373949579543353221,317876188754146332789906385329441914867593811847,29856964820279730287415812662138761,1017796328190263517451947144930920323470850181652649867,691528879728139798983932195868521147045773,960859507292541320435064824582874571039708229999105935,87876359228822139654998749105284975154760004729392652437014571624011665,3010980567886529650049082850984933853370259,11355677373419564545042329109616251620448395331626986481264323827611,1418091169582039409928548639903107175677864977393942272567777181,4912451969686253803995791792032,8533844848983805534306932642,1431386218105290976015089135752520832464804073803606173352564643,786912922321993559924296575074789900832899685382538421984136140275629266854,95153229608863167470511617905065931137515440497352707388399707322685356,11725915898914915619142614062626589693807130689146141254337511397297,334986226591500882459766915170939180978,11725915898718543675515610200084651227498807532687352902245092005814,1742366023911246544097382129592946109355960,40242836246231619959664596085020604,786912895358758697688841841301108878209922921751396916869727394091994552258,2885698159143566954968260930679378704472003,69691375926674459633988532279239,19784816082781873852712058235457671310768565298814621641,165362955629878871611820811535348794920399225412098080217034,769575708520808446409087407218030270313098678928230480095656347155281582029,786912935803617220611988388846645424665185616643270550695012254168991766479,96058704692629422161740317107090132173779458843169834589840494714525649,1413308165128355729962178450702132699841372981880613980908656594,6101515584825899562971880305861982241505524128843794551386400964100118976501716,51141424388686806368749807099069208935967591855161415662154049133544510457074784215,126767874299082414045,2496984111878795861896957864783225286981355063842783,2415138503574247622696882326535679573599748949645288,8262797686687839586435045357,38394949763281551796273486634083281508930948810132082580237245125552469540614563727292720839744845992918073359715028344579835054626815]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 37937247198880012913241426652732873555072746134335406664460837083990667344228259120985861821521842407814282976035153785845298393894015829005282011051628398287576902422182155790936544551271435090735833774467047572452072936280639449981581019066517519839477012069831714179463982453296830111310890954733094064514091079467220629139920700220370074782349645300597457087986402899170840040798752424837423551940674246628418793319935477118866123765914305427282386714582550281272762808340120603516074986744895217877468123856992979399146148466255803743866952895795769611508653711751141887695758159356676529401085516854735712182351867508624445953745149624643232017016172245172532606110338523998434355092429431369435024381053384580366347182946821814858556513308547233146579738878118049180087904992537554017981548727504398830592188275557578653560484799221760695859733345705353869146491176156934749571071709872510484411040971526335689720896435100571841993205375843055488738097864158499330306093229296027277570327194229360357077073402574394839254799504582139380125993684829319328577905886399376482722760697164602051091805524038318093242862720917794833729983061246636138046060632272160228652733404748641752588473045585702703152748080097080759901896315048825506962808122085236276513823570580219343061015351395684398377744522650957734939372026669532894462654972265807028126240327366953083087747185496998951866693503107153761303907543999127660697107241927637123695197386512591186150173494737144366966611062825286131061575006627976398393256934822629879550818552380647418464223953537547496929936172297524191117320419143760296240345973718448821767687978857659553616133983567801944031299857115968745481641254109207684119327701461634384460299754785234454715705021888415622330309225682105983496017572742999677845036064735979746649792491853231922810775422025492647468328543011340954849490657470428470684854427490290903092606762976987460923911471402762971513095861719400251315756125124299345438490479220900047085088073514631492269428788775146420771961378160722369541782416512333096522875976674853904678527663303501567675306363747732658751699922771073630703761062696444680800880437236078849477242098617934380884840778487244679954619135141058948452464416826371428031373806556810205659970909486934433748329611237793903572985086664001654015167957739001480890336161172434746977654440982199981390645874729047932360672212662496780682242810359732177565981884843814064792737127488055366734993479613264052997165172967500476118951605127581550049852590207242861459071343028728522680569504566883997368826542566113099709173483760130870257071661610733105833306806108947452953443491924949633754905395832516190376032740922270253077915925178844085636325979549458321326205466522533599053107173161044031013511597144635208035932398375276910560864964784525758450542488354802631783809492247392520963893310858340172142218431401264619085575062005661719168304508877265221362630026762386400134973139318061121694195423592059123589078047797157820249248114353668212808974281861092026992898587597984360984843656032758354452994514425762907202620834526536855219319693809889305176768349952825720769874488098142465240571497262370377454343627385564050324172531350427959684125132275558494831328113682807890352426086868866654152554474442324332837904970766132968635980999109266704024381414553237931170892662293463209461256070547512444034450218926424848798029779608662350456512709162784083599056218936107580490666608773986418449933281033021400176723744575668560675998514009858580054080414617055823334491170612797646307103597328349128940312085288584892834063353161438139305863866172663604323567974)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [313898260708782545712207458672047899561838876679,566724053073748465569501139568464468519434096446113887054070732029955873361486700747669617812424007719020,11614021589188713108853055710348824726509139278848356605314369427565,427146197810727229488686379035086896827159250892140229020066138467265048681183631743094,1354813006349240603859291568064068079723240522814345083676104824,69691375927707477293315879180413,1041729053478947349436545,11727251666556524763270825866355585124170956421391120416160857823362,29032111769708484917681505247135824764578656388493763396822831701901083545622469555862414399620,70581019604872646355987730372741,96058703046522263073937153598792711173101637399412576980890596476557449,244591987919657471765626453490220308618,130748331342190788263365863541706414064987756022491508655428408180471529681218742804242570239468972774869014946,25962752060549764136457824438819235,237829829235782316066820375167908575066592568756740096289757951198185140906364901186658714827987430,21726826650325542295002158413480056389233858222318468039632879444486804937023494283215970688794959254988644438510662211474566248157537197625547263]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27943527557567823861063117390499836042176806029670103955470060836614478336454312508976432273653734147696561607750438415257538313710519061467717261073027548450143049135080557289179646164242455327094394549331810864020023882289183628396311598000661025548859853647535961459851914857523915445758452368861559481920025720125737465203759621833356462630074463706896726058951987397461173840184298949111132655669413457364665816946347211569632685560049266057915897990204481756889525257745234200998327192024727907527840702213508015757362703562646410902560800923457619854864274249209301647121007129216852750839883273626083342738865949115797559885346938288277451315313542696504394596908524832870212125450027895489286347337787479802444220507912425314605648938674095602107203542657186554332868234294480181596229488863828302719013279337328118695017993005748495963662110421141355910442244265803420827520653495570598430527727200585142233336490623635560662618804769330870217590269940114323024112422510121290661217370703859039063849243086656003563954380053932310205309525932752603830693656226087722943700568073349085047692970868894374575950479507154581746181499284541862939787696885295976769597337134210305135604272751042089217982802075156101100116907371170159973915147906182440189250640631734463289593499396596812065334231649281709422177817581761705238138576258478825560538492504738449138783351241036494787807201189668264013576213111246765514046883327854406733544969901767729019136577911633284019842236815101988199466302673656305984361495580393206317603235652102577612492817884543272683019258216848886709026929446364999332373650288624403156061452743074250132025296844362030291972155529130556647119637256733390467186567443726417569283020906643772576381803125391019893666114083768790686618279766537885114723653725262445680600507057750327622814666599765492174137458012271369580629843269523781681641107098954779008767534568513009870551468651500025191332725325311423807729059045995506971028681624347366303437534201522185744160077363658440200134212923276443524603491719098386659602224648681517697806891310100457588958227802053936269868334058610185964841321202808105305607657617562686637122707349539753044295292030502275354889281201430305274511574815762202673151490263735128275325157768637284450617485618125665926524992704412570618423869758834606844041173547698126040933710662103636120657349478245733026532981968616500311890053421954915329307798661503036736114436571989616950564722935219546584802578295533506801176365961649826130274229349223025905651366151013914203760338913370427529760908442023048544453423739186440105038673569997584261346791648010197111404286715787707411206966393905534835665274644623445955604066256773960914049356760861661552359746555558980576248994000635100897861953286896529468034040)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [96058703042302309789825705992995616437597802581037478051694080902142605,94845505445094585364429176622950487659773903296493364957586008989342350,94845505443688489959992934973511483448026262417445175462028915184343697,96058703042302309789825705992995616437597802581037478051694080902142626,786912895322540521798237214794493625933585128473201236333322328431933889204,372202663164052316589805480618272889538,237830994432299329527246475133258869257726621515367029072458515728988107097386311071702693630286553,1393966071032206892333433952576040139660028,94845505446701523408688166898492449752115065899015567951368801824643837,786912895358757090603504407377219291873193359483195342077127845278348581632,362234832429248399612668788736179444482,786912976241891315046226557171603663761620311246696796579082142297899506439,4391781955832168431451995235784107072381,4450267987646704729859762746436442233726,237829829235782316066820375167908575066592740396240673269195739163864067029873356070204802664078217,90989360950785950474512507482334849019524135656330,786912976241891315389607325607573393465890404310637753928904387561858898829,362235156947802058039395571892200020879,2967424424514961720572660952206643135912848,2308629783948007657686096020698923003026321,1631361387635002802742304345586505555779840617553238931,786912976241886895917564987640637479898399268180729966645049587707727158166,2967432401262328468137103725624361966476183,4450267987646704729859762746436442233753,2480176842886146302233592427210131194699787060485018,8207183557210704508539214747,20254773994821084487505060717110797832151652735637363612,20856398220869437954222993159372568391492113940009294749,3021868273832037004734225569180403544202142,3010979238090566973903397581742586961435551,2967423095124686850580085631991320630369184,8262797686687839602809609121,20856398220691031992634748174240282055015116689255799714,20254773994821106265576543657172459488126537164895919011,413067447188578426033265214466391628263775806924210595601594817444,21329316764854859737827503214676307283802629827975027621,24309168112203766376270893918418170275071892390,37212286064125713938182613271672903123966887,84415146451188940305547692638744255400,786912895358757090603600188348523409926840756172392236401104016473485056939,71887759813176988135917911090319789952603084363621177522987579837901728571252754088320225376744126035796529904710852910016,335648892923405336379803223301613198276,1948310438416260448199595716593445651706454946378648037871772300490634992223850150863237577266662841309,52808830474476979853397472745734756870353784624098636120127794678797065957341764583,786912895322549359982048461303875582962983920184489273005929969616332889068,52809071105133281986488530267516444605360165049295627916613051208084685328583072752,294727884553028434275484115223972160849752202225,96058703042302604031966726726412770399733222111095568911706993213938686,4540655491360079009217221626535505665023]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20582130344678163559099486667216389481212560099167819533001440813444203307627290982632425444357561270651183050311885596175253314528532996337561440463203278381254330261123355821989700227751506812605013142018586352764288209297698373777967880786640708842374609378818432855601467817610145691039353089807203473295273945553038582524324008203713604281513073824781603698760258906185852446960764023685702691640628460478797018348269550393293793441113521143720878957178448708996842644174669675683858093229972715477933450367786391136710140481483742380037502963629387994525557668414562561130830255806852343964849661075282134572413264118993255028169565372978994479795424924937104088550865906046720851585472431629722597846383925204914534507288289486461498942563106364755521184336984133468469797474897324973444970106777584199733322308777582651713541577868504400989996262257313015152857409725876019806756021665345034979375970899975329882000218543744270506664138597651392393342749876764341245638927780960058889461831781094095756077795083768577657363088483073345164455467256302559222779256994508781414469989805863675564738811602504493729582683054492410946921039924160578793382544049812579693138970614351503889620896233442753317742007601600709252743625220596402132052236914893007702761805549062172164404062040125449920756135475875147416653701041426514451140781302088994995428666731405246114940211137526935731754129943699037257028564893783992630223596670795236062399521330333571598024871961273252062303556628055047890874816749758999089507281458267860040821123391415820869840470757461945623303065477268581958873115024003314219336189269825717659621475847095788920872143755728867962434928497572090782373465180542385879047475243669598683794838550683677644812314952510945197812485101202390008051201337889405982696989189434978964543777461665473652115479077933884996646662258443703789819365774903463420288454377011473613510933475457406545617853169811207589297844422995943654112123169221316328051511404373772583465796394911356180775260107639252306571460343450700730943222515346756828306114450302944378515095304842716340297964622166788999075344990334572509321723410934414894205429824287692551364022492126408037190811037946365945173204291679655900025534187677594548586349233485986559757500715210207457233270285696924031065702294152159312685051012698809416038873767754815063179088996668737061581109725765664017686270283746647234121961930741448267192830554597640957821638914320219067081452840536280916004926161653194107218295667409386200099952469656522999992477635695330816329366605598056228409536311429722120964887346673148439743306649266045698364647016474951933672249684489961907266981129014238655948927971968060894907841955716109163745920665429793096178073546337541675356165726186004288724814322696540627409431327830148530898688815681102380447482042458184070655870783324764385381340793176933248236294081692869379347823564749824520)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8774372287066949555948874809445315765764546860578992850379009094471615119884232076406572072816701701767686332423969841,8774372287066949555948874809445315765764546860578992850379009094471615119884232076406572072816701701767686332423969846,2967432401262328458466435182585465026747448,96058703042303192510254419227734380004991647829825620282392063951084607,40242836246231324685605836648913985,24487546847214811400058689153675359303397448770,36348613619257083251618719209004099,281816538684263403611384436740825816132,8774382357617544490145755999538114798441724770965626584731673325999337728119686094886932909333508322931985323678342226,5476898216344900457463124728933,24309206231140994860516101056322872298052623483,786912976241891315046322338142907781815267707935893690903058313493035981952,15960563212434142761069002490130067057099350961365878519123364514268575191737910346035861188877699535445137,96058703042302604031966726726412770399733222111095568911706993213938850,15960489666061841622010476219229002086245978745706510842360545921917952040237997188521977275134683237162155,15960489666061841622010476219210908688825174415884607030697304604891517979511403052701454045152309030263984,8775361310273418055604204795237715692764393058269321124448075051171087015812064316066650856404430952643299830338264253,1071090330323869964250322699432873614495465094046630114848079594366490855982408354788569680620238477295589039119618,40242836246231619887554211526122765,96058703046522263073937153598792711173101637399412576980890596476558609,130748331338361564221712494342735083344509035795567586948695656795138682592010045427949241368622008481291017680,97848928365019022320870829346009037207316026695658082611569799350709668759102804026406667259665314374432509268793281552476351810574335652058321350765296868236799]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 52000518226456424921477535286369726986323326833652337249100732814707682570152543517576171551044602826092385797740549089536062837588502262970068004245228574145229022297573916699554688832772587332588670092663032149117126239967701826234590896136944993648460057938759557970194693858130719103143644503747231257494431472929186151084083370762571417655727027179912729416197854568418037830379186064111655019013202216754664333337222490021388222941139384262720484863937177401941920298482945274628370808235379987393632152453208684198302372537651413609340603228123807421009788521412343591684259186743157682615586201443403682465612434405638500125275432956076992725440890776145074171978217173523513095703730289696026562008568049879880319247475960432901252746723003162813319674956129505741155526531108949087057396460218724854322499134329328301703704873603560614577029008335235480845071009876445241148524527971378910145940049511655532521502343668094952397111053820471563680060595116661513412681095855175370410347997800338639310373271977502960020275664084567766378612470692140240416656485131616902083094117176545503606771016042867821118933896395175523740047469469691230758562086412067435063067960361177062696156841759657983196079403675071110885904992287871181303939269365547421595099858973017598668798217052175628175729065602636190183421775603840749439725273038001492991967300333485500506577794823530801513628911619237610580540731183214906216555607844796112953224374914498672941006445101010183348547158170946681332708779247159937155320831649876032450006107966060528158546450855334979830494521559084354379572790909346146107709993465977410226743386221717848394976521627718036546225920983161970327693939381665020375783655688726396477364664369351376944582319477513607398830023693295320295467921146592407842013223454628324130185916066519972356279830038970155544226121195994673901930721791843062910225795060074261289384697521462171321320034944936585798069679258614264350272537493645401554765223274388904989433313572736815682177607857444132889751017551200327859785801306622670806935428107014880357524109834684591634363893270906440959669094133114518261701569197961151561204120953849913887582344744175295919098072768731466508979602364994058711491488446690234613331864157201840534612307970427085000415406436125505666393755163975598991058206267335410157086799629635277084343543273981095971161916738423248970158519361374925930750990030772460441503194185412254148860426121671240182098324899942699507010683677844441366468069610611890784566395732392298099568794384860056937847537496610224725082146984042074690379738849659760601175464432800560883203245700524374176223858006486553853723780314494263769293376058866267602907271126111766142175125193164642372373456626944986915206111822422694513810769703345776649137104068394666408703076625865951571712)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1948301961099528733219392513375507046945527729326003595420760878837336397172333920329987830154015121154,334986145481679182101943687422565687044,200727545010051708318226468935083859723,130748936076005239676481478956587789900202161197156782809426252280364030836083755388486003740458956592395689878,1948301961099528733219392513375507046945527729326003595421117777876786502890199886064961127651613974423,237829829235782316066820375167908575066592740396240673269070509935519401595398600984753801839878040,1948301961099528733219392513375507046945527729326003595421117777876786502890199886064961127651613974425,8774412569269329292736399569816511896473245836702957200433403485866406261707652607436922484213459025172968772890369969,3420604763223122963115810610569397016619893455144997300545586630543071494507982921696124851,168648814659111443725951583171378674851482249801606803595189,6446390438778938086223589343162678617484156064571520612795079886216870653697980,3420604763223122963115931930329399194498969456712888888883617997692972927084147887942246333,45516262760107638283242876790284273,8774412569269329292736399569816511896473245836702957200433403485866406261663051117039861237930387588627672049878409215]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11241432280999649979089903794796780874133756003243887682386735224341440041193426959331078821210146035445521967245154207712677463033671109092158472394004993113932033459738425632729054380762359190058184178092760673820527855549316235370198273303153177570148991040517035322767304150195835053289207459644852809261494575584800436933703782509874807609292451230640140581062262901888256528309718789766956612892195805434062839202565776668309882774888746850163604292096800202481982095908913936467927454065296369700854360788957207631325470860297492635611906725598065878906164706947350447091476663370639443822405283094886917480552203876384690176431371059343499269394536910276181313678130451396567546100595518150601335157445349642769255089000564889607368979561038920923401745780046342275545564681302203932664434903434446517363492130184561851283662603586191271260428405645367472779817775155064510126218800317781437783262201429340625962510314464394674387077856420929426437676520778741871227409352109875424565126112364307891691526226125647139887819041795721561533989758934131198764592984089308275827089853924637861553461307663812381898892328176091953291151402546516452137837458850516322052665193742397378444420124417307145442646171644020429314900306817136068894157402662906642696832117009564288752516226012321203641357735843132492379837348172674639991353950631244104355203935522183078548754039505785397301824909487646938862352850830340642541753351803268361907543367670876051694873188088136969873042010406350417255896361778408336181323611344363874950676254606023627476236603405037407666001052813450333578861559808225257080530955557241665581231684418643723432091105159275017940175714892957950543985329427281657397610507068975585916337130381754587924333767229988460318164779600375474755566349844892765852116064588272910318976011468483361337069880025747378627796596696535247060220740613066752755121599996441973011204193614280418223369411729784952826152671012571291995101937717845334755950387882937666586342521840625858216856345369426060632416086973299769303446707184232954364145141122294845275106612367335548688254062160591171658935670842884453129168927522193242685722136860630741358996545664142596612243714786711610745081323142661664508104095089085725935066235555113840423448328629300883467179306225065878094600270638077252102491054097727120945355959092037968647617008760603471412476582777562977336713895933115442847246696093094841165991818744072108678872053105302131149675603232650753983258155003269215280851692079463848054609330539359763030453904029563154304233582667619667107822682408137250582747532810664070644663310858858264952545613204475141391019857408266199477363448726535292963383559249266192444980453853969528997529764518068529649354709840990726075695238923971744006772734857897007424468077025693546390393740940)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [588840698406529091173250211089968557654509154529242103936940238287670082576762659856475131250229749325226006831794000085753874,15960489666061772339410295763512738282504506198840807122921429491946928318695341086186960541653735953244247,237856465655971652443889402086741521007408151084608149237499738386615494616848962230560634796351582,2308629782568823617723040095962083477430367,39516261793374163064573034539871232332016845008099810869783377618303265785975469242377638005725706286621592652868846716050687691694383,15960563485840483358945493036692845446802021630512302589041290561328312083761743453273095073685941973524838,130748333584669593847148839004614316988691346474518026688701364182716052200908611723511767609324409130926055908,15960489665327339382533263469572153728577763160647367571802151535761591811088502280912283512849066002325996,237856465655971652443874023228481123009715156785840695007681711387480525711115423368381594616308208,51638046709536622365061644490549164536500452242600972360193116392062657282825101811,11944412233051899811702522121126712704077637599243570934519357975321757360453190221358256786712137629116037830730702731500908794784738764498250958775181746686,1948310405041463011935501689012798569960177333463339298445739795429799929572302901405544692964013482495]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 433472519940125348340611711264939405793175380217969159850403931576245644648841892186483492381838663175997479614528192908545773854869022820077717552129436406639798368783588228086706027193217700118092254839936538372463141409027003304817838680374608299673478074747087447713441092303124858802114283897987583403978355587933980586165023122422371393850283275340489528273795289483670613282519194998905895945854837739100110032413862003828909169688017870324206546812996027599694346406897313436427931029542244622223383894429084705723953233252641287711781844143565916046348290208732351238739083849646035319316979742638124367209492608659718394760965486929094598542223827913549154532826840290512673839389451944888551721687029589375629115838971455924240179427043862781413793870024806407714938883774986324527058690921582995748876784124109384819420536917920880052373779254579983491924875984724790789361950685591694993656107738338720557284257476871837711751997498962175482044657961898039652589481903954008018685496757616790070848815898709729183685105935094448563150585657239429731530608502613995248425873004513389142032573842383104227773199842254092464551377437015488757555623849037806282075368864849832484231596625497192846062056389311514735449968202087062937074152566253283562571016042282100438087567890691728920542502146113048749129584001773720880713125926322468044623892544344612162901560026235426890694702681614325304918259932204267151284422819130253708889605449138039986017546023077578814689416086919920209878126784800778477665664172439103527189577682513957096695343059172362434126940535709152279119278849744431934641101326401228743191694699194738666711524737714806366452394468160358613590006067349796245847513832857768952571285650128286597397913742280944125415241429482505899531989625931166843237185955955646069794856386565889259964877594133744859911607575463549578636935855911699241709798782787214363663805853291026180440067638639213461531821778796330292131854662033154722560257919945272828319497098866544380373786333662666767673484358156155757071683108897407030153042895570521854679167483779757215136242166142592827973752157937793389571192664768940843515106849186296517283175723383283310828191543460523345936269064805503102307224650961914647764760462796841276778808151277959975959355820447510294117240891119322168830226054766313616862391771685374512617584171298244465693553169944727737540263657340501365540386978733107507730502226680478560689958205736077673282692721431825309164008165640371074902125957696500355495766684848405961304302672624754717396610276561726395284408357492692700625609507810267309278581746828002831278166483596391771083933717769356644288239851630656063026438910691503993487266484340057510572592236205902401307233694480073895080210249695248725524268629401180620246636194389714020657860079025860)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277832153358875528195816618219289161628531335639269352148,45434895405768105052433501834584795,237829829235782316066820375167908575066592740396240673269070511265153174320571215503248731121230707,329669314529127012267150881179784618868,562237999567487802816743353711023578458893062216646570400769664025580229492477236131782992667153837171574,762066608510311060968835067244326118298016763872578844802518929267807593343,11355677373346004759080766444415050963145180490813287003399510926217,93025713983785545773586824675591813114790128404263039297919541141676946,244591987909753952336805178617969943444,762066689393445285411557217038710490186443715636080299304473226287358518166,112491940957224730453653995305130735501841327051984960610247579,11419337386787721520779139465323803232990176165,24309206231140994731761874490338382261711119271,37484250253795317373405635171951529,11355677373713803688888579770421054249661254694881784392723575448490,163707095806919658788790017937275737327952018547637,93025709046467816097037114401503002722317458651876762576766440323523514,184526000979609955511140056472949278975223528530875,3432058314067702454724229409615724212792366889337939044181831792018602077402302296457585613,362233777308130038105880238570134938575,1508715459144215123764301366166977282436539495999087570,334986226650931677965757479439770067924,37731153448606597780887646647096991451694360886260985144783053490496114422277800525149434531479958437869721330651,94845505445094658906257667567730884704462530971749209194551430646703069,68632568306578100929778241419802682917345344508867989550785967478891605972195060597296253104533119967,3451289536471948866532844141288970811840432897816233998810064006292454,2744206503623488207387497839591789677945832,20027337913159404647064510268300255710545028073,737271219597302685920905896956612518034918238223468321284329579501,11419244798079120831318392230103680640200483822,36348613544294089948449396315562991,212686864563100137416446630164515628017,2967424424514961720572661024264237173842930,285799435468286849776157372389445280756,96058707983839992750486863872881521565574307151798853702043697294713845,1417727244729089558672982457967620980055141119983297248062710775,74910924814690181254404457723498016558409305039864,93547479535968531620731754838656181510778816046076,28558900526089675536214732529705983]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 39723696452383009897558805688110971789375224430338132693423693852241038941975130760257080637256817387053333369081256950169165115708375827975135642900275864544153034676752724369643638274375055606011080873865563809937138793300843626240066405036412731018941865981715129563867182067218188512413968569994737843578983767316191964142221906072095043521305378620404938271462084791974692566507533790698730646324795386502157996397326447298651217248008586269469047779130267500424984480746048874828645192411108813937781377660125408469092576123915676235169901047963844947877498993222413271018395582426540210282640002261308123366561429490307498364276719342772523736487988378299301620875432276660285294561739117461533867548595423092774547686201685622281138428625631091098022971441895174301859070943995771869800269597782138757436516283269219746198805393950569787650294778244580204497074405364075969813421649321388228223074363216242719968972248083331474407909752126329204924430983549984362044134215980994278537813214374875137075709306501906643260399473745515845693394605576926399213647087112219459605851855135578630961349695974822733798622939539138976951980892271179181659554645563778126982754547562386797464083218284130341058367013993611523327613811515654921740948541643426928163854743617316305331772995003412370051861593390803478184159324001430576734425059938121146262380459554426533527648656767564200990186121257889329968382426736390818138771500703050266114892287296493845365850986672087392385299006819868929682471535331656128221064599837727414018844357159785891594617233999803221827952437824805993722220145203065373348584191323148025680490707635815952305981567850900653573104871795114105282430127282974722431444135764876013381602029225479243032429522403212412094276234249030285306676403174451214018127810143894277549641395762999944036652650193086271925773634146873574745069665149891769765113963613828058047768862248467295682806004755958400542019041276418084307758990757160936215213076960611186090090852207349611964157074866597510068125113585937739035392070125985981971216646127431392901973667397467357855565617467633897893287738501554843190190852522077865017918398647910708315775265347425613734176880184938921854351865246398794775661718955362117806890156972614843484443285051978701513868455102271125095644274846546345014006240747163230205683702228510620072679383226250090091973969994031372199875143244320510416461504412631654344787108967589400120763769577701321119364412558133633843599906602224588308064492393809962564737398892964972683781128848313209973935261035046688633820552840445858767224337475023035506195061687525008338478786077230545986607042316438156328470291414887342048204932304274623304069252251916580731409101173299740446417328851474307264784510356312727343229006568273765702763138906538411603233541675992321119826229795331320630483862271249744411414188471828871956904118344445328493936)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4437086614293694133112160035840,3005544026357473582090368649492814261756933,38295655606890348157704226332222471,95762143633183606036195816432835495235691628810764630683598456763819017,27720756735658504454454377943632114455871426303263039334973836329918505994,2836744688254027244855198807829344337863691,95762145279290765123998979941132914242527456577148078936837764581270543,27831225151697011504468973524633528014178936343057653775770592269079520272,227088439178514468490890264115330363232668298493547005343739744687121015874580,28052094519708376746234514447038537679309117634919591589543835933570343958,1034939616672985705443670154066517854235626433772557379349173002372581027260521252030670545944,1034939616672985705443670154066517854235626433772557379349173002630074975940030869067308049433,1303829360256496996785299493836225799076318073282502301872644001169026559955554437895119021083,744816340558522080520837672309017868441308742640138591013013188820527588380,3424327944299823827264453268090678519083616557425498842876645069661216,40242836246230733957379544970732578,570911791224741243513593725497484324,24309206231140994810961018652428933074285667365,1897366488086341909068348041286983906090097491298428115752996767271545355868841012,94845505442282198357211326883913976098599266204361849726743196154831927,28052094519704156792950401172198854775845359020526057597207201899830420536,3383860045899068356359339917972906351107259329621516603185088927212602,40242836246230734317731287372571729,32453885830527166577025303810974815,11106887368633850757095382315767025271848576141,699390262432409729232522770777146508993158192156152192350568490195,413068853259163617719645986078681498869027977852150148167903585493,2308629783948007657686391240668293463549142,1307901938721227870136988258862202957898199292607080440007962216650078712784221148924289852659,334986226631124637632339302419760162042,334985983202574757716887362800646366469,35537247881445889757286355971548422,294816700972389120584010103438668831865784345865,5566400987311455616157939597100830525013864409757426984208,4722653366777495269352516043917138961684,562237999567487802816743353711023578458909517864846170762287582960603665670058941735997577121800873157909,285803329829580036330057194135986021656,11355677373517644259657745996551185830186015119378585785084074370330,35992595756868471635561607410788490838910236,232589986048735414131384109952765223874735010603158518424487453326998743362233901255316564485449000,11419337386788046475119125415344358490304685355,427147998613824827970747273826700000880287462357649010117746816353824006599771494130988,126335402425901575371541766853822980253372367359258808605884648833091836294477321955550513,4605853692456860080674761553600705154735251965678769489390756853345326580806912736872975294493862465764435250,1905377165678647936942946851352757582967279156284278028129096600788897410222422370657006610224699778356,15608849740805424121475745031522907976953111321609572251410270581264620740740061413351308352770496067118391,37731153448606597780887646647096976627592288422697532054607109788548953508525695539261645810487711398525355009338,562241555385188858309451778473537029842957784472379212926371452969870009513183874406066275188425906824509,4605853692456860080674761553600705154735251965678769366859964561368707082049284491317105095757922719202649409,37731153448606597780887646647097006273081783397546897739349078872238702800650923745253508239033030994124161000772,10055262416808538103628138136742648898636660548156562750184224375743369115844629739615762716843681285486519626,1220729517522685213343519328788055963361536649578191398552849541815470260895498778442968486058256177931598,94845505442282198357211326883913976098355877289118029681655829139400015,90195602027351294558691098681778207170691136511390906159572305,1386191110202297198501844348072095833942955477392496018355758418,159822235992966216088657736580197938582241230695063663781203,324943386102879131272041436436936415283739976746245772034478940434498811084417942150681960542264637180842145510150917376155166045,4671454965455525654515868948833533968579645487164674612659875079664962445559465684780776018854986291395692061745553864191528510822,762066635473549540703055595140897811366866836997942717642376311698788296039,562241555385188858309451778473537029762073004542438423094040513224007262525546769892490744430830907663721,309093609050985249021031601333018736097488851094530538321197392746775854905091813072254711542846349093830538593150322,309093609050985249021031601333018432533233312881646682989997900355737387120065785571923924240299850673052111966676339,37731153448606597780887646647097013683775494585786696660500312878330389939727636106945190218405375536343264896372,4605853692456860080674761553600709678195250803929040021607270732464491619664680517515741528919476856210695541,37731153448606597780887646647096976627591294571223594213691483303536104226749805347100166354103704288266220053878,309093609473006916969083412053560854602963750484033255904244165181747748344120851214275023822793471597353526953616759,37731153448606597780887646647097013683775494585783404847892119428264805409929942346249606764318407500564457956728,37731153448606597780887646647097013683775494585786696660475783969844253119276103217840873497151171551687572825465,4605853692456860080674761553600705154735251965678769366859964561993187837304720024449674761322984832575317370,4605853692456860080674761553600705154735251965678769268684457281608676596349766837457126544509276969439962491,37731153448606597780887646647096976627592619706522178002036774440904319959423851272265919284520529273450739639676,37731153448606597780887646647096976627592840562405275299342278701543050735501394320713696013313662725790942471549,309093609473006916969083412053560854602963750484033255904244165172767186158131785507642931446960091512322735460164990,4605853692456860080674761553600709678195250787471985653126489514192057748144766913932694983394242667326055807,4605853692456860080674761553600709678195250787471985653126489514058226052369981778908794246761230827843069312,4605853692456860080674761553600709678195250787471985653126487321805770056015604473381545172336701343944254849,4605853692456860080674761553600709678195250787471985653126489514192057746150519192835085626365715538335868290,4605853692456860080674761553600705154735386770348819830944520063808901489191317542830853306741664543357904259,309093609050987493413715009287695907771415774488374329476097101386513882578037984656516142943365784003656750265902468,37731153448606597780887646647096976627592840562405275300127012211130996599798928249426986028473975259509251220869,4605853692456860080674761553600705154735454170215487707439242640094798559176484110149609260480658828028913030,37731153448606597780887646647096991451694360886260985145445196338472833747921860610833285959505599813067120682375,4605853692456860080674761553600705154735386781867954358485478830070880446416957289840585895444485774315201928,37731153448606597780887646647096991451694361021077174330436821860049356340156911104074356684798705675078532703625,8151566181394860407578797450,234859472274401381093928820515570372996500384158162461992556185035309851820875831839715961702819211,37731153448606597780887646647096976627591736282989788809087240301273333486082282637645933205352156516585419416972,4605853692456860080674761553600709678416147138466075991626226073788379982208494424977643140747726144101524877,4605853692456860080674761553600705154735251965678769489468588393361066257331379591237853715835395227858871694,37731153448606597780887646647096976627592288422697532054950433695803247136293182381021181268833829943504999130511,237123230356393865190828304135565861691317343504344785400280171068998767689982306412335171333367184,2447661063330045853615373843466377414367594213647761,547204605563699590526651906474747282,536331906915403600253600981831493011,304807674380783064243518685864984755241333400980,306770172625360983490066322442383840041666454933,37731153448606597780887646647097013687394328752650451487744494114067125450301739902985887326826526763512724825494,1243126964710811153896929055707003864480056114427970686010666911409946162904526190265004020093257452201368,1238647475226455545475814171145866975923812823433501386940866933208018579162165868374242265106714237969818,1220729517289033111791354632901319421698839659455624190661667020400308244192724580811195245160541381043612,1220730338108886817768527700137597573318244881889860624804410145718504122666755323826518650888800807527838,1254326509241553880926889334346124237490069564348380367827909982232961000734457738007231813287874914264480,1236408551304131447242429796101576683265096400370503171548710069425250665765016450444184793341702057338274,8153984328181994845281035683,27720473618380732738160041479657447758974787985470000843071342615592019364,304807696158854547183580348111255441233204585893,4605853692456860080674761553600708773569553620939208906478166941431489952343849273064638614074326282122929574,4605853692456860080674761553600709678637003021560762562330802759879297409053720936098502833561761158883550631,306770205292468207900158815811789869029473232296,4605853692456860080674761553600705154735251965678769366755189507739476791826582622876566684406979980209268137,4605853692456860080674761553600706964318159287873655413277314825405888893242144711927005286877694793137366442,1923968830258915766043691851603377328617039407598100063900238916339776271944436049591776217386914522539,562237999567487802816743353711023799355244053695514576808769891166856754025951376902295641583389149078956,562237999567487802816743353711024130639068699642576373672666775562978122385097297581007989973960997578157,4605853692456860080674761553600705154735251965678769489468588393361000917799613060492969708622723548671223214,234859472263954800483489798107766541657223354419838453010895577624183797461647614912107680058418607,562237999567487802816743353711023578458893062216646630271914988093791365705001939772368484733881522693552,37731153448606597780887646647096976627591184102840476242051452047054320948001596665384292467484895332468101588401,4605853692456860080674761553600706964318159309267826030863616353781144970023418864297992284254237542479668658,4605853692456860080674761553600706964318159309265817284745512767378015493169936494244195630202629825335764403,4605853692456860080674761553600709678195250787471985653126486225411916778578717101400118923875373377113925044,8304966187643481531328067611614297456297566220215815649344521387084724099943775260158489515339785546163081224520836534,90906335378340965655629906168140925601422090958852074466236299190576567,15761154024512830597273418326728009375824798902768684656752905072716066364092137391327160919193817907832248,2447661063330052499755352768045741933402898299725241,15761154024512830597275360995620235104895718364675508175659547479555118503613389203736899823479023116330426,37731153448606597780887646647097006273081783397546897538408260560017251620349168991058695805701739624702289225147,15761152383273514807793651106601562187905821489314678434924797577544745461027129948902595376860170201179580,562237999567487802816743353711023578458893062216646570403327291896353827470068700004450481670460010505661,699390463324191176570644913402443529532798872293974895322983146942,2415138503574236987817814720177538822673020399756735,562237999567487802816743353711023578458893062216646666185394811472610365165301508894675305917983427241408,4605853692456860080674761553600709678195250803927633852726849205278514929247885856125227898179378888719836609,10000216209732987880323029331151072690188233830612337734742537177912252413390382933261533251362954339588089283,4605853692456860080674761553600709678195250803927834793545168004379234588794705993043927629746480488804099524,70273807532721088019682911812260386540889179668971200223433609672014216435717689855733874206821164485,37731153500122914669077564947944440259150848515157832476500154805608844539944812778408493685645032809528205354438,37731153448606597780887646647096991451694360886260985145347107641468576832709576427480099654661288187501020816839,562237999567487802816743353711024130639068699642576373684359323912178547323815470743881336628933199766984,37731153448606597780887646647097013683775494585786695656065943528127530363522775723323803046345199304230387688905,562237999567487802816743353711024130666033586238215883927355698331451482678043074540105103490544331498954,15761154024512830604238007722163012203138002305100176406997598741145427306499963118516741463172315699324363,4605853692456860080674761553600709678195250787471985653222271581488566659676696375950377379672905657444574668,2415138414365811675823963174526162668388166695757261,126620033833135487012861852729870623713384323885528970738317622603394849927165669249208438597692254875933582798,562237999567487802816743353711024130639068699642576373672666864798627353365723161367785619504455619814863,6100823422164656180511646136909507276981048242449639602570098686199737681552849,37731153448606597780887646647097006273081783397550188748463721284323771073246468972140056523147702093958590080466,68632568306578100929778241419802682917345344508868001243869534562751645902752888660043760755642836435,4605853692456860080674761553600709678195250787471985653126487321805770056015604463478024858053659144751261140,309093609050985249021031601333018736127134341141510282531750150157071090156384987915944114858690506789456832708584917,37731153448606597780887646647096976627592288517063928211896716159734485045684865412686203028900488409757153076694,4605853692456860080674761553600705154735454170215487707430263539499693364633090951828335428816452852035724759,4605853692456860080674761553600709678195250803927834793545168003487063218071524196901778492069748661572183512,45039521993536950533286432213102902611006736428393491448243820235892498276137789330220352685456551511324171332574925753001433,769554933104294536637986514198306331345144804373567242092147068429429482970,90919667256264381965211779212920585863823147282446627692331879651976667,2496984468527374862282905020203998138418906016097756,122913740066139847097500810818611815600836154427143011182204332847170272031209099201485381395003183755230815710,127867697076678034403129303298235662147531158286360309627277562806645585395073816058305376577241563622329656800,1631362118698151706286131990365400402890893302261523943,230320499817101568443089604566297887507193859218215592347597129703763061117087096037785895069394409,762066608483981782210548650355626071774810139937177664590764668336088393194,762066608497147024510169637935782246783910563143520063553474119165882246635,362233777743949010906398364196523877868,11374746790744855695925544814068252799133296109,230320520194922516252485316741012829635349490918708956839412505691714167221134269692576752478561776,1043087263133796477554466595281889724091430081310001401315055800995794261257449637386727630335]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12540700052766228068919705483970093567270458534468744099862601251903804840613931523996633075978314158711739671021363591856278783369865577467062986077303983964489354849945370787962101719608610289948458778916711411314397316446705803429939279560773241200129717401583025133925750075603740780741073455714362607936359131861178308540481479594842262920377914035205651729905224692070520903173428310594464501855878557471107207580327031419069627238452533101736132150564961444348410663177133755934305690113300472676529426431254097802746945781166097447122937250551439863971874432798466226821643817338282871809074498236530969581083764060039896417475554769992045070788199133621518373893710886818807778664280633073588799813099746622070660337013238291000122972254234224435145562948302700376631722184739645742926369526759835219057400291800927519109348191670005124153129367847996462211076077853646683907685365482585764743297751298976748784144037467768919938496642187380815343827903788138586305103532261212225182252170441977769973833546660252245988517639570059799021514438714927562037365585943489156334422131505044751171629370867894289205569535225601633214376785238625590777117169349740639687260419351628500442734981286692154332095970551169446805086359650994723176166203084859055293380183197854938345350385577352082182634789151013947914082790988984860776750237899648329995824010635883881097392012489966671003773877261779590233442424197621083168630474862694539175754212362215571103525919185887097149564715102930071761382936613657302972963378477340930599985786882982466602138553911512062533425405941374774978621741096849050858508329652818207435001718889583991186728997506980857631625622930475252961967985663557958192012406097913265456566254985537475899037071159065414288879852073054872845230953525907374871913602486809516764517700066199367709301554192885994238277278902280798890217773572178671936658100430195068400441932688048441844905590718607590282906112829180346749234749059021870606795060625593735259594385928174439413066138729464898348346255051696308981245968376891401520449848831699490801764219874375282693998527849182206774556656337251856648334756865767423400312519859947772058546633416240823462674029051473737349897084476009543333137683022185499807722132469967608187926190527912424567120491721936629701520067061939959864884480557047324234158339980383223533649831009492873818223156155571105625691477765579871566633013812289821562969969849549484470305612733398676960299036114207449592459366509612070051275388687229905115856144141374374630015954331262659681034405695498449623705933763932147913069792226689112219210004974957485136248997903751115172209898282668657419050128673800742468638062511934603335108948704928270558162067728781642231287999500485154923798843002330338230079126869168907574136274408670414562498032478862210242959266671009666559483071500736279745528791443786150820040085216771306316189590611001562270397304279180148736991247478138107739042134187776509350112079210879338058594838605326626744462991353688348493723498294832670263313849369464571985027627280473430583050624088711755756957489559198842281057807900199845694115550609134786371922051826364908836482999555791320933428819678845406965781020209737992256903358431041067833968953859727948909035469659414003460207579037530826361855516269692381467101043248770248537727552414069128606588732271546116740764129015682768933771244348989634569050210739584848322406763297309443679627012054643675321565556119402356746995777153131184499959370772808471106584227726407244006497495183911130588755454867086910043212652819126758013181530244278166253088529233055610739670694497528021729936841150398)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28115421211822938942350489307482644252412746214616255402115055567734795440456247967538495989249,1676260545033938506506328525804815368333392935264593415,126620033829579435500813016731191326851075218815064680925970990039595475104227253949671171863497164192919692811,230321497972191156805806725594943233225570372055552862025718030581817114173450624356768887024494109,762066608510313471375841592622674357457625652685734569154524496460100249118,8497352783755351336673564218530786171535258802029298063552597228289269264994345801120805289417875291057558096695109157,762066608510312668054076720196911586581098929451583525271142306886317090342,20188924577049503325622475493287932984418035038981039657,766336932783044080307463654250562617605703730420229674,70296009876373371146624414428823949237978313197850977602984911458144126403003102818230377380055693488049387950863343003184,40891873363220765341700304240617009,10727094632424571607927543906272339146426021432771782780092300764722,294816700972389526311517380612138075193593669171,28272936919539926149502554407440262445059439375592022078408237372534072891,13364127456572158653202465386655035466870094898277497873980,198775642041618822038611230692858972933859351209537,11419293822666791537331347980840919023751374406,329669314529127012266898633420898018887,94856448052409272069954589818269069956894803505031030224857802649740872,37731153448606597780887646647097013683775494585776822628722016285663218589771094217928246092107194991512582727241,37731538859404530071181012408676023462831120734875505291309510714446088151259219602428967649636889094254460249675,4605853692456860080674761553600705154735386771994927014558243673445699310173673899947623048584554698080626254,13364785950749874492047203013352335110977574361691255055952,1047492174452146457830435252619146544307147163120668481389512290620878878141848825297180746097405052399454001407574,127867697076678034403129303298235662147531158286360309627277562806645759619645679578798669825040568687653922391,4715995398218222990406012186861285041529503841655519613241781352657982221340163990982858880882684590039344734,562237999567487802816743353711023799355244053695514576812790448091442655911179901838000518642984682628703,4450267987646704729859762746436442236512,384493973376812869932335848430459075503951964150613372226086464894387872441954,126620045034867168339710156744650335072605194849937182568147945319338687815934772596993416509929827726715364969,8497372323629628815695496607303646606404710103982755804223285131696304986978441234920076935547079655067337914484631148,35537307324328440208602873052472941,575864912907250656433147203000925792160005140075925834292115275967707832448888954476179917345237988109938297406678759031023222,2744206503623488207387497569375812035716728,8497352783755351336673564218529294201826029442102831916808156765768967896541953757968483897487195812566520496568510073,4287253527948847732894581495594013957719479935934422250114468464192785514814891865503329693653829319176543255661885105791,1047492174452146457830435252619146544308052120196019473448347975079182557004230139860264290999568067948171573175936,37731153448606597780887646647096991451694361021077174531377640172270138498102045325577030588645365690125084894850,4605853692456860080674761553600708773569553637394857106078523708711872869077630770966906665475203847883433603,421299992245125909206065072940873746919967495283319125671461267084,184168743150453752200740658570087161217951773402771,122913740066139513345448396605800916749495987787481584069949202890266448533549929758914651400897342816863233684,287712713940639421463494099947699893497604328018481292566037931676630907125201578580504538243368011248888483159975704627117139615,570245937199630089236013262306954917243953443267245098638361394932158294161181421145898003255516693461469142787957030788376224,2356942552601718140628943666769317782656632474528268471472194648485734728045190307430173751777025196390259143560516867854538389956263,109278064862719708445293032629567313507834993618564987209131689,15456627480769635782546822241722250204752973099456149745125172542752930020709492426703071409975620054132394,362233777743949010906470421790561805995,762066689393443678473306429962971366930635344618768391928000254998367807148,10036451587805942882129884542581251566474634927,1037271317131926492362373580962616614738476875639679639563715742724873028017317621307520804436682400496988331288242,11023285452938760639142442221674601028179502474520602652687655347897,4480840231549757794936550308822890161856,232589986038288833520945087544961392535457980864834509442826845915872689003005684327708282841048771,1886785734811591745379019636366533962854494197460447434644232650024127858310417203297231646513709557446,1886785734811591744650459500853448559902294279668340058521975098213002896559900894229214044812730279659,48984910708043600118605665382086100937864230573399464416467895558324002112661464815,126620033829579802656185846604026126103273135141674158431180278364714086424735781625576276432339486627174918101,1037271317163285107538860906021465715277691354506305870384393612377218816878483771795062419970532636040510564313068,37731153500122914669077564947944440259150848447757965808623552325785685959764177245691396796988835808132877887470,4605853692456860080674761553600706964318159304329303612781890256408195952789130368241489884452831267492308975,1411860680674516309412976909065354629326032632490582753507431295406953725984575384970102865059098759857778770393338734638924815808693808967366954144868348,319711024989692459860170847750388075061425939560698122661896268458761230344067577814790575702613478502700593286337509156717479613796820991]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 112126417555404170128437219878543605176100940075093395385787882937609545298946541647570733929557353034677754246343317389776266947745409914066906179313029877842760241234122268577877043891657298406451569722086704044572879549225098979913454891398825161603319777487996879032627043985912434018466299854148518436910017451795219730105502037925344487719906843303867497896107353675539856189755594567334944257205266717217818289072019593257026137587161970041023204987521304475851159013550152302598782720807644110166862988585299061334507463284235171792791380837488956195868152920735744239949014661404917444582132752014563050949610334884015825692714212759045572473938910727915837137267659781425597497207937963789584595070951009473330353468003010408055635763434985882940874126948255989121967272386650171632710509777434033971711125133089596043787865719463796896601307481095061151879784903738043809213147250491959956921806525894346044433057793718594532422719032080985764988905120461507981791351854268567712123944253657491239049709783880327612328151573724171359038505472345039814011654344834690125027077369016382639580544091355547922996763562570427343451701501065574887637112476476936388978104132763778244842673382732618853597074819158510600193962253514230469484737680971670946395148097719177237937950744941669549653555061480655525063595784689123024255395729785241695229931395927827526798628445808793391042578927616196165420340445369564641680623021334207150284161335976427736082663717931054775375142491468830328052805302791537139065821203040137191003205603650663301887643676700160653500133146105642960848209531679125380686327577703653831587975631340110789452432577987299030077025282293871437419625601846960956416351673809200533623766515101442195825583741464666397706893966806030702390633967142846773694828024000287735077324343417961839783739537909797889354751438142471006249330005701169242745255078516946291606453120227619846395561802462831859685412244886487140083795907943560737967404106829683252983185237256694669693317728878977440326143718368630533543085210969510982275596684503469623237752484583367601183242826586199234493337360328297375274183176129723874495856087340054525924164975660989678962747710446241422862600784697265156785095891009540846074915234556471006788364371689169953991388229876617125898673559187443408586307690558431664105775964328360503895619076320438535770809230493195649492506186863177938648930676706284633763100469028028001979259657690875480781462792998121078106037548476794384288958524366089113142421869068043904045276172600095958972127988322503521284372379022038676966369078664938915074158142448099634997029243809690428028204914704201663340911558883932621507501416717805829629216176459216993229622155767573079338362378988228407645430756294672458408103207065916415012498284754992011530753928532010613508084060227081752655173523594289286741742076602144924197218606834939795319765477116643054785449855869906617999768641768907950782684864707922344959424204068298085501409677803419686005786811000191079583971720091715014182)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1037271317131917743359474455380182025038013964900205627061402665822418087950457596826730270801530604040877586360479,4605853692456860080674761553600705154735386770348819830944524448715226897467871121241164684376047744832350368,69618206719040396829219602616489097449820865314960403022831713834960753974961367950642171346216214836140432739347982297318,93547211823567015887600371297213936844054113429738,8497326630036488492314130583345138078751997230075501318402049370572243455922410257013231191158461815293370250698008922,570245987636663201479438893117666203054033636106071567741932987844463816408146817597734497702869780966752486045692176749406578,766338759660090743937734080849430202699064129757653371,523346377923425405530244095851802486305965351801626712763809194378852761267391925838802116779191028763102981522565525,28115441601772015613207632355519528587954669241890758835827381054106822121965665433841303660958,122913740066139847097500810818611815600836154418914885376983938567995955028118031872612098401381460247683639711,8497326629944645514220832629243243311628355113230416823464381802566718325890571119001763654662164223304253014102092207,6699968047180913625949437455435615146128716649197144947144789579180473,40323965894318518569900167128689082,15761152383273514807793651106601562187824936709384737645092466637798882714039492844389019846102575202019771,1886785534554665948599514628213308062255616577742397807453594166924871023881755250800077749885260114383,230320499823567620663809492986039398667636954662817648463795791384501444437813838664073003785103824,2983752657320406318410498501403581383551451,1037271317181205526133442437677707568828736234127322030573069017271846059857325899205307710122336548670933175478762,94759013882829318070823141348160175670021237697794292565646010574296526618110513278853198111732158033934435958701579187523842833422434319939089298545543714286064,11567262444186197940917747429198645293837586710718265103381078894822448891478091856846480170397746646211538223176792905061937370402885734208668615321258666495]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 15150848765502422342690966338236198527099067697445314706642789734473387074299752953314079810366265032189672099114560692724787298974366220345139561300540220549913074577740806781017883421179796768966492519365277214618549573541607167080533415418171890747884897649366721807151807954711956318934189442018958338528431148383312122380837415413300689166619226347776690591893187563437931230969858589049634317969740373857392866955768201961883331211574664671489871315749220862469433244646773996766899208298043531342812573346444678054251508776818185011137565060197675964369721644282845677700590950253176783114987906066827051359061264227878995272692950372239611466577025336924086597135094751009770609031042856695834605588381691219100924477594243769849820557950423782584380406455628285112711436113060706705447595282056558209436259991548171798879367652449521165317187198628120265605369255723136153969651412876502175742531783662947422893554079255043163018849951586212129667423701756831025511631313009772873105733695812521623121295687131628008233161172487385670181365000875575964863976030141909660570093190221253286942609157271582647886618461864981193131181776664429232160567557261612918590398726169628304590809473786998727545296713245600214801124337221051237675761136911508618462560432122808022766419273655798518302307864709641447307428905306732788137658810940254540793827733440398347713485333341042016905723802838134796310177389869640694427059276047060400090882396737441446394997137685228009412029538836691082547304427579455126981359366447764934837248800058669816608487270067582901250256165092000167307010731098893249817732868993636448698007980832425610735753094807292656715690118746462804906682489640245070015622563678236148627061908869823073004942575810403040312938371330084722491300890517326269520458161033723818914975553669685345565643074109251074442420601083621031238122094623490445274610800979062279254636463219948446307821953354564213563260679090092868562813025199438941528675042892340827263380586996423060585814021378564156170286461278494806797388299219887405528725599218187529720097032191345371510333357271120983614802743061234489337848658659168554636257434390093877408858971729093878230129819776158355729793695781053570810898111986804994810283993252273907459431549066902347829892445343935240391504885823104983228824969219322897816909047830624384588986506708982441858412641295722520377165801199058823477901239786335499679304441476897606286289503239487648424721808385193041587164427550201467702613260172385161293589805691928788270737632903477946751045836860727415922790752668082055724418074798372427235922861273855035224694671637985565373236960922712819238950921058952601967374376092101805839536496247395547348438454878960506293185915176572177653173199977288749570699825396409196000408329250043482642721)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [162077195390850902002503035978787256040643601140679654353563,3054544683218241194791313362991038399261344,32453905637567794638647164934564529,8497352783755351336673564218523326322989112002396967329830394915687762422732385585359198329764477898602370096062114549,230320499812624262910967592661927324178640870001830846459758850827156991648666121396198975138278354,28272802101705035929492652007069209970245993900451295412947376357303757783,762066608510311060968739286273022000244369367183381950478542758072671120344,126620033835595910316142241026047173120973854651514447471572434252498933490892145372720913238372399982116449279]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 550209039960428326698604651450807924852277035381247120916603677567885916312001258847087610444866648698313398927602085071253488901722158935201818291825423729793594470925042826825974798440542179635212521703171987656752570633374980637176147372307646201230555678555131308767631147587875332855851503768182919388767751225067335316717076775593234333772960272890846866386288740642296397976259360298265361635349236596558852001699598536460612822537306129452574128909448158905164326862641407075608338511558591645700242458410866792980249795098935444597541706545152105841548250230214523197860665295893782997457537421108146777627213832008643420483178554077592692372324731531185101245730614185203147969537717895408797774159371875401009935606518643073885379543514281549383669496782916129206251376235318180703833773638444413179524683941325670109308581020641337854261805105706868026555047714718606643965718375196399648045627204628603442029622755473172237303622642375378952389864918523518982109380690377387237250737015699266901122097152504233344498907500445137204342150536366068307896927646026379346188763344306423989340137856217743463328754748951415165479095583897647195730583410468135581882133399893523246649649121989561005531511088597406432157627607765345968404037890636480012064296139818989316760757901898333990920356448651802197636166877870742507670063020410038985486644218729283626223335156943276222216835730861636970505835305842394383955593179364958619362397360614285482444533710927525536377228063270954542254789844872998498094665642163900518096871329409150814746166822023081693624384890855116198230354006905793031599060537703642748831467977280872423842829288198018760959534932611276559232854303995118383258248599333143454740046419562263853890259823861478758604242068722132365451534095859605136899035759301412139875038839177301962051708153443452613845339402600780205004256413760236388454609788488104045638389252670039303633896031017460150474725727957481993384011383879940172812573642806326627668969532791124170660726935142427274905456868609339211635687888898816860551903556912603771733417076309579368526584300983467694842746813012063206706282414201644735180562279627091855871637347429935738724556714002868609272971973111353460956066746416126928789547938830314390779791022897634417951726416011465980008646306588355992463683902092024290720809948818487801347011971915459356484301518583616946181614882677485042075472509605090127411928407876034995386330201031644701899551304308728354500769499352621040208687314829734831535860454304335485223018234627700406785669409161761377192176225367765285444160649419889166111864322856699344309352911516233226395535700941340903384645893420384339186104784908953019513550418366676788545993051053302310602450331230347186535415968575293459785597278978746975536341)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766335836433808614193583615172127533422682473934990339,6277808202268660090790378391913764219227239860824564673543,127867697076678034403129303298235662146868550185627874056788822568769277407453711082017859698169134249377115185,1886785534465012491211046023193689637265910119428127245581722858344661258393607759382490835107828575325,28115421211822938942349495456013643528114087035252365361931326038602230550968589386238883114079,37731153448606597780887646647097013683775494450970506470412184140963842124997268611314492326793134087919315823869,1886785534465027908231374726579596454115602670874170359722397576123901912776891447326898223642470100443,4331965722307720229812894742704073846236,1886785534465016469796937301486826880323895293994848049230929237126400782105422904658466935374832840163,1886785534522066407538449566355039399537809699846131776113496183184866166750744803198762689015731826158,69618122727194554652018404712986449137248515350260351507477966601740296069849726421485275564336702123531557758158948642303]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2168941418426616326951924962654230129344880722606755042492848588399379204123424141793628547736443871138280523768883838893203279659520821128216401832344279659349038887529594024152018318185161792797982625442425592279120615485660929011451086672035834538275738265601974784388420026966075123557409092076236257601775206782415942860881251592447952911556873996941742662422378424141394116311129991540228586563341419713568300122207684020646379175620973001538575446924044057643360703545096791553930490861854621804710060792166587643563099660181442036024577722142229823471967588972659359391516609823722742541119072993510064485235576326234158831903259951132097762319127614515104409932701755534360566695229634666198783689645574559859210927009663423880852066197717832688738613321572370464540215509740297760723524457326892617881404024371362834288068235834314194218659490783624451377581052695449614626865122405732984835853425819941195122220643199122462059428253382397432624513539189688920800721013850192762971475172298235075487037139759163849674406743222040478738615456139055926481354551321463221927670303588976854932160200904723707314621555622262050113999696171624731571229986318692562212913693003056931393856542844007980484954896283345166404933242023972555319441282930242844342043602430791367306053939167106764227175460197799083438205759416495685302190179499415233372825412349069466437175450435855366329662725651212312708908742529950743593476794390964295167394282895123344089683561126147964623438742022984494963028773330149297042281002405245776535863424386215509934082444229938558766921948572863889917982243163050969948388589474463355578073163641745454085624419712602539213230481535146902593969892599357228317860596953661523985872733237380287974404729257768079419538095898678724975541589209795880946232588988690138345874133750155231993497604381712167358111831452676740096541836658617781431382875352707693296824662423664208781793541960240801773608271242262496038543795746208988481819871384001900391275571281104477400110899503283562291645019382296871145942843274885848513286805882996827534534399271050601743520023675647809754493451028961304466155201564073609808376100288717854313988941166632017885497141633549172981185795438125273789089252734697035640101194360377344315799199223820842530843554342850401472011071712529776295142824614040755995981220563154041016613713804261959008181434087477987453496145195209082030226851264194286086843458610955901850980636445667197279722794601006731988490193356230085670423506294714708121046407270529260247491201047205058293550823193137609733044359745073729608001049651589945619375206384773498353470802196693382326214732403220191284677147032873928486761232784948980713466686073338350902406249420661031910217769504567756965813990681947883351264494811839836966156957425562947886357611485159963679667556483904698155161915113)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2532094845345707894034081276656897763152039488196891816237385739899618242546289427551834417882673106805493881394415382220,121280769051554549021783025686928068453452995695918348399617370493556044665681461767847202725019504664392085250,28025665804324347377633921908039606918249258743929500303351580350382143840480145387225729839091,27846406638406912602042298687459581640076729525286897913295599990838958286100971757081590870004,8377999060861584600976864300911727501056346754603376747019506411631285123568567027840210939523065,49983778504182150431889271479638394562989670629798327164287057229399709985231974399]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 289887258396202070312995740020246454704439746188085691135744673208736273566549578301075493315670806675192722719560001177775411222929583876320736288636462412932664543320470588731357444989665811135912873855045834568766394658395655881861667888533930117582933196700481270200278630192418513238403485349313776221590384248969940927796729318581187734368956090485984938438974915616001888811244527286219095168933566399641660182491681874744840049586786587569265559793566646384218390789526434084511982126927171484875054687107016896624904652903066376359346524838757771103208289888433131222742858560424976452454273011373115233078219872958137875608813931737827347924805235116531021745216667237960259850695392178843190928651812892111924931427601106977986568676808335033407873911919086439373482923057005182951694605884946800783578758893739775474969077216579475235115290527844332378687724027493305426010838285364297470061314050939029545136185499548538729026909159883191912734194187640880670870440327275996555289455212212167018639828270955405193151658987246225981197110311403442567176430926316267168273756202750490793246446876613574033035510994587082075021162963704281638715361310986495143021416254333425194099061942999227392336717864635814736941039356452281371933702209040261149474979194254472028888258324426912093317358208319875877464767421252913939746090742223983873652895940630450383934355092622135849959783664591148759215542912478385731612783886098352151181400895291448525167284432854190446063782316313023725877198174314254199454040851278673039475281862283141645146010388137221729439238659354670538752479339704882245878480622701896800175233373811277407286524012719245943386333700702993767067342753575669952760017693322354337781362479830547781811360342406937145830003092490148199376056519368019107543846392822953315775220802034728047623391055220815384339713156061180630485612881087921438813106457767246868823015661736019865163047207478054145229497866204983294952303563568868402718975118720224726212972814219995971393684172606052217195974650881319956822869754688373361670912978665702952649635237282494722317430785850007353919987518856911078709470258151671678186756495510719178610540940086328380628125854106861040187688259492050693624787974785729977675122916214290287939809147821737966971403553276475247682165169600777879849523501171333941909143761815310218542129775971335007130807063391270049494703515915791825858897003424270147922238596478871491446964291933413100558762549155472205232568365774459746461756756027128221613800369180441926743165140827587439208933254073863940002142568045028242388885523114549406810626881831931077803099489111393673082481525148177830519486890441195206466015879683184323679735593573070855835914421657350483076667293964611366910765588667953486401996986159511288782447685242744432)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3383881437458313532037887932555943383297553274476075143819842941988866,3383881437458313532037887932555943382973005009041876790191873111207957,234859472267936179020601594167550403770591713236856532032190664708583820121264758378553027820892190,3383881439066992494230303574499494660368049269623182311460307841691812,575683032009060423633546409528965459171082011719898930335230864509119426085898201906086949211462267154669,68632568355470944101290248410497984738616742250590610669955006525048972823086293468200338017533145517,1013789817827573429517725919161417396525566119066888645021971087746674770769358434835333988829069674614826972852735]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 774841478932655882190719046237348949502308923791186456704172344067555980528394922295282984904505328647189003391540462783155146295294324719734531605717821768285406551413823906965410274893835831977098267433309619704887180336806980521852652348563594861804347164359121079468808053861432302898498697194229340412863953910449375795691601283680134768903801600924435078814414771998939932177716909527703469766372526309224247284571592935687798095488805785873840178131693694124839922128840287474488767263127344269875581378315588822562581749019779955119689941179935981778174947702645275143196383924957587648953361619901875941063978170535098662666998282774597831665545810807509399863139628921032156153615449380502401784066625732730786159895934738684509479317241106429053312569561649035047456534882764466432218678902544003109892947265266957556753022711126739492763328875046295249758672014303856560877180401423072087630777211179479983911775881800739152230212838833040034988032890886198322121177492332276134487565430457254632830660027867981424022227215425550992608478293838134451439690592831990051301568286599160909961821786913103039791543649462993857744392558345491426223521761252393176142758613592328994763268142754932710325076502142819599125179783018819566512546818931588592107345312211368402547538457896365527378112631094543749141416709811816981788555852058266500102203786967438144976503311164454379984078785842839070796276015153070439598108809596848386880080091235759510401275739115435208368344554171194122979636833086265774656531209774053212371024862465457177014707776833208906037672006969451610282986645633027301525416793988961400848729457068990953068099497107104383467207912548498593991749105091046936264523976329554172979162412796890127777814638984273769847651769385825785623805271403693038596297066014575468388365535257560310519559084911284875459256610647008066978281896192759430201496704145422420314094256687681642043792453427743411582818509909391441131930049781413159998294509167869137956660570279520120143508308556314815137728553890638540840306046970786114624418962354287884989149187669014193457109235357135388715814763175184866712978123044174603704488905423528209324018006053720193292906583984530997934022616825139501494318809791250135437185146780495128525695944902019963915427698331608952205771294704361518323365261616565008302437801660929879783891365971402011637240914726586547230961385362070731365185315274282233716280367363612274824135902983459451433197386917291371692881322755040062470267664103012477542686230105991865361718153002485743084106878498332470716051470861385785876048051771029665051661667480552980924094974882076095269502106125482025504780244634059506699415592213826639918132934667887726945414378743390438939617830555455210090139147408518481864885112915325158194801001768279581264131141179021)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1022704963484080160532690602139487248514456828137078122685725836835166820915426872443631940111,2464099878860602399520889053663004332073411521131045,8377999070311211871146272601887854655639447380514401961050681971469520976451758451330991123444262,225848276956163461073385800284863743673743194716146324137719607466278953101418435547730666793841191,8377999072300504816785419170509383648226730740916226564261850912714316945686052414256757791109672,8377999076279090708063712307752441633401297461719875770684188795203908884154640340108291126440489,1022704964212640285190156995459006215650842468238672962080785741274969209641839906227067400842,8377999060861645420540152022701328308557733773844907069301582192738481041418676578796499831468688,1860308493750390525877373043632787431862089288898987982242429691955979732916482706,8663553843971124650589166323380072374448316690892718424282429260600753965797761896428778355074706626958121838145811097,27720581496005167975295712608167847848297841453168689152603887426955489947,315253781128378919314945038102052532055441235927927509284156578187289272126136386035111275565604923032559259018703535,777061299490723577190622204221887276449928335036674526997704303965957632688,8377999060861584586154571038063317886611940612589218614693534528991353995742193521715146798510803,1022704963484080149677071659919838609205559156810207350426456851683514892058247125244338877142,121280769051554549021783025686928068452900815520280922469814097865426068767595444321017780057988735290686157527,37731300335548467103743804883302912045789277892116631790072641997533373097406107096763088529351307700184279003870,8139014636481594016816460401698323902635246474176253701207253482148635265942111844791678647732332400250016556803797737,14804781378363592409885623252798836481066994082065542293682498408091355015091281473708518377041005660713707,129115360323776633305445589865279997442661881539735418988102059204312196366856173144037929679170826974517113585,14804781378363592409885623252798836481066994082065542293678478743338143160106855851068826092862825954390770,68633002370453011112690028415936596998360353486627863142878429393095663916225919388146803674580103923,66674807898899932929099121527460350554836264839033274598917658603344154568684528122348385537710293754562873349517011432191,319664477524590753425151981657267428486335049012770308774580703501565678704408736999520953139522087630901513461002613005029850274699784966,2618691399886992791447086663455792858183189249461445679379033592222517824606671272309818883830322064690164203190178191172949596976974762455818,35121180900956960499427529864087126259010388679044470159572466527915776622260127236083836582921502610447603242222894717186836,2618693443183739131456635228928017450626883760288557341440483115876695377363839202258778704841788849291865198450873193869670185252562980156319,4763364551598757599547619753756358136808330813782312581620243735826335740316232268475780430389003999530033916451381803454329631717,1439640821351167478383824519948527953823751125751716780640172322358064863936946168857927196917093522231655668135446033127256916015295948359544237954544635,2351393828441480817862086314410990940398743578747318709217542830592801847879449369150136735805024711502149486897251614865421955609599]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 15210052823428106287548310339978660729620464730523692992845479306350070149699111318782028685103603712543326369985136722850257981936970347608398768618077911175066882737764692892475847935122780737165333432297698333590324799878969886480880441818916987005222229930055351918733341442392771428031138349666692415716745621903004166096514468432453296875973718363974848376162886013712245856268333530201396795074343944951742468754670654570885137674753600110080134061462302405326651046975984654065845725821195547215090349123422148789759541622433258226224906472548750839779822422070120262364661998379923477316234563480720830576274498169169825292494198904435569156934577266873056339194545475719847648420480868277736371654640064413515235112803529622814956323383788725495009985825930574665063642247253777517214581882231083711052754858060145640615861132240876786755105365216737022968478768220568038122708516988782530084962052615182839992054266469564721498501960153080723629335180004823183947754932791285271867228012896078366757900948182840563713975764982455197486951148187759490482970050307514483020275102087171522517425654154094974858486299350474327255792894437104313001391851233477654671052325709874922231575523622343640984417659722438167435548215203279684450192060271012428805852084853932390409004133890890645727488744429066485016413169867441056816126314312773774711376393293308870441082739782232753541022003057686903787168568525814511198023863375286280385392863457467386668279796896179235598259164097950305432112676799178167022756237373245790649585917196070133850724134663345041360996469453086086695567057103325101139396249823369825335567087885140840050371757481015001529853651098439025208754757870127315545218668360848116638055889565920901528201407262484290832292235683797024163129051409790292510656258328153528327400925862777537507824303837882224427332932772753253741301568555070736290783076099565932149864260752500097821242807495306628194732670329561151692492506232643735637314084497634398111524178869793250963544514268598851484277031261291028177484734776620007242275836786413719559271102843691189265741269613607602928038644919176963550254279852727131334524534084822048274664695196661471457150012337044360917707848774329445870898390937009140870897776727177346835835992142882454150732452666065344999887955546885742477178243136781416972356413195558244212327064577611484568843819912950230233317039286847555159069245744734136095244691800653840050046495059478150286948826348024916490860340502624130906222035142895399489559590699760510251973719444002213298424315189828088278560115143800607609309005496237114337723959658653152175694348595959333958599073690876321837174826044670053707122904100729830875655936018807398720931769444920974439308440988934781561745208363477497471188073377111733829758810116050960931154785871916067322830778255615996022336508581538766454045144017377734564467359418929165678669001180853)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1043087261797744678922090319368983796961508401430508727425263958234009143814987377120448198018,28383364861088575047280346694119253809264555286204056129803003647181829510,1022704963484080149677071592506806297858735092116415404825142908789437485159828585617796740508,1022704963484080149677071659919838609205559156810207350426456851683514892058247125244338877903,20743132854898636687398334323005493675451436247322880487254175441154809675660037215121706182762954090284619357618999895635447,546200086858831494712563566213911229281000264760148655062471239416217671341195610027258555631881211198854159522475679244465663]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 25594499529693957816105083684619994059820154206695163878694737499067063854779111826202858243925976509443519153534261670603565525732223758883717244257398613515272920744989803613917617785749735476208054287593231172395750598562596302963295959792059801206325602175736910413996604063592453840918431715046798515649882920505737825960577976797712624077807242634698121928632911985397329318756004547811225394735586095785721499863505031814098416914723111138703667422779307623810940083999147190657049636549083256845448299168330883749626991569355424491319099722966517201193085994319861564023562634314529735781987988809104433338419462219941575755667377648229526656277716704160451673582165003248248144632885572947725615664619580973938600934614557351308589270378099414508924912996956632828727810201114654989874652769940024537861335438233397344448099639048216746081682947988122274616235858884147699642313654437994685131858613301217716175308039879200061964555504128835148078476180330355818920615040089069959342830455907451014335204079477682030172921060964349284288422027900612066100794003813029487974085821668626072741582551388501170706447041594538890828628939418617698832109195716675111989227403185019984771178576548558988476227446633154224575511487719812637849965232341441403673667105662275119490333338355114479797365347743875088528315600426042240809122761404582927955074562653437480066591521674774390543952697684783788625912416423801118831958918540219029937232990207490198107278069346507205787017397812175633232118202845092570240308374337856178339416296052036765316836429791395540948189808732139399007882897795916438794337974272634725853576038604294034082388810525135934568398234277833847636389013563133852617660172121366894618393302083877622124591411298100358227673399090927496048579250558454605014808984280956694608058299588091724828906268776539410477189768000531143142910688655830608716545164753750592268051008828170511240420552759629278796004397412836234779193815901683946081869677885566178803925808730394040310266762435869368699644411999357376706018485871830353404695289170968920773175782341323149213990664454477722139684839650828381007231240283104076809136952213585856077994928396442082820962793820856395629491502798766544688233019964983274232661073390355449666209335198806654135032430932307739665909170559879826339465722990033040800447590931154665535526858733520661325417360689332695396724476887575819884775373145686935524540632504097061571810188735251321661867789518150499895862219455933303946177424700622291316026103340168844298207654564957646989448383160834562324038122122159022246169971093197444471955407191005103658181493684596035485802860353557525990325584966042275250727814839687747815718287069728336334947029145976703995803457269950272931728303342211312955637055612809742968216949818279921337259788552)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [124841914487802752646126903382178503156583873549367099560048164565918336158983554548741665]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 34 s19 13824 (Replay.Compact.unpack 34 13824 708451178371170888812750998303204927738495189668103557882905466744952743289982190772369362561474865385984391090381840762069731172531246164276328259373512999374006775208359381593)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444194788602697779087177436630574694515505030882772622770792 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13857
  rw [show get s20 13857 = 3618503004345704444194788602697779087177436630574694515505030882772622770792 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444194788602697779087177436630574694515505030882772622770792)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b49 : f 49 = true)
    (b50 : f 50 = false)
    (b51 : f 51 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444194788602697779087177436630574694515505030882772622770792 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444194788602697779087177436630574694515505030882772622770792 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=131 ∨ z.val=139 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b49,b50,b51,b60,b61,b65,b69,b77,b78,b86,b90,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have result := Reuse27.last (plus l z d) (Reuse27.link hp orient incl fit)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b69 : plus l z d 69 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b49 b50 b51 b60 b61 b65 b69 b77 b78 b86 b90 b113 b125
