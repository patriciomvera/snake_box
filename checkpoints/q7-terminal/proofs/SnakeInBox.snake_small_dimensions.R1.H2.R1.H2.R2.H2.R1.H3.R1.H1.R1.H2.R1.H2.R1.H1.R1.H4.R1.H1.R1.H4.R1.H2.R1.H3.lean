import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 4243765) (leaf 83022725570691)) (.fork (leaf 747768376060085868192602603558) (leaf 70926889590849))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047))) (.fork (.fork (leaf 4522485) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 53418339) (.fork (leaf 713101823203087120943374598160) (leaf 130306960629837)))))) :=
  ⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)) (.fork (leaf 97318524526761) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587)))) (.fork (.fork (.fork (leaf 462973264647) (leaf 140200551768223)) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 72018749857795)) (.fork (leaf 4391253) (.fork (leaf 130303738617901) (leaf 65426780774423)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 55384659))) (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 434381398715) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 57236277) (leaf 1064700371882249584611865772078)) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 44532435656713) (.fork (leaf 103915996946589) (leaf 689)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 15 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 443912020691)) (.fork (leaf 62127843434513) (leaf 124806583574659))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 4538825) (.fork (leaf 56728311) (leaf 46732801187861)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 8 16 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 4440491)))) (.fork (.fork (.fork (leaf 4407763) (leaf 124807926014083)) (.fork (leaf 85222285795459) (leaf 99516876496949))) (.fork (.fork (leaf 601) (leaf 911196409186092210184163819568)) (.fork (leaf 4489629) (.fork (leaf 467537224469) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 119310502125765)) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 113812943986823))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 56679153)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 132505178579145)) (.fork (leaf 58384681) (.fork (leaf 97318390046765) (leaf 4489723)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 67627952005219) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 62125695672337)) (.fork (leaf 4309357) (leaf 16079800114231795843))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)))) (.fork (.fork (.fork (leaf 476933612333) (leaf 131404458746027)) (.fork (leaf 118211661586583) (leaf 70927023808577))) (.fork (.fork (leaf 15976165094388424707) (leaf 128108608430249)) (.fork (leaf 55941783) (.fork (leaf 61028197326863) (leaf 43756789853)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 65427854778423))) (.fork (.fork (leaf 4571523) (leaf 4440523)) (.fork (leaf 112707257344075) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072)) (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 139105067229307)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 49 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 136905372803241) (.fork (leaf 56122029) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 442301211343))) (.fork (.fork (leaf 4440533) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (.fork (leaf 53565813) (leaf 4227361)) (.fork (leaf 1138976170883397857448144502860) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 7 14 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 7194383321030331514884)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (.fork (leaf 47834058006599) (leaf 4473317)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 53330676293661) (leaf 105014032031895)) (.fork (leaf 1064685864255900868649226977326) (leaf 851768033450251791294590943256)))) (.fork (.fork (.fork (leaf 16516610251866202171) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 131403384971431)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 141304358985951)) (.fork (leaf 132506789404841) (leaf 4473239))) (.fork (.fork (leaf 457201197817) (leaf 668530540958528860065840054278)) (.fork (leaf 647) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 4587981) (leaf 827006209980988204657079271438)) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 54909465))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 4555179)))) (.fork (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 99516339658901) (leaf 55269957)) (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 12 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 14 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 112707257344069) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 85218258542619)) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 55761537))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 4588017) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4374813) (leaf 4456905)) (.fork (leaf 120406926319643) (.fork (leaf 464449839883) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 17 4 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 4358441) (leaf 137997098901619))) (.fork (.fork (leaf 58384693) (leaf 72020360519683)) (.fork (leaf 70927023825015) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 95117218521101)) (.fork (leaf 631) (leaf 110511187435657))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 57416523)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 26 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 76425118900227)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 56482521) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))) (.fork (.fork (leaf 140204578824383) (leaf 70927023611969)) (.fork (leaf 85214097530891) (.fork (leaf 16079734143533146123) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 655)) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 56628540153895)) (.fork (leaf 4211023) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4506001) (leaf 55204413))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 57039645)) (.fork (leaf 4432411) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 70926889525345) (leaf 85214231748619)) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 14 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(monoC true 24 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4391247) (leaf 473846227747)) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 80823433846787) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 80814775779332)) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 4210967) (leaf 55401045))) (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 615) (leaf 139103053652125))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 434515632827) (leaf 114912724033613)) (.fork (leaf 1064700371365736244199323451438) (leaf 35737416605737))) (.fork (.fork (leaf 102814739554331) (leaf 68726792233005)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705)))))) :=
  ⟨⟨⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 569) (leaf 4497955)) (.fork (leaf 4587977) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (.fork (leaf 129208120270947) (leaf 54876693)))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 124808194449539) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 40669405231))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 4522397) (leaf 57088803)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 66526426865737)) (.fork (leaf 70926620958785) (leaf 85216110796811))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 70926621139049) (leaf 53331750412361)) (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 4342049))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 464315605771) (leaf 45631544647683)) (.fork (leaf 4407743) (.fork (leaf 46843117578) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 4407719) (leaf 58384685))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 629)))) (.fork (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 53330676293649))) (.fork (.fork (leaf 130306960629957) (leaf 4456879)) (.fork (leaf 4358529) (.fork (leaf 138004616012003) (leaf 4473241)))))) :=
  ⟨⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406)) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 4210959)) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 67624193450011)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 95111044505643))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 103915996749877) (leaf 599)))) (.fork (.fork (.fork (leaf 4358453) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845))) (.fork (.fork (leaf 467402990357) (leaf 53332287332425)) (.fork (leaf 4210991) (.fork (leaf 70926889394241) (leaf 85218258313243)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 69823350956087) (leaf 54122937)))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 89620063739907))) (.fork (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)) (.fork (leaf 16476099295160590435) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 87421577486363) (leaf 14844816416771)) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 54680061)) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 56630151028807))) (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 35737416605713) (leaf 16512106102483017787)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 5218911)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 141304358985919) (leaf 15976151900248694787)) (.fork (leaf 136904835915977) (leaf 4522391)))) (.fork (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 38655893521) (.fork (leaf 4538755) (leaf 62129856946257)))))) :=
  ⟨⟨⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 56859399)) (.fork (leaf 48185458718) (leaf 54431396159491))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 117110136316053) (.fork (leaf 14844413698051) (leaf 4473223)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53002939) (leaf 121510062301381)) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 26941189365777) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443))) (.fork (.fork (leaf 4342113) (leaf 681)) (.fork (leaf 96217938927759) (.fork (leaf 54172095) (leaf 62128917192783)))))) :=
  ⟨⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 471966950177)) (.fork (leaf 40133315338245) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 18144022454295) (leaf 4473289))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 56711925)) (.fork (leaf 4555199) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 54729219) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 130305886822477)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 470356140827)) (.fork (leaf 80823165411331) (leaf 138004481728683))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 127005875364007) (leaf 478410187567)) (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 140204578693311)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 85216110813211)) (.fork (leaf 4407751) (leaf 16084264681195659291))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 442032743119) (leaf 4440565))) (.fork (.fork (leaf 57826173) (leaf 134702322573365)) (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 70925010083873)))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (.fork (leaf 16512158879041937563) (leaf 4342033)))))) :=
  ⟨⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 734096635537178628)) (.fork (leaf 792339658304644129070137147424) (leaf 54548973))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 4243757)))) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 4555189) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (.fork (leaf 130306960662733) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (.fork (leaf 950815326183454880137596502112) (leaf 901291679798411096616602468428)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (.fork (leaf 96210421866511) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 4538829)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 4407707)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 4407687)) (.fork (leaf 432904823479) (leaf 4538781))))) :=
  ⟨⟨⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 141304358969585)) (.fork (leaf 26941189365801) (leaf 70926084087873))) (.fork (.fork (leaf 119311039013063) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 136905775440055))) (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 4465183) (.fork (leaf 118210990497927) (leaf 66527500738633)))))) :=
  ⟨⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 4489729)))) (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 4309323)) (.fork (leaf 56695539) (leaf 4292929))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 58384687) (.fork (leaf 72019286777859) (leaf 4555259)))))) :=
  ⟨⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (leaf 4391277) (leaf 138004750229731)) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (.fork (leaf 54368727) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 16084238292916330507))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 78624276406403) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 58384753) (leaf 4407723)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 4588003) (.fork (leaf 85222151577731) (leaf 55237185)))))) :=
  ⟨⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 134702859460661) (leaf 53332690001999)) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 52642485) (leaf 130306960629963)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 70926621089889) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 4243741)) (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 87421577420827)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4227369))) (.fork (.fork (leaf 4440571) (leaf 4358445)) (.fork (leaf 4292989) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 53221707))) (.fork (.fork (leaf 130306155323469) (leaf 67627817787491)) (.fork (leaf 62126769446957) (leaf 16084304263614980227))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (.fork (leaf 4522395) (leaf 56875785)))))) :=
  ⟨⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 121510330736797) (.fork (leaf 4505991) (leaf 53025075)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 112707257475149) (leaf 88521357615247)) (.fork (leaf 57219891) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 56302275) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 4555261)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571559) (leaf 58384705)) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 455321920243)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 87421711769627))) (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 140200551833759) (leaf 1105924)))) (.fork (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 4555255) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (.fork (leaf 136904835899561) (leaf 106115288703129)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 4309327) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 55089711) (leaf 95115071037483)) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 4243765) (leaf 83022725570691)) (.fork (leaf 747768376060085868192602603558) (leaf 70926889590849))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047))) (.fork (.fork (leaf 4522485) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 53418339) (.fork (leaf 713101823203087120943374598160) (leaf 130306960629837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)) (.fork (leaf 97318524526761) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 86322065858587)))) (.fork (.fork (.fork (leaf 462973264647) (leaf 140200551768223)) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 72018749857795)) (.fork (leaf 4391253) (.fork (leaf 130303738617901) (leaf 65426780774423)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 55384659))) (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 434381398715) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 57236277) (leaf 1064700371882249584611865772078)) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 44532435656713) (.fork (leaf 103915996946589) (leaf 689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 443912020691)) (.fork (leaf 62127843434513) (leaf 124806583574659))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 4538825) (.fork (leaf 56728311) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 4440491)))) (.fork (.fork (.fork (leaf 4407763) (leaf 124807926014083)) (.fork (leaf 85222285795459) (leaf 99516876496949))) (.fork (.fork (leaf 601) (leaf 911196409186092210184163819568)) (.fork (leaf 4489629) (.fork (leaf 467537224469) (leaf 70926621089857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 119310502125765)) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 113812943986823))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 56679153)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 132505178579145)) (.fork (leaf 58384681) (.fork (leaf 97318390046765) (leaf 4489723))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 67627952005219) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 62125695672337)) (.fork (leaf 4309357) (leaf 16079800114231795843))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)))) (.fork (.fork (.fork (leaf 476933612333) (leaf 131404458746027)) (.fork (leaf 118211661586583) (leaf 70927023808577))) (.fork (.fork (leaf 15976165094388424707) (leaf 128108608430249)) (.fork (leaf 55941783) (.fork (leaf 61028197326863) (leaf 43756789853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 65427854778423))) (.fork (.fork (leaf 4571523) (leaf 4440523)) (.fork (leaf 112707257344075) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 137996964618299) (leaf 1049843277505555235159850156072)) (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 139105067229307)))))) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 136905372803241) (.fork (leaf 56122029) (leaf 18143082831881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 442301211343))) (.fork (.fork (leaf 4440533) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 42682916941)))) (.fork (.fork (.fork (leaf 53565813) (leaf 4227361)) (.fork (leaf 1138976170883397857448144502860) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 7194383321030331514884)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (.fork (leaf 47834058006599) (leaf 4473317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 53330676293661) (leaf 105014032031895)) (.fork (leaf 1064685864255900868649226977326) (leaf 851768033450251791294590943256)))) (.fork (.fork (.fork (leaf 16516610251866202171) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 131403384971431)))))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 141304358985951)) (.fork (leaf 132506789404841) (leaf 4473239))) (.fork (.fork (leaf 457201197817) (leaf 668530540958528860065840054278)) (.fork (leaf 647) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 4587981) (leaf 827006209980988204657079271438)) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 54909465))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 4555179)))) (.fork (.fork (.fork (leaf 4276565) (leaf 140204578660475)) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 99516339658901) (leaf 55269957)) (.fork (leaf 14844279480323) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 112707257344069) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 85218258542619)) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 55761537))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 4588017) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4374813) (leaf 4456905)) (.fork (leaf 120406926319643) (.fork (leaf 464449839883) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 4358441) (leaf 137997098901619))) (.fork (.fork (leaf 58384693) (leaf 72020360519683)) (.fork (leaf 70927023825015) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 95117218521101)) (.fork (leaf 631) (leaf 110511187435657))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4407711) (leaf 57416523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 76425118900227)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 56482521) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))) (.fork (.fork (leaf 140204578824383) (leaf 70927023611969)) (.fork (leaf 85214097530891) (.fork (leaf 16079734143533146123) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 655)) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 56628540153895)) (.fork (leaf 4211023) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4506001) (leaf 55204413))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 57039645)) (.fork (leaf 4432411) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 70926889525345) (leaf 85214231748619)) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 4391247) (leaf 473846227747)) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 80823433846787) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 80814775779332)) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 4210967) (leaf 55401045))) (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 615) (leaf 139103053652125))))) (.fork (.fork (.fork (.fork (leaf 434515632827) (leaf 114912724033613)) (.fork (leaf 1064700371365736244199323451438) (leaf 35737416605737))) (.fork (.fork (leaf 102814739554331) (leaf 68726792233005)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705))))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 29140078370853) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 569) (leaf 4497955)) (.fork (leaf 4587977) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (.fork (leaf 129208120270947) (leaf 54876693)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 124808194449539) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 40669405231))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 4522397) (leaf 57088803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 66526426865737)) (.fork (leaf 70926620958785) (leaf 85216110796811))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 70926621139049) (leaf 53331750412361)) (.fork (leaf 58006419) (.fork (leaf 4555181) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 4342049))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 464315605771) (leaf 45631544647683)) (.fork (leaf 4407743) (.fork (leaf 46843117578) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 4407719) (leaf 58384685))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 629)))) (.fork (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 436126442177) (leaf 53330676293649))) (.fork (.fork (leaf 130306960629957) (leaf 4456879)) (.fork (leaf 4358529) (.fork (leaf 138004616012003) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406)) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 4210959)) (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 67624193450011))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 95111044505643))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 103915996749877) (leaf 599)))) (.fork (.fork (.fork (leaf 4358453) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845))) (.fork (.fork (leaf 467402990357) (leaf 53332287332425)) (.fork (leaf 4210991) (.fork (leaf 70926889394241) (leaf 85218258313243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 69823350956087) (leaf 54122937)))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 89620063739907))) (.fork (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)) (.fork (leaf 16476099295160590435) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 87421577486363) (leaf 14844816416771)) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 54680061)) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 97318390243373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 56630151028807))) (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 35737416605713) (leaf 16512106102483017787)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 5218911)))))) (.fork (.fork (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (.fork (leaf 141304358985919) (leaf 15976151900248694787)) (.fork (leaf 136904835915977) (leaf 4522391)))) (.fork (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 38655893521) (.fork (leaf 4538755) (leaf 62129856946257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 56859399)) (.fork (leaf 48185458718) (leaf 54431396159491))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 117110136316053) (.fork (leaf 14844413698051) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 53002939) (leaf 121510062301381)) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 26941189365777) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443))) (.fork (.fork (leaf 4342113) (leaf 681)) (.fork (leaf 96217938927759) (.fork (leaf 54172095) (leaf 62128917192783))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 471966950177)) (.fork (leaf 40133315338245) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 18144022454295) (leaf 4473289))))) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 56711925)) (.fork (leaf 4555199) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 54729219) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 130305886822477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 470356140827)) (.fork (leaf 80823165411331) (leaf 138004481728683))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 127005875364007) (leaf 478410187567)) (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 85216110813211)) (.fork (leaf 4407751) (leaf 16084264681195659291))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 442032743119) (leaf 4440565))) (.fork (.fork (leaf 57826173) (leaf 134702322573365)) (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 70925010083873)))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (.fork (leaf 16512158879041937563) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 734096635537178628)) (.fork (leaf 792339658304644129070137147424) (leaf 54548973))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 4243757)))) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 4555189) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (.fork (leaf 130306960662733) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (.fork (leaf 950815326183454880137596502112) (leaf 901291679798411096616602468428)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (.fork (leaf 96210421866511) (leaf 1124119076801887445271303995462)))))) (.fork (.fork (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 4538829)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 4407707)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 58384719))) (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 4407687)) (.fork (leaf 432904823479) (leaf 4538781))))) (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 141304358969585)) (.fork (leaf 26941189365801) (leaf 70926084087873))) (.fork (.fork (leaf 119311039013063) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 136905775440055))) (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 4465183) (.fork (leaf 118210990497927) (leaf 66527500738633))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 4489729)))) (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 4309323)) (.fork (leaf 56695539) (leaf 4292929))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 58384687) (.fork (leaf 72019286777859) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (leaf 4391277) (leaf 138004750229731)) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (.fork (leaf 54368727) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 16084238292916330507))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 78624276406403) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 58384753) (leaf 4407723)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 4588003) (.fork (leaf 85222151577731) (leaf 55237185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460661) (leaf 53332690001999)) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 52642485) (leaf 130306960629963)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 70926621089889) (leaf 85216110796819))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 4243741)) (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 87421577420827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4227369))) (.fork (.fork (leaf 4440571) (leaf 4358445)) (.fork (leaf 4292989) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 53221707))) (.fork (.fork (leaf 130306155323469) (leaf 67627817787491)) (.fork (leaf 62126769446957) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4407755) (.fork (leaf 4522395) (leaf 56875785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 121510330736797) (.fork (leaf 4505991) (leaf 53025075)))))) (.fork (.fork (.fork (.fork (leaf 112707257475149) (leaf 88521357615247)) (.fork (leaf 57219891) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 56302275) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 53331750412305) (leaf 124806046703747)) (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 4555261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441272983) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 4571559) (leaf 58384705)) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 455321920243)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 87421711769627))) (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 140200551833759) (leaf 1105924)))) (.fork (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 4555255) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (.fork (leaf 136904835899561) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 4309327) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 55089711) (leaf 95115071037483)) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,212692057483930019773614647058216423461,116639401886452355116,7826605089579885216636440627,868114404279976009485094965,7150500046082505088912561639482,15575365796859964,14183886583664701,116193165056885788735,951854354131400658096193,868114404225655702935146588,65212574134726567180014176014457,127596536662731886718,7824188272165554867971133575,3961659608259595000986059673737,7850784640197076709814669450,35858071282257489985048029034665706648604819,534547092327375986401070398986621077,14383355602768022,534326920084436497243025283431370906,534321333806263713175526459415040172,24056914305658166284470,116292382422731106390199,8451416384296620163979120826,2520761214370643857659362973193361171407852240965842,8451416384296690532723298516,559878120757257931113495510918467828,212692057335377215059296949878408515839,126803903128046244105,147384471818,109803245835,78929162243978103665840319288393709218534827495695,8212023098997335974059544856,8313575523995877288760840482,3822993396831870252159535780131,36775956772,38386766117,38923702566,40534511911,43219194152,44830003497,45366939946,49125495083,51273240876,51810177325,52884050222,53420986671,53957923120,54494859569,55568732466,56105668915,56642605364,57179541813,57716478262,58253414711,59327287608,59864224057,62548906298,64159715643,64696652092,66307461437,66844397886,68992143679,170744811840,968393193505261577408833,971639856491031477457218,1901354979651,1907260625220,8451390126077147916300030296,127989809984170758490,70363060031578063471875343061348,15624128417436020,1038482444534174224814456,8507328170868614942659023251,8451416384314775299976958366,567325449876820817689173205617578432,303476245283290184458277317,955101557795416447226311,65422842598988617373563167543758,14334971185566159,294730552368115620651632339501112126046361194973,1761687081438,65232436786385990002377797505507,146847338980,122688147941,170726461926,305741993610885359085577106872766697959,150605435368,123761889770,145238757867,146312434156,86238722273439383881367815941645631050595296612853,147384996342,149531693559,955102134256168750649849,265865153430275551564107400766810493434,281811264703101614960239757234191733243,7962954240844162815929192959]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 31162540379092970382309945814969257078506805571483566583465492854231617682130192014641789949342448488083506268082775422160015613227099877193145119906327602583654826026146426278870777942987225330442607153951182419694160026487841402472719803416982568326000130388678603202408909576493870188620556037586548197831523469453434551607897583579405749573359698941918002952900542108898396848719741501915271063748010019829561097879618039773123729140323018542271539860562064566976381223540925412416524309121413931080940245933416526398660434384105341301653838378159810955298721668343073639008197289184620042664839139612138462454229419435357947321357075032875680145522645899473871468788868526262135052341351666429990856633237521858105142728133850453442463772887521050729834229235355213653009175005786257713936461423384580497605331524155532834456475281507315629747764998802377577038995470885170244516865581589007799391399156288344439057642152307934936057928088641284628045534514680995902638817065148654962993840871867440252411157708770912136496901592203758849795829421392364373221056605883732708492318415595003549988715484692406382034155997753784169509455328206072826103109167006679299991582981111003447690906498006176094389817881916069458019625101330248646631294270038228201955073497188404288623620183733932886345838179359053109466668380297830469341582163940167700529410649010071586337593480591435415236192531275071492370849894475813098347927504669644405598476843002445276256292975083839279477807875118290538678352428440873504521258969358874936913713327536975141687427321657725175685914507733345586187356400547305698939783681381458319411691446018900354876630649880811328488650820339936748702728360162538653065866770108355088393607909216709927534738727534522070146336284555092718850945302823207029243718557733218165330169952327084978967777781304643375631707546518634667027491876854908851670875743138170418993179101361221356377926204331696042791628903744528267828635661707995667085694226473464269302888397346033511927043588482945967110576297322128039529059071070125100275447641419035423644713618806625650063145338002255098278738940498879796385246623990602334813328582871683587895408737115287352597398726621447754044152636453779306393665708242967676460649237745977443626047349800802282651548871598748516375913045388035392495542502098325033172136080427490585035637583112618451183135554382117523737371612830598154415682539589698448964483357210594100151987764962031392914465192674169538622335569308480045395358855782062981088705758194211168243443667133939822077471279292060428839657473121514173418298012012741237946425414401814606171446266118628694857553922535409202649283726089358097227693904171375848327653574706093262235405063607425628235289864082425229018521905988150847157318790242423547804982094618565216628733241781526990638101320476779714554360050753821499349709755420177887434313407281180570036752637977176459434266519423438377484727856202377999220978563095487528558755710262326156710612029381089489987544490284056318628697451990926642794928466177377665376693036793307074589469652268445310431306123583576537162632250372284891878446944007073333035322243396153250176777719238)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [972039519920986377785858,7826606123750494640187478532,281811021314179117142555161706762605061,2275064072654846713770461000619386356819918759701680659,133426352660,34482156471225555627140485267067414,37971087502987729356439623719227930,114098213403,2308627788483371690791213807135527722553885,88065688506734300762017215771376346345883749061157,118260847290719539751,103009051139467647226408,117432083801528930857,281815159004974887521045105129060307499,121503834853592470073,244597424051107799771622916636940866234,4586566354429101257452281882572462297805,252573684006177816238196290913606439630,534321333806263712599065707111617233,4480886232054732832296550254974993535704,972335068211100192183007,567244319581955947308330195986780918,20257081341601603432632978507029706153822295395328430910,63878578895476778484060454490944,162145490456992729774618452445018295363841306784265581466451,281815158975264327168581929053797487445,265865153430275555696232120871325012825,148461097818,146850485083,116292382422731106390876,292333068924208943325833891236794627295491925644133,212692057483961451844906595421768225646,401347297919112638133136352244365810817384197624382134926310442385695718046213347578739,145775432564,150606222197,125777179953181348816741567992984327674246416279098387961576849732006975373376801335433025345949251812586722292,3096656754044462394373934115392699213767434891044325306234617690367494362999352597064670352383]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 28149178996366232993257442991930197117166841850778797516702559847165985648388689550257831655872163473472952247560755987687396901246034398848012940980108664730013549684408877145856645470708117372137422195556172759160649220236205573215862415272224572126954231118338450804443705536935826179340538916050087630200218116345968794088715167314198493032196308504491587639140967391677691467451164159834297072900405514167210686905189549539156916010921075711026839499178824099058737195137075195040988659254494351382742667805671481571346424484827035907602690872744396131317811257498000502248015392045846207389006141613254806305752168818399387632318172499129085988840796779025651010560831720588499387044699264601379265082280192393017108129163828491668905744241879513841220524374386342690037472586461589640049774919327705942438911833680987571549503089970253001439202973844999279637777083367699953969832258495859889261290686793197898109001569697150253971938415027788301587222995203148587803820452486594065828940236525429853621564430099276033391448893220123839385931451687853892290473908424598722533502700241535941776148401040306538249720797186594414934790040307035787580149369791498473073605609402496935464516661143883096118243162242949954001441126233552172528082717940708055657804468856529120031510959153478646634759329898890082162417097434782555133133673632992645824301829355886980847442154087896516777577769870218067026365206729869523877901533389549345859559627901223561658852126347747811430743518141143543603188414991448239108131199457538698796206159731811266757479452451280582910886627055640981071540103576859047989400697757707650038050017021870654597496043272423184977709674346946408605547710030416801746541906504193150176328582938687137175146892124125536344873075776747242694109641684395055846800667783995523659928409344671332318509181777858330845623585822811970997096710225529914267132367717790508099049426974983923088143414549497932879262018022414897918019602953283740939112214124532890921186160711292228365205741724457394863225703296626302541958860884888391505277947696858267003700904894871049222518035748361085746415143555404232697577334052548887423163507739530630676609203496245760966835489993319036395769520724133969092478294499949968655240265398787774442365225173329274527254328498178881246153840633701283415866988207339116665805972017876964019432762604775253505682122541116105566331807805900393420904192807970932463369941701984760414517724281647870039057239611833109280401473749737168895369618216274664796434809119768672098135923341907584213712342782385713090109833789415081830295539871363687742197320662981373530042939615594214841015423182518538729847522036744904198990927170458934199808204955189093536397382119118242972983507294769840567392579720735498192702281087773120901981864935448900338754647304060106516191059296244891689127692494136060543464)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1795209629370149441827180070257838513822689368581136843809372004708132575681084258062138992046874137799,1840079803592,1526123750102219,8172361416917490200838509783,3644632100508856551023087981784,15324652449207519,1797660382434,15320253865825507,145237710062,1798198039792,1798735697137,148997969140,567164715057864448183450861143332087,133427401976,1846523041017,15223485031093508,3070233959825051595825392325893,14634074856264966,1786386158856,1792291738889,281811021314183953288591506789509633290,337644682622688423273093138116352283915,15421421283808525,148459787539,123125328636371277076,119089606531404502295,126764729727234610456,38682501290526603175637321275183071092643102,4721985020816235739213540194724495856930,70581075010332554258768285504807,1051739546661867618932011,15619345725429038,147386045751,3693336544184603961,148995609914,122688935227,15025548778313022,148458739012,114098476357,14928779943712070,122296565148254541127,127161046494980150611,1051739115552189626389844,8398524109233535368553403733,126372767029025150295,305740289611161949215212099532488086873,1051738754028333201692009,8451413137669663191098037610,45110495644783211040979675639321964,1041729071504341245629809,126764681347112179058,123918058929422538100,8451413137669733559842215285,127161042247548441974,3367337155829698736964179203447,68800059097207241285037682955641,90989004122520579011160741663113041916900956968314,303082807363423605350829432214898611580,285804384960600707011213509683399038335,20402607488,1870148244865,15122317612914050,69907439983678096490954147075460,3268289863133308068728265840005,70581075010332608579074835453321,225985960004830868458990729612585735562,15623750214063501,271179793743935201531046476141237638549,145237972375,35536663516926800410117125085894040,120674974606304744858,69235813991036703948119510979999,303082726124846467286565897874597746080,140939793826,4692738435204877347167925724912848836003,303082563865569638664074849975632401829,46935259005056291691348917409258768979621345560441043971487004086464419256,65443336313468968690506539308474,14730843690866107,86176732605,69235818830280045900932190639554,549169008486529847832570688017601997,147387618766,14590089022248399,43893531317140859200334999466350033,281815078043705989663732045959830705621,15623756119840214,4736713942984869075854294350433337349591,4179563652427549416711757436376,82949852973047826185738552011429001487106198214106,76006292801014731719675900597689718104484476098013,244597423456874819511909412645270722014,9278111914186368618124499584624895065051239905,334986226591506927531424716490396046819,212686296972554766001920575841609094631,46710265320,281811021314183953288591506791925552617,32534807464790994680689261532157418,285804708894783799800961611401312802284,1619379994803405900124469809627750985970999431715198456,148457952761,19715319770482300795895552547924671014078792059257460223]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5923048855149625979741592364076076701390164462685191104141699639574442253831479058044663531665354669222397674205389309343742764512423076324794456174619715585843136019339266299836831491817419181565115309112673107790563075604094240651795470320752420918261379592029499565123783510961117127394143021416320367247111522751374441083370190236144804851238858231397017077613601952814892867064509221870034009346544529462432006942583606838170441559192423270160502098961836546071244899403290495305718197835218367708324673760129074286114280810725545690106247067842497496774770331798005250109616522492854100446149092960447160096088503948525163958554077485578776994353447499184423964461476431090015820423387262550627381559377017770637485698521971299514063473112274168698729265741135461413766101078695325611100040102396323298047237423568563643375827550775909554622292507298462562756177216847852067447610439347573021594713247593797013887939053337813298907575869136840138399168137914069387454412761652437991720523561162474187355671591246447570814627549386382848599733528803072813901905230711217321518401385692008430132197182297118971633256511567393775862320279548029764819804624592578215348213672736290141294715351071637408009844897068171854302928930151461571441770568727912939712434864727206597235390078311041170658901799915989191251597498987477629555064666874756401944920787528185272671074720989912248212466794403998369981328072169863103345161598585876238792146340512402232323162264383800195813073640012318136903043526124440445939529654693388080143529368474897098272330686019985741774957314263219684535585383277733249911710253116321594726086225458626107419503475704955256141994408092573804365386861204146917992601609895609900062684917809908744537233707847283536698294633608805708465710178606555978905292484975144633451497743590220497401100968122542265209466993780045560448777989085614799734164165890002655317027856279970019880973763507869055694021928249373135155036024150982124809532571228956872383763371613972510944429093825765574527558696208915818182905149526902724221584477043214416127145401828221864839133634033189264112601920474451643497934864578408527543811251477904436803028672546039326294886323998697685848085826552185840564619041461222844692055391172977188369189497230264370383515186631314578833596637712435194198858496928565744800235806046751307582996844367537988177282436948605462671840435295750135290214353700449592503155811221317844804559678447569465605951167514975497957159651104866284163564121493320738867845150771355698054215414796871936825157145803009124971790216451708419232498867081517040814711345534730169865952367051643273782046899197068135239434418543311624645930317884914846558176528240050154390774010432950024759615205489932497543514388842719648026661816098982826852392985678883824882007180993613391995343026848081845765713164988401107907696222266861553059990035315777239705421775479966414443376580592378518942230013762127377730045056628190566554947001719416892366295505503456289035295727189932079822809471468767629712539349250895616735895137905958778072252961059531243973663737390833137135836594948836442321592798860653937097840627932967493468253529121173926963844719341235597610075280)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [196735561082546016637584678490133960230,8615840331279570308735833648,36997412994932236559293698757727811,1798197319236,1785849222725,142011307591,4646336825053666954309271387596708222556,1845984663157,1614323379843377491646106244726,196739374185455023465907422772568725111,1845986104952,212692057483961451844906613018249238138,42269611266746657269405941041075846,117432079554097223303,2852329912262680086762054227593,271180036934751020713509114522490377867,244597423456874819511891398246761240204,188762951406608727174109169737261258381,133425567374,1393956765705762571727413052665206011336340,118729327205619275435,65442727014413161053036388390592,30506011840789485154589468643825347,212692057483966287548131021742082004678,7932994252207748412946355911,3803107770711970567280909096648,3070233959825051595828614076105,1486435134994985301290420992038096234256079,8451637450077511537241462483,90882677954498416578978137637264352760433819955266139040275811398686422,8207659807779973084289296443001086775107262170,8207659807780135383183833690955486638293358305,2504638410930206115896554092240310257161955,51026462678608655095074229082868519519081174370840294304356089,961890536075293865645825,7824188272111236793998874381,64551332811331583524060245628691,962184530918231123269399,14183886561089309,961889382942683026265891,962184530847862379091754,550709520772058891399688232024250162,128386078372599273270,550709520781730297956605265421899588,67205476255560015329380643477401,67641231149388469186145135204251,67859108596302696114527381067676,68076986043216923042909626931101,68294863490131149971291872794526,4380491225896689824209673775114451261354,38155332118064901059132019610108108170434485,124841914806504200420610404838027666073983796649781896038141935128147649151882864426588086,3432042893955491144312756086796025732744467161436501861536447310207074255904838345625278398,3365401580276579734263934865544351740171006037229657267399425137303390883305158873303848896,14735224557115331,116553446430005630921,283144549279841255679351079270186555338,4575714142308998702820921645003,9833197860365142662722582444608522269206364668666198792148,147385456597,305741993333568655955527711118776997846,281811264752620426343080500554430126041,4338039321449963725856814864346,3961699507091521129016755230685,4337971620718603565688125331422,536268841294414286493359823623657444,35988392738108058998714386275204366786992109,274454940333379726998607860,123918058931033348086,4912455596463784758257938601975,303472702211391326654404604,1535223380142029082566175332349,150883199098559647361244460374883932158,4199311454362698736779508881407]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 526640299545479433386117066659501378797391716756585125082906457785130509540676362870637485849765989657914762378272021148274390595214897271447816267704351302025901729241182635494069238813248489356465904017383381677879019891607286911074266362196526458649601446263885122688448842082710905418598059943162710417157691157015361977772227903975564067281602854029995189133720165585311873936848146932839338684298414168808323950774086360584628630991920335328339549515072961147454944385701300848743904408097774434549329258140186712930312022375890999909983230261595410340413706357432080940129987025063306044695242192908307567801003747457709256252534578715416818778963797097879907706150543469949645431683625600150116510430492419992986416591388632764045705821956946675474748043087210623749292980224164179996516160951781390789623005390268748102455201845068252995895093960481402064168242643808486557394739985689099586873688447375432167435499453275882862088387390662227226394881159834436051342550476573229286316320987205824772674399567131001297461973278329832711483650806981315637180076428698271930272389968155095264885317593435267542985276212397533880478271687287072825102159184030392935710303979388684579650287322859838935936079829642747734901333708442346410455655005712968224713074588509763791137306972059140084926485570602841177667284866049603922280185347793138640628910115438252035287241197260759753904911301909704802642040939170776694992684545544919938970754373630271513154761076067293550828891341561404055925622143765452944026427348987881905753269534399210659350701305315060454712878406575323054653437799900965000228476451164901261261115306928239992484723889067735885128755138970692115019294030614032127313739264189825732497030488021027547898311870663616107176775492470463644575780372289835867262331569995635708311493908431183673980233904735576480850484472920383558757460547231642098366213879876228270229428594317380143678173225512287219060623841489750571454185751648920290691189527863113425713669606238103909553131445361911551876869410180515069305264260749685338339847816841731661292344226517256823905232255618654303153845575984326500547036367665405287839042575568715433744193933673960112224029271478813441907442630910203792591046300885830881766730709995659905286081222880987922730381349921823627460387040536742896514619285498697243345649996357569024748024842554497632544493922361518331234388700874604585533029769377831712611219123457645454658646516966190676707346186250181737605034945522035991370730298586864544694097304351353399755996946459287909899574489373637138398202735909763455244619058234561017173932967219887843310458717994375273439646159665240273081684094201590923160916978874863194001572169060604702975192160876293553965357290824654044013784149524044649185083419949907288424476658824556229104137325590672143342194995503880281620370963777288279638767758396364201684691157470536909206758749443508389255154654390718061150149778129438929512240053039268859324858563460651475466585122011223020337451488249813878169579438239794715185713602506655599034151953438273931564034489991264469825110386520636431857516467500975768720629473124284156304942347014272453955185963864361383411783673753377568629558403418120)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24015571421209230546577961925253121,29857420400348812579478538015905794,27585869709377320450984302746441733,40891873363221060489675868710017032,25962603507745049944881226211825673,34400759437766595860423767918647306,36997413008230420575052420924676107,24015403004543931401038843736168460,25962752096817538778953089885313038,3961659608259324778411347679247,4912437462133768681051288770576,4516285764802221305012859181073,3307908778618033211142551574548,3307908780684086572792722692117,2693854246634682870958395889686,3248480404358026903089244674072,3644650234838872628229737814041,3644650234838908665822849800218,4991683760158784831759117457436,4991683760158820886948710455325,3070166259093691435659924543518,4516285765982939033117443495968,4516266421989107470946063882273,4516285765982939033116906625058,3723878398533872701730916669476,4338039321449963725853593114661,3406956073380423191234962266151,4833217762395335503453114079272,3961620920271913868842934474793,3961659608259595000986596546602,3961659608259595000986596677675,3961659605898141536976525072428,4575714142308998702819847903277,4575714140242945341170752362542,4912455596463820795857493039151,4912455596463820795857494087728,4912455596463820795851050588209,3367337155829644687171580991538,3387146613719590219267166640179,27585315112239720600590357585598516,11107018054345552226680508951688139331301644343,10527187777519456040206032219439163946605877304,36997383284371293782235699459921977,10125714474249002219938788087332641783094024250,8451637450077511537240414270,1762224019523,1774036621380,1810011363397,1810548299846,1834173503559,1869611309128,1881960847433,1894310385738,5486784809631421341623958739019,44785719597174923942692205560666188,44947978874004137306083783570954317,44461379309302662587322272380753998,44785977091124784314196519618746447,45434994447018386152554990564087888,44786076203709068153779755927017553,44461557650050641426996599906441298,38803181887362579871762539768573828396357715,2809474243933392960460627292871114061387860,2853030386899273083783939242622380392454229,578212002633638396551788109022763094,578212081861802091551879200240179287,2853094192764450890442919110687055995639896,146312370265,146312960090,5397653126802873961831221794908,44217812128272677170821682524657758,44217990394058842542234905365321824,44218069622222537542325996582738018,44218049870799285927118155486926948,44218168734806821381909232891009126,7883151592712914041070688364,139866052717,2836696833287068037537697261465655518304367,42269690494910352269497032258492529,138791065714,138791327859,138792245364,138790017141,138790279286,138791983223,138792114296,145236924537,145238235259,145238497404,145238628477,43893095480028267547037878207060095,43893293574614250444038526504081537,359574185521410097615783656898723420291,43893650181148394655126076870432901,150606157958,5556109451831402637018309695624,45515886342906384077954306606962826,45516064608692549449367529447626892,142548965517,142549751950,142551849103,43080907650892724086363831092517009,43080986879056419086454922309933203,144160364692,2923809119218828284184321160968188180437142,147384408215,147387095192,44542132587345121000604190248212634,44542588175880964269109152603314332,148459919517,5476881289317138299424765745311,44866651141003547727387346268788897,44867027501375695995801217406474403,44867086978116139380684467528079525,148996069542,148996331687,148998166696,45029286778204909359192795416762538,45029366006368604359283886634178731,45029465118952888198867122942449837,42594209048568778996280188279068847,142013208752,142013339825,42918648374063510722972253082228915,125503519517135870133,125539552712201345207,126296249811261003961,126332283006326479034,69235813992955435547764557420733,4540659061064159571798372628359486216383,127989809983096887488,8615846824533484254498003137,8589250456465924819005479108,292899354162366956131766726384468797649504540869,118693294010553800902,119053577582696929480,4569902563749258209527790273957743139018,4569903050527088698053324164229832480972,124710789224084609231,308732703575593738945191283640811517761583945939,125503519518209743060,125539552713275218133,4601143073207005451210001295472451393752,8424816474508384708024342747,127125013299914676445,127989761602974456030,173013341012891099568166306057290103739394949629742824921314,8533633080181671171888519396,118296880485785016550,121467801658526996712,119053577583770802410,119089610778836277484,120710959421247789293,536106255205041478798066194101410030,7991968198422224904444123376,120711007801370220787,120674974607915555061,120711007802981030135,8100778310805555430850566394,3049092192575986951805936803254530428999932,2967424424514961720574726897470906058250495,2918376566996897089710571316442212756527361,2880264941901751981802673360409854716844292,14232080120682759,27422946905149826026989548906584334,304413576891686011279253352534727825681,3961699507091521096030601091347,34401264526975211570229864595396885,34401264526975211570229864594413847,281815159004980933183323050757121480985,34401264526975211516177872167639323,34401264523347696187571036261456156,34400789154372610601545474997754142,36186334530543126292360011998664992,36186334530543126292342419812620578,34238985495089327422093531833014563,25962128096456232452716146101066021,25962752021863695240988312292727079,25962752021863695186934120842271017,25962752021862809743218582783793451,25962752021863695240988311486994733,22554891218279445370613413905013039,38620203875945421084130078857468209,26773998937976215624573411356121394,21905774882800077508576728058009908,36835133924361464179372770690439478,40729594281769365617581106337093944,34401254644007079032566122948041021,20203310429922295510724108389652807,271180036934749811787599425701745006922,3005520094411442905564027346306787143686476,2983742022928502843902371371431153978153294,3016409130152912936394855333744603726453072,2983762629694529639861422054052716298443090,3005541367739193020033206469144709516925268,3005544026357473576047363135114132470995286,3049100169323353699370675084865398802061656,38803229741518084215638617454737763683703130,2967408469316297797656129390274429104003421,2967429076082324593615180072895991424293216,362234994638955640049776236956856424803,2967429742644047912125308513112351477242214,2967432401262328468139465179081774431312233,2945651004599384531953524098020358258760044,3054520755248058044302753289776961766136175,2989207814126987973786964487987984642775410,3010985219048204716938492022647257755359605,3021877579969678622293605116270857345145208,4516284557057119418480484129146,29856826167367814509814035403676028,212681753306747125441132805437084670335,64571126554218657544724111563142,64571128972070332802779479939467,1312281020086024712950247761180644427929997,1132582020774673485057561870645615002917263,78929162227644550053635273042151728061809953347984,699389860109333570172621569175403847986777805692569076581723281810,32453905642403498421548423659657620,249905248999732955276525489797707045273,269850890078505622205132797574035642778,199138920914074981077034114235669564068797784889756,613662988083073577086339528817298108046152863773989282,8207632574555659469516999989277182159923976614,9833179898875216803956658095132899612981051190829436901804,659893331653958006471979160826178525357322985371863069931754396078,64551319513147405644547854801332,4393631044447306821267556670860109388213,69909253375505328485190044752313,576495772311708179106422151288789434,69691375927705657841269740214715,4660958333155991651464060905344822942140,290715481831140327959910203487317319443428776382,271180036964486970131713954655714941375,29856826158901496777631729706244544,69451851455214804730135746550211,2899401805367812419418118308357232214305085895,373567703802673619964751454085687644477380599733140204196129249740,4269898485917489613,10005346179083137239206825704513470441249777844325100296657,1200322533848503397653905543565075848527577961305217493,568949567110239497726448377653205462,8478009210553279853588748761,565379863012743101186143503030163930,567164715056655078543100153860987356,64551342486281788835875235404256,8151546701669182551951776229,8337787474496935696628675268062575897940900974667487091176,4601143073207005451210001302069521160681,8615847119681389467405228522,291121621600943313329662244648699140589,529029348137634969220248439609629166,28192702754384093925488298799192599172762630785447128963347684398073194405558103459468538911215,7879797824778237771868379633,7965365632212632336587397621,34401432883192891425335827228760567,281816538684202956582497904731472632312,281816538684202956434923952141796219385,7965365337064727123680172538,1051739150345100408494588,4736713131391332170481079675160967387645,4393631288291783999693943044231145822719]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1838989797885156607226087606591383896037807636298726536570066721259105824422923704907964676444882363894914808713419228058871613109286405049194902902482908717114991757553874324810823993264079658342508156698771912727939336024729812066221831069587660136022924753606130240138507394476819618645191475897184600626772544496814829992016830174880892439873907201310224377691450437204203673773150605052378032363112475321712324131145751637104220940498902104808779733855021662156158642436001190662671585474283657421268399325801380433347051541178351442914276794439643027538179055301048041229560505946373469556633450072968301713324146178419006540713791495878123248136913083694917145214495946413678453678114279084153971830674817092800197239934327083432844119588711527020266531271488417240030309052667736659708649084470285734235954448166037872765504577909849439219315799651683813991558301519440385184278727861187643186934215826300304278162136596846892015111160834831789863032214881740624289774013858199173717588795730891148058241553547848522526874011374848640754811933774261351010006647264901746137013916482731724326040282891910647517742909555725037777788331253980832855154262246560698993904619296972589817443492372970482990591715571573683165074167970573572742372951824510808946631029780219088348602006337681247050442099404171205627888066057240563634380438942723339845338943136131736787301736404062617367323897280838823144812541905136766020896046230310044491108732625430019496818577637579402331341752547205039298425482319673422396255759638552267059113867287661072926905438978104364762382695018239071435001146877640050008171690780349133762444658643923160807100664421851094142734430009844275487641157599136123500055022411685594628692964419023602049144044662398464037531095182425270012123966104018552101164252802754370064861914368109072624013006535179379077410460193843296585345086001927476719957613324742627202062137544995551907398089731357824183652305150465313984802674251714422045572538178855302665270071156443360545886546918600394663184616042772414366351330442827661054213767485102862170822278576282381515614556292543732376279606767316260327066691794620087569061551755959425268502176619115821193923816058957598237017074885175126272314667287291209299858194609343607154749769158641741304527327940095037640936925631417506488391417540614919869153231151311641392114935367932342351954218666049996666454676523959102846976483932682064129021215346157458351139172289173328916770271359871175430740074057872539601910201533856963917473906517742516139190524223669640526992074194922889612504526433875411697584736806652847546115005399132244072448746619940124980010569045964477320981845336306564577964851042693560698507176239009329117381800283174121022530902909017252150003512386272030866790581137337669800010569835054448101744459436527622428667750901006692133313745573286704634973281902889812152609401837928757224044302166042391587839049176007242977329963318988284691745039536948066331880923776335540678493835814659966077847449334401646284714115188102126355180181043946329595538605031218740302868521394292376065979630697434503397005758990838494341878306683728644535874271789393569517691343248619276027568856987757151708066252978753482147188798398624817371742048464572937883978315250025960385192489332350402001211491636403558026166787201806268843451779366144453484434976727960996933197851935227373317277450923890897582378040524655212940819337186229296572110257721257099213071652907548630427198678698304349455435424324231776822317080634354237574517410483467226139474965231349622080186302207911233603517989634330433344663699287515755116888571059057140100633723331209000397485754880272166541190441400471710578760448565317141581375498940815768863171300353101512944607691823118222622817191543541169949129932784588392111250153960613886696559813106802728193871779376393529817368438816967876729086335958841190938010867866)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [536331471165347983835383557955623426,300738741176666288055925650976474120316059228682,237856277165989143844010588827378648319358671487061660170109525212964443103721533119815957969213971,2967408471263488363485682428203099401067028,1017796322570415821774348220733730021187127873902844441,23059814517302937199839743968974830045937900065,306680931532275529182439285133680273381558164004,8533626586927744031986620965,572681986059797748611834502734256681,572681550304903623136531133438466606,1948301961160666671242950952481438813581509232675704907590353596492442718738700435090516461784429337145,72352404875991699720210804913829025882222205540922,985574056089770304439594369315493324266054,5358034213089756912205003692615,68470278517258025593050375636765995351294805344469178795381491945426724816009074114600331897272410461955645401206949518117,8163058316718297840106513367656345928785992492,306681029533598662746215479060755425707943893805,536169201976532284805793742913116980,35988370805846138451123387977271426102172469,68297809619693227407303596332217601510976638589758493641775934,1892527067617583315990054313682664736802700519522407332700837972566385862292368271509156477101775362881,40242836246231324307301269732039490,40242687687381390667784776989449028,32535322462355480378041288624577349,359576782283967649014792691971842218823,212686864563100137711684613937781185352,3644632099475280368362979760969,44866611522087620568610942036581195,32453598597003619623325372789300044,34401432944848993723449451262188365,44217574414771062262949809348254543,281815159004983351772886099363722730320,8424816769656296485252340561,8478009210553350222332926804,658560318515705160008296009703722559315198462221196118,1038482426519775445097305,112692685562221422453917425194896618833640752834509375247129438,3441492035447277090513708349510815328706375828301651468167816125768044286348076479760407391,29031961576633902193032444521868350214312535484060368980438515075893786478211727364648899550052,233290856784452992840232364397535226712117543575414655551783636127019873380330888025655711709109095,37687097604280335809252821072743749520563049,4333808419854371565697646094834919906156,64571188210913269085731515636591,3354460469075564428136516456085121681688796001912115617615734929811741374370883139042122608,3332578246673533815881679637166661564724375931277032318048354514828442356502331670518668145,4333295112513194254597335537711774374771,2504638410930206119524807686988434405170038,1041729107541934894619511,8533844848983537246489582457,2415424210763712664900197061250953437433021432175483,1742330799206524492700282533497735188683644,65252272841234244872074148289406,29856826167367962137818616701557631,1051739150345126180395905,29856974723800044138110248872811394,69909253375505382526183864834949,7965365632176601314775374728,10125600088190162515357003677597290469053799305,124710595710038121355,26844184938050664136380133852516678069343258429263153447255300233287180962265903742207930768270,567245862637950685594807562069449616,1508699382626204477849620033423120786559797512203148178,6155208559730273670599878962157263625114503860514682444696,84777220636105822507281525392658216848435351493530,217638076786845073642681345957011477622294599497519809471846687802777477984240500769986332300778404,27585225986601521151303505958017963,37687097603793557978764295538853477431221174,8377999082248426709708200586990131470556569255294061341709077103174148293279420641110795753724866,231021370558787025885107393802889979425228179544170541829027218833188533911802373554573023757048771,8507037007261781616232537028,68633002366377448647476553932046531694521120428466688588184218146771130993276280131590084810493762501,10750195229504924530900638385899874640948468683,10125714474249002219938788087476767967359900620,4050791291088142380778796620749,10397712945570617615947055018332961264727055850198551075790,4736716538915394298952778425544968346575,32535500803103459217715616150264784,22068054025910384210657657361931217,2553625111140436626084665867637398958873554,2967432401262328474184832146917868686908372,88065599303766800461005053414013131335645433797589,11419293821338537216039977538843305991567023069,364890610667323539171432352405479234526,15543211447205755603395118174860850608946863575248550164079872997600613723815691787244,8315993670584956700441746414,561662972802375882612812632251276271,69691375925493291543716280769520,570911751599765191739505286534175731,69691375925493291543716280769524,231021370558787025877692176963215910254235903262012613854984754348587126136251812903877824605166581,68632568481779111605929579208181445240607430727514340796209754015548159088781093148297425076717984760,5909982332235790445805199377605017818730014376343385250810,11026208481235042878117121981945544362574401182468801619914463910911]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3869223969470576879735899658677800697143068042923917047205799059113977147278542413669593955465916004939216132119008906831932991579577739845489502748347712780135367655338102330281679357287959640540133761227220532995379063553108476999271457638752888201504744434345871324714284474632119191234828476934764715848619190933222694017710004995681216148393419840437857853853945665631266433146604467470808516681525558929569405765380931931437004960381938158657403001645886158784007441723210727670691795571755557475148073733813195189370626550885584654944469683359612286015045533549469780190410470781214479028613000728810606041824025079635412710312868821243348503440098904298291066663631083626700053074036677138960012900911852577464440840654757857901638300828700239888215230867963620828339202058200053202638210908683941283632749062224346238559231708231827525369143788881066558692258370054603964241704862827366207646955416092447733625345462364772170552131050657610860819866604462876807467434997968447298747707201607464762229799898107018718421894921076596724377325782504309555105856775024084230891592066893679229533345087691523595431239733933048251945066229238132701490271235816995076705571303496375963424913594704707227277243370147529562867663975735601902879884915535800783243613721306286054269531674432189635082742221920330585003054164248080138955157185706235116711502633361819636192236886248673841568621995654227486925216215351552921734646465582377326143934197403908213478158599818765134475674430140222365880554726800491319128524082904633604651651057853357401348031629773819850494907148246662791646185969776731982874047902640424955922395594556324604424746861031746880994552042532475352996091972669040421514635031909446774466172483184975736828578848641861278234613973168919312494283967591734389102226929471072578937157559333389205947930415926359103805752475219447887534872304223039986199135388518910386368023488912448096252105273315114739130472762726282443172702064969151836261917730826639371677234298232332795398379789128131745501580871120460052936494453389375036305776253368411293454477972341056343280093137878428142178987260938215915769763492063165034457005903123474489908703536755651346975163936678786971986966613171302941490464483432911865724825701132058390504286895750539943877256798959094971373568153323209018189433284937005501451690447091686974573214975209207512877910685307517697711089391901513357401590820411899948599914467533490252010936900639029661192990254802469348656811315578437951899139382230507748733520218654396701021576040883663663465923602006175359031680824829153913173317801803915561101449096937401549376695173953261555655302965275851033897839465838316013503696012782518871464322239031857388648479833179633302574949006467424954751662129073899796137895281294651336079952059637551851854213149266094351421936140095944982480881318282631013528339425068810994241044795707606970679490306091597998356697567677852060211105709196198299838538222146094871783581485051811051975390611398598602786233391826733979360915690599946493393201008804505103152139165540703569751044386080376906635045063585295454611112912073095634040823402783696931717138589)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [33183814861547495634986932841487404,10125714474249002219938789415768442064013990957,74910032724984567515422305763830335454836805180465,694494991317174426788466517167441802786512022897007666,70581019603985004606720223255761,2836696832719398262796318354956207759170782,2221485594921735978379995294601340410141920,11419293827322253826093745420911149172354456802,1022704966094778651087426829456695353409024273985833961401480766621237123012523613319617158471,5546280896577899459006290206024,40242836246231324253244880063864138,223578790730500104809330739943232379514935665022159305122620549541715432389976879486015149017505100,281815159004980933183323050761953779021,24665990914442893041162545829457291687306370382,111085747517962432178375463102555456231118549840726582411828559,317876058045839864891368178683899636210820619601,7965372125466544057556507986,24309189865680230929183419113632514297436151123,1022704966094778651087426829456695353727807299036451651187127165840871455896222057430834584920,64551319513147369602556696304985,2480459081324273244642196897855300393186794447936868,7938769264199122668460285286,212686946009662083740871914082182536551,127001533511534354567494599906671770631272468928271583356147019368192634846051218518051755362425676446782561645,9634907500484796991928062791745024442418077041,64558970806875391535277148314994,572047155050023126004954446256458528041938570487394962666317986034228062023791183600439767661207274402872151275350728904908233,23366613496112315596710819433815498,7847239221727255221238912398682994254832246415613508459980,2528774404316275754088805423041652548462170389257685,420164716655189716926911270409956755219225019700210820221377583073189900060998580575705,15962313286420362754300341101657468689560064198989997683928881954143302895837624034361421650030488478391778,2155350179426319883906366744616525709749870532199495995995964103117189493611315604145886567912,38432006945492940115365307694155318700121581,120309333018770789116161411038318927344,212684349544316538607043684842809105905,25962445012733952466680137309920754,985574720703768204152118810611526589095411,4391781955832158745730782978130363653623,1614362068863824083740763823608,4736713943064097238368702820807143464442,359574915797101804759550279690024590843,11672862982416816571090267190261638990428921839068335447551]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 77227284501128346207506192312210690861318981324590424063310899164081591438799208676611616700937578489863935433448615097300596640445371906955565502300629943425604699698607429835245881099721103651424241550759559631349394187951626090322523392161115217065326400992265208933087901449503695919726565162588327268399883970217970734930905807319502691751402889068892663287561253038506087212343003266569156609229565982150862718641486784086605606177150773454078052408105570696450916670269972579142827905261766844042719571045518958113117060590949772383829617554923848301014778602009055432485755476058176681004172699638546289877735718735701058866245000774273335477273172848957581252011944851704514621929801913165625732365922297654376082006014866290529310573772389643627997180168699896197371424535999394243167986853122181428937405637066442669419406598220464794770116807629032292909017546263348944458393676295109206836829648336019161489902441721518987011665848077199735535753299735688223394769033946529449450150470284053868906752180583771283233085053263533840340712001450740049725225606191170270999833921709163488485885853533139002836483764782198385124641748101029150245973173380045124580265882217927366885398583346033361744637925662795630567849045056182777970981469656501300450288059047524106827513271852013442647614746644610905160553602097646621688614923152237958457446771418249653703072153984036775236039387987803726822686255752907787086975949085386937695055742655625430930301761457801804119306296671329457744918504044112514984268716695087790770297433208520143998703121371743528001869305423607367116402436702912933998030122352910625297478045526668378226577456152672276594645233193705191775482287484253384187771708092730107071546200682606679453520564874050359825071254105853499059926008817554448873459277643518612093171536181363807232541255452483906698680376991150930572056977561831171585340853867195688321852992960105719881770983402682534492297335873935618951181772653303410947008954936626822762960065932959715272250138752650752520269805664757898058117307549620277590554136084891895203493927621161274119454951058606633925335745156992174088802694990799901383742535591593666904086129208977431355228095985867827814999948362606612237539874122749273248718526491928926891280738846078924737423217124649286175748744019529289501085298259293634621481357351819748145311450808132542238003529031385918952759819841874863494071133561771873930268878927665058511792528567725225673515889453462363310041891492053113123459113978337452883921649472466759450691840162684684344989901061522111447417386529441473076037834579986981324989433917174676030262242626105570848299075468885649931897551306510827708984009774474562210369364013293636994992524454228721946250089252124267194920359384290594173292748160567342046450976830786373938664651692024101703591279038403925452150226726514625491867318519513070180940148291134691547672979918325799200339985350784103026917585157351663556295852542222687179313943303614246368747293552092827866965025097289)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [188906000525745661541087193476240273687020017131147,38803160621662075564637694407562283414888107,1040396562526489432616915762434787293277847414434398381715696753598136077769983825706719146257960506300796156092082,9634907499821318967447870773651137788180700851,28200071594235001652607409495361635835933997724235600361180124337635328212527379433552970096348,69451851455214804730136551857896,291119349386708020956235820473979608937,35536663516926800410136913878687594,7882217890008741476854538091,1040547713364545645172173759872060337741610869706330567395857786966694963516250806380793926732972751284261714239342,2463369128074606050426265196955572361481846303858545,362234994718233369408034506071582580595,2463368503653740491568817233953394691991468666625909,34400759437766595860423767918616438,34400759437766891080393138379136888,4199311454657918706149969076089,36711272116292271491201861655433124335689594,40323767750157721820837033118408571,66777414969633833370749869334398,302790415174794730448989017684690961547550367619,2463368236023018708490403688946360989726508033613703,8522948671835741367489482672623957036579201242837933051208052737739898494085042521500093052772502593159720200657018770,359572968685790736892893469039371952021,1948524571096235687780803357135921470893562524290771201651474842450768420806150053337336975137490182038,40242836246226749388602029670440855,366887292782708737477606301156369899450,2967429076082324603288062675563905038327739,2528774404272719611123321455041563656768151611088832,300738741180654621347898825092590840300603383751,4563824228702894622427267436591624052054799745100156364494176512436900824907432385136403547540126018117621732258185360338952757208,11602521929149500758521194786615983376836466087613266462902879311938484399557098290766411163539604512454148388365787628050765034805983017117892819555794919423]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2631810557888793093095868576961990867306323303202319790469993709922680821497286599990297470727446742808741157586612884752577372196007709588320745005303397995585692725555620559250789087771804122755292349314938982342020705140852688205755567036830987079243432115466452974368480862441335588172311820104167382724674676643901726052822170430475834387866293457673737812786113936877408947661614470788336314816838969470363599533762791549318616925855536444920021591716738327879702780211671406041829157811515524578926763566053690037088841194650812607711568894788778307930731953073251620365744320216200887608009914882601551747291150970682405684035750892467741102620299406504819174986031039576687877617029933809783269518879599336258037105593022768727963311793167565617510494870375530006601513105689440634432250381458865870985860830797492770592346051479203112804034273816819879086340385613513450726296773944173497736237066504093803043740217704905997414224788524886328654356703912995624228144886330109606848399181641966791406679966830795884403769795752022367551236460414306109189054330000791327889053637352418773464715718422235493857417875449250105430970616805585145797373594921116418105247439541734465647927575195319934798452898766803553487361579101090282850118045853124794153097789304557777541570442495757299095100687131301968047586753595257506657846667720090079897127863449066129398814708001126474189307157668805032129830404695376405674083161866715890141368937025522430338608858004825914209539785609281469324324663619166191535561280058368529347473595407129528959525087176251846123105243643657985348659606489210033413777641505536721733110801014578740875771345692891537814425185931008073685737646519239636491309301712952011712660951502174873821025869030181209125578075963919811923177702686873548163711526139657253504680871026377817440451054208410886460882968855415315472090942909053612666523947207603969695065595077460202742037773501898867475435342852917986677131058584972378281222958618296851591699148359442356570137863006464274454725704062067087763196218894982492376272763476598507036451620713665234440632850972329070369801198272732773311713861494267606109765806568718196674920426632036220959751889694674899987785669036028273075266110665088671999653745309185382664229477078635991702937693865683529096021058556337873389535052490600845045743997042174796382174450134778992770883813895439392890317942684656902896913719601457009704793479294635703999104147125799872929696850722437345532995087889796318987739466798045727812258420528977723534767274235680206056672147893194336378479478050622370829951158485023241989441924631862978521527436767765182020431084236817302171404608935739369267288938288172971690279854468974224278099102178319965182960005967982921821916547786346570377505839469270001273252455138592550061121681370115995900158315374123230554998581564298699916300023602)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2480461167440319339333392542460772729582513389936671,35536663516926800410136914683994145,889033276969251199371915828103569751561429202558918703,303082807224774321541270775560430264380,32453885830527166342785341260570704,7989550346710931461697806419,547040583443329916317234404111786070,4333295112513194257991554461672841355351,568949567130793450269223302164750632,70581017186578303287725230235946,362231911494812392124038972763471192365,348932328978089941913235714821726019889,6106192650954706691718751085419825911500346727732819894580,359574915797112685091926811352596947253,68560481435372562509921805771074,536331471165347834514038716812337475,10725508188455698021739594429771629722443944330417991173148241928518,4331966777151479587148907549510984638793,7880733741073656192197304651,68560481435372562509921805771085,212684349544309284904552044478621720913,2967430405310508553880243159746167185711445,329668097495413062167505083074109415767,196734181413226304626873256484921450840,2862273340855081558357574689117,1892527067617583315990009849520397607383657868264163996543597857911102376316715985342759509991249518944,27941653058685646477376585685537391329108813039924769009430517224481595750,227086119949183062808325560196907311046901635624083460681573807446917047492972,93546855033405958197341037376230529233473721737581,1897366488086045298635729687372278604577732597793065190383702172041741007139479923,5395006947398554677759440548431757324078984678694575677821,271177359656683338692977124710313369982,13364121469896076758275440515008726061928750348742854091136,1406907989617125042180955432233241300361573972352332306975269179639289057933044286918642688067524503756137194565652464911149311723706114472990416090276241,763346332381255921648207972329059644401120571638522271,2480459036722784841422815459346353719246501298938282,85374812417503805733884641100555489375874628401213484415984047,20319920428833053422931494061055594399984873287947755959,1071210285219972808913142020647542134784311231317428114633961889729109902728624381945356102753498192427213148758458,573444107586028818791227098202785164801750167618159568049550072541940151143729347815764681265542447407559,699390463299599408900692166252088106855891535895241379936958030281,128267943948979000023161250338136532341749279511256679700379445691884675675688153749708623122249199822849876429,71887954131815838724526722902126600304161898896503032787668495047345016876869095142361672269633605157523963036387280200155,5040496584281934004780917666464718211929776610,2603973855186766480771657386521399130410407760011747,759305289785853248341780945068968397727154906462199979375870332200638587364,36711271452651829259719205708138235427922406,1747771992790275952004161891295463697949160,10883923475451589069374471280060589854799274476,5896377020848002743073324551627368491931287455989877147772271844867850104840694,13560244974684843428190358614485260698858672764759021036026,3241585944674680288313893419842258299498523961492289844287356657133229796749636482380177919]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 115541264914187497908725638890667516572936391787009442013219077279792962087070633233325787376731412856185283502710211997653721143170801568993169223688463042156202741479926712308804278489120421786923926864251517205411924944774851154599325961989416817805056980530931639808935267597066012397770108606907410087973816687636141885479327728947151881277898713340682191936123707720665527885837754653121637022832314469280205810528748547598966569976894536764683193160920740247917069019275682058005028466619821317466177808726669542676471229515309517196609542510679816307203260628994947873481301111022286952696381455113893088926587519472003634945382479300041180516796501106432578687563203518839952684081990744905498808804600490063205209088257361576652383408643690628185314153300379673350895127415014739440538397491470704808901935288108263934457113502918141467666187523883716440275378749651585007881445224581357851798724619916287233519598935849092912647688570115019149156507554809099359558079168432910109770626600418925973349853994400550982546974058748491887162884954941313409548050892850824566787525750156884520863504523960081228171340532511383676419761790170079923021788175094686988682097918753632742152682761831882300006532197842547853387764143143808469154795251831156213836205929879478815714271076721315492795656690747255329632359412390190264462735055079589660746107479861600264708115186885015461043438327934201259680950059780822705747666417511336646248187764946371474929241542624755733725425950014249798571026248764853895562724085246765494547062857847458035511552387786156253613028126775889138294001590787708104968942966026273402019490916044918439797151117125941747182468098206644644747115287141906807389095241774895708785761467727010495356969728626006091915711438966158557197933005455372733874067193035035495101661044540078429965979273473125406960362932994664667085012518159951935210642009831532204475338489107583517375322563118574971235943103506277661003032633451367444339829894357619783148817098600110967931780533080216192247563912260120701480168869202794788242643487077219364685599339781273900251613430163271821978546295251294956812750130803008220391757677492486905753820317769935921635621047929772911673847136455715880964550194940901917992447182402737640615368655899427306854787524511790607790461016625139356735535053327155292118959637891583454043965356469206947789990678267666949206853979348184605071037308163342528766304764738493261506117038769612390097821755454655380307030147139440995665091801908444988648440635899839614613860996742718122049432125077921069715739155943985477917871941470982519712852173838911027293340595127958866721722349478312876422570224187257872438315271210864443468371181353101202291360053181044899608415168039151313797943673207380710710172191758944946070319308945377843954239051914071670964226884860838273725354006271912759801401591775897006305006702814671664640352717289957036940058900592043065625256328315298006681375486430844129972673103138748)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [19656142924170117993092084505262087754500217597830734541,32453915545923812704590622852653778,567164715066326928920753265366278867,567164715075998335477670298763928276,80553924677041616943078183348073366783196692958853518541103836,227086119895256587455794986802111233533890341148729218416254623529252005094120,2558862668734937128885281118551505056016657521520545628675288382360231023779182408291227228916499444156436226171453165475476218366672920224514,4660951425692627797293830856353743421271058319014158909420117379081719154572200085651879852108384039754015528,123703039558314678754091963857140497351978410260000591690978895634527605767390410646063348098561127225323791162,2576271319302802016269231880033752974062350065437616621020947216107832498439945241266096335687882227017298287466447089925754418951534002938702,29856974723800339592255804840256336,38432053344993552248673372393929582379541415,227087776799713167086353105225138850714787749849783912535784999004358902621109,317867902246474119465613400336586009612263728055,751367867013431183645227504748457244572062149814723517,74910434220073885225934301346853932751276954035145,285804384960600704945160139231764882383,285804384960600707011213509676953445329,588905434173946895742464232434222368784032972303389435439678594481882433660528250575305420257175544653487147107218808773911542,64551321932034152465048713405431,278528698444983048936386164960526919634233674670891431992698334159713117064290500365526013,68560375049900436422554431628287]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10719955782627396713459000617238890065091338108191682813015877667657934459123224995071950442583855058550039559353164806475683000383872143323039683589937953700834004480797972525733834299176145866391350671449861867644081960039418733913497662737912998727177428837164675182559351463746401461041260643029808842312816803749512427256663768858629054072777795648948983376276358705081221408334858848631677369815052916630953328799100080553359719713601322769432149326795924301948571903453563279170612259340826040560329717543235793773483908710088095704835589155211332682626709180598826664426188863741042128606350403927236550083638137864895345422071489954435566717353928185476326269910857418224637292581342719220792580905142971330107588851528600697376646404339465124069254128315912220733149856235215647790398167458513465127827410757547336404688029937773939913909828531435296912601528511074205510215846262409719186713613555306161030570096437299706397834923665044936161494817138525838679439849761042223534054423321553013932230156385084590410000807343091357557876844052724943829698352862276055342501594166242906089415209878396896454308871972228320531082486159032292773105384397162079840129455312544702382432468198352899485702891969250450494979007397597530347197335125298197265271099140265295740144972162707458706303755717379487190264221231933620774037539588932126400847733700949672867982361503210141058624302434052073867164010848058282127512903468983507200946467124317186530291832657995038547043654334556507923533422162177581368431125268104176580016399908319495614373109765629889594914724442926371422480093616794143346115011686908524156917649996335705869270628174949494653646575479725999465929279667589336995129022335594429402805352752303384578274748810704416871521329026906284702866130566972126642285832996710999143077722842996797577231653521792874661362537637672316383145315238542113083420846475871345093550176483679364799574027965128026250946217445687839923400986480367630018442036928963195782873326314905725726090282832997661509490684638294663866018151101987608791512347330158596897298998164252449455915299217207040494108240116747362384550402199448803390457770518477722423749804481136275988402940521434160695732793475622952255290117191978240079111121212333786459004730017412553882322126954905731638759945620016022750836178831489874899773460293620104957286382410611107215511431459997123574159095011165805362627114384159897147896927376665412146968994290795178337788734732485026304951829426426993014219985137340504922219251172769981149231283162123931627901322990013083395270495419711801745947177882272235288976184850077226761343501203796191130261269674622440040385340199914714818532575814699466901355973054663891888600485456166681679086712427555136674530096266408987465230846759943746302852738366630167448544)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [64551321932034098146974741144577,22068044119972070678404813124150284,9233602980593028737465075579219059800191214608,29856974723795912049418941108757843,578212131431387473210512656064357716,637617001167834145900159624583708732914246935519176025,25962128089202529961073582353163611,2967419105412210899094883944179756536603996,4736712157835671195200899325692905661789,11390232969025131385377895551352029386284300594961274131999006762344,127005348322863281671009411033808807145076817663469341997250635048631141922690697533611002690849359988957226346,212681753366169456252632654461371196847,69829974032956226045671804031565056881500952953225263808977635575016094834588997921417226429127102096354042547289783903682,302790409756199321462746027752222383665691338179,4691412761840033233480636254365527582195,71887870382561876921687528373318160251957149939378261882520738772735836747873403355921472952324594669954146066101996463604,2576277397148815812324510773837777286871554111770953143832089837147983565894867995067953372377767567607674027270093857908176134180335389877759]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 554773351194155745080188197202964609113419371524053676152713026800529687949994291357367277015697724637934366813447034034826160227415528224134670933318926961428729945548624211335512297556357292757445727000221503030943856651803438439788090641585605215955476481499195604182236576352331182301056283397504298744218262744760786532435200492795563373684664981903518538502237124831394406596242124096440456783551448598324548554555129086165090107121086984150268326279891970461897255316580650072605914168938256242483885874323129320174788430255140506661837465014747982556237504039104399830492604320496484708040349537721799153343882865124626665987198387057747944597264673096676889141481426801990834756664634734467676960515387977795486692669345658000324051986971080790693603974045558536034269733113030358701734101329544453983141977283607839417554304368790313063658482648645489675076469322456186492388230216059817411427140106138623368623201302067510001141519815777168722227053188919437400062008643144441656266038821492539175131049527685980165200576938337487625559503565195805546352725850222205139627340967601823633594054884014413431761069297375362535544576294521646128288185012283111255077819527883141210503116887512908713328959853549312085921511652350999773637378345772506460936144599309340934905949317419932242174287792237057518348295077245819896518821927538788433123055929481187684714598779558090738867213860415816505740343723998698905748543496902739884382989639574758424579609161562632953689624954782011352512313571131972255406441417118463522253808368655146163268287005799765793997141023589049708211484759116363391546519515115560577868122719921044544719434407353888542475465405015282143337200395447767134751581666339760991443133399146325262672711222815260117888020367519433391118700589868144032267022340701124436206042380342114636864941443555017436925230126682756735700260222289267413189271791504039216155795453921483919018513849042389330127279093687375246845949975652165960736043499779087290367779165916593834686475512284974773484151458163284856102067139572842388638925288890391731534338070553797973925964031876541760583815951453195010463493103882289418439417333341859498652031091812561878124875443327420315251816925338303816482418765030809582236814563220301266506926412007734885346210731927957102016010516620845838050857764714461934599564362042479198987365186686363562421740360069372667050297184550083514301287610001070952384137342807729234977511587083365836006063684127261058124575060964364310798555392882919184214260889791725942873536028150771536445697066962002737651740157875497530039024480863493797170626572268059200310831958684204614932221053791228923582874749501998253368525114238713140828413957208366020451419663871580952973755807119098449898476603422689356364774484880012946071745948118078135119845021626580358434777)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [117292420296560661808412733258772618241343154660894,289512911462669593161679526315536537122426286531135872101476366174394348218007,15239098695381645020704724941162330613828412643819646119561744848002840062357890246319,2308629782974451996710815840281284147062448,120309333018770788968587458448642516692,4660840517936971705478263832781708601173,8073828106687545720126447846500142990609885016,572682221904299898749389324118140761,24016680558664473913482539632371546,2967430406040942752696154964602677319804764,312783712443921794754788862510266355367167960925,2221526136619016140598567471888444362073950,4481356459508333922265852250655828322146,15503582558943271688355640995337989153451755031769276474707949821731428748226769411076663982008198288746364,174749936272058831634648508984850826578182063101911033227137,313854148213452319380735181063779210012899452813,174589143513814724947013131127214057917619668191446350389265057570004180074551118233395334299220003576117234418878872344537583667824334510539294222335]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 360348878216190692822115670058618227513891677758655182022649699273118423059198307580034571691877933956174251500494574637644289161571164346643771080666875473839916420297328594909870063370728461577650380190650273989536440119790972831582417696862227117718280235366378074056561291242670465822486019954245739192015315401758967684131037206524597439414251518702785145026186268900089186520735632381286210164267092663525706290007915680051355975063744912631807974628679167598660499010941987436219470979258642051647274261367911322547707933018979482416757363452981934432797573240815478633834033303589249811421430396610765480609383319465463452031030112678916802945271955676291344117655016086066952689663401853935540347683479281176750690300076036045456669023693087895540817223710414001376852611694764728809092254341786715358840019260875185713502289392508637501525175849004756004790498572945405042210616455506560182150905258769510430869571671425212214575762508587612691917626484206626168332183297580889590057349592392524336563311508226347360739027409757836494386300621687153981163593129686408200702773223203801642644275206372607008752461671433740515769747780586413582781581444686547571263929007301014999819681058142699404091076081081774427350391749183162530197902366455693006599313176211493997753569767806316400437024151170915247223411349308168906136430150891373277857919416393168571143024474295059292875778992953288267545294931871459616756732741205999570201472238225779687394151666384598907963603571923734986679943685511063370258418819904652884703317789049939163922288496273897629070167026877138931318900179897303362294884944870377490112276386696955481690363565698933938139983590828861400737738239298845939765437275878676669943061816804756296426397782450953618939320363891343221260704156512141732795322992533378673413260469830806881170274138291176683165430333931857336399803188625176544736576699560298632310958855995536089435004478494442109187346718796373611165460309315205490750912471886707576432846073011031962746078320226883904314910298005487160486802344679329627204647854881777246336369764643013578096311111875391984933295332149909955066744843868972470542015873297785385767177905767549580842302009655921306277997783410681395451923573281379720209687986107604450700818394989400419374388040722425457424236599307173638946627570788795997056328211754817148085944199979553698382960564212167203785742118793585426176641571291128515882773468294010332735606620294984877012865319257737028513577107883764945669118090851452093268290859337386448294459923025144610995153440740941493345914829383136256925316460580010519688923229847832256462037061599913754331123475160975671684151526316801359520078328624222187788332256915583245455037866063459485492648739962065386453962950674445724195478747946295239596757971675496691722655269676989)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [80390663881311664796666471794736194827880965711890,364887933359519907732695522460077664277,127020179912545983090491722416590731383086539199952029846470742776457724152461652559391314861609804571277895918,14686197878267918539238226717288687,36711271452165051429231565509877110340167921,217537968702760031457488629392692087575362125204100764667546226957024816048873879220943798216534327,787021638097924856622445612336647944005560784570566494621052630107594860880,1040549313843576693477308190036711271490244597815186233180386366811754058016724173300933797869017768195895148521930,4686217568024745885978857355728790101229327800617841895770187884943219448329057790583414651107842483360555985928615210354814855679]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13596345313120080122840330655288287731466179869392566498679164494086603386695251201786980038425154520146829202193580976884260602272797351028768864517778092513371071466122436538079557991576796062280631433580230982273441101245891483004939617696506704327829214024930279260576459229721554584764875049357857410314263121085973616181396239226594524680822762543021984945370891380083871888679556832026504776738064008512256546546888292523101063594570899374695275397379215737486891100936611265423521244604363624386080173047014504895030537119667016743216145683520451963411450404284939811815574946482407420589668364756738385857189822197005925766814928644498720019716458499344835235316570179988211705697780417760080661787384090605919242202680870599398703108407212368126142746010339875746048471226336709992929423959413387915455646640099892015948844826226731957152091895089695993749858837990890219258713409756602124728594261525375770976456273871819459433567722841683429674261260456134252614615260846459338412463986454808471616477940484353094803106145203600076732225439640664606585141446817427087968429169335095779111549906317211011413005862238876502800195326328567171839105329886952315339753710975902228181305679829375407968384825237805980648454629539647849483836032099746073640493321480773402240539575848797286278026795627538674669637195499501360440116451534432726467683713849703062477967701356079415776452843289267779957133603080932834689959022995960968311016299169168395800154537072705643687975665681262664949243695604175655039618904454223327666516420519645306041925275402053249747686199592128554182289237273524147923619126061145482862041779330387310787315037852215086592492102032418121107355318631652650525925363285627295532035572246411817669640405992565187180707173901906208466072638443256809724213379200359142868692833975902991389978790754944660096340867897738496708974755774595338743993583425596287395442842907774378456464296495733256983092064557431587145807102061856832553352287011311130304267794555393542952381935426495547668994385505027826742746588804011540392121672985477803530498130710687449407310955448329093461045125773898817814743461515300623023314547534365454700737282167194155877693691286132869135827221847355689800636772839255954616443214738259522217171823749452799482856335917586354353810817245897311675392019487158071868719933382781356261089954896214224671682945461697006224124939002093476956411587613765408415913826552152585161218062858238747922996024099809310517995382818976480831442383388578334056398291677142015621375725590207195101603249013892375581757859758208222423052214663857845853926646218101627216559497032332906960979863520463841184392875973992748933118509139942793757397859874768720513188596059982779491079705975614153190135591157112536605)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5387806432348279205700546341451,2967419105087613117273942953059006972078711,265862232723678548598811133839222778619,2221488918235134162954126165290756512426833,300704239262931756275883428421448925836013054825,231021370558787025877686749209032911057575423372090331609266016705033373136678120825853107100560325,578198365717096877491844785788267462,234826097466521146961941120605525928713085866383751089043198480769038963743517447471497085943131084,26844184938050664136378587753465590830146558708840279029309624724819218373320383845279308295121,26754555355091946748582776143175578191060294099518977834281634545047625596130797030207238810578,28567517374029639365361692805859924754396100969881661097347799544973024952920166698710462475231,20317621486757531910645613948782853466052040712976968678,124546711080725846100995796350360997392233730960953512047458161099884255886220480143330725616181645157672791020,528804518406159715863413404949654509,3644650234838350151290476473326,32453915510862602248077800548445168,3367343201196612512266693290996,34401264523347696187571032771800053,35498353562520027586880086553607694043950070,766338759793916995195297696270913834044454679795051511,24015403004544226639020414756760568,44136821136728013373724545211706361,90989004122527888791344183013264885447252287532027,8377999082248426709708200587084491283891596494575395894513645810531878298759493236415375800904701,8533844406189608695456705535]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 25710197718335428178924986187701982098074095731010113481225971958495331490274979521853585998077185862717382361319459043902737571244174028078951725966956629654800538567292335661105327839090447320595569842821899309231841345372701611559973887299935243936051058014947196690503175115715804536016706639924624569368392781914113845956707918181242964792930693505893418123685209340433653663685963307699584106133146489103739268060515526561944489240288131892219498341861537923737758173122928885873268981514727810081279287609224803991586508000277347767023793422852068673918256865897497500403307823402557620043978692691277263181646368963641667069797522866114247521426646069337594682336394428766209718663141615877264934060658052711251253544297435028071853338342666982247262329400951889549723373757588353657126197023205176049190927979059013344147971393569856746186233979439934200937355924266643823052106499195457831859086874075454898424160873407083380810194247479005987212606197671659315528580181368700551319279304507335905931531461845014223826616558204059023329493310758683062958186987759172742109429830891002855397573911990456948876487236405303265366607039495913094631745433209640129480312260267221971517127464631392481043569681091724857380409948390713994061709404804873661311167911572013228734570310734807912382506728473127337026383020308778075577414193339845986688490091442493791158875520565531255855732795588451912998522372009578515758138533553632196504820224616819288766980415060396138035893664073917108859343752726624757236224664205959403977220218518666148691576660691456657673636071851439766354809983926431166325174805662731073521774317930266668700554152000261698407520802630598906623981166477488262734489776841385187297230981305015559459262293686260759750788472924559278506660953343548487455292885432665853840490235590630766974713238386870056267316052941027952197070035924254957153932906350774554518945785677989704714452885719601318503036540564210884100101558745126715866997075521348113738362373783240071952437094843822038969304403851982332114670722370318339998423432026950118980243008608446151515166775625736683949038382626887622844578209550190926837481983853803621347164974494515790168298576522337691110255275574538384396472838826353904589658948039082941655587423731217228010940898640507784844984294673387571735922057578005450378222075038117135959098609360461104407557231519264524029403291103586670301499241017553386991631749671382258812222542041188020744776055311831061807097547622911976433496001331719688949170290192501828528370655254564488654058558581374891714886732720504882847795815687603552586027498223017338560672144764029495815481716199415985078914813305174970979419443421496900983096179763233616858108907017597749425673361010801347192157894764585925702931176469570134360347069859805870300336183859869917204418502733804842015727803462306198763436630874858453845963757457507581963556001591080464622466344844394532216305)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [220641808556108853446036679698556487984037055462905870614636412984680465155055851268811197845187586,14802541633621589806684891992340852895472369916838245764383357052799141912529196677751415828385534895565827,10000216203717714525100978969502285309229188051453551419908443840431194043436463156279257185909060882206403588,1782891125037834843280741829128998537032148592157745678190397944821651942458553230703623959535834737669,10165348104068999673936958073964035568966540730673667660817550236867052490514834062460298521732989931638336518,10000222929788000843755838596498367491252413847429653671658888650979773802384192369897818860356202722519788551,9926830974076318555384292327848700709146923767776268675699285808119392270349360856039578266656678700550040584,10055266896571762560034498297985617577831531407169692418628590783125059951410316005291499305630845738997099529,10183702819067206564684704268122534446516139046563116161557895758130727632471271154543420344605012777444158474,220641808556108853446036679588061146568720158264463109280486456668778628738063651265630473682005003,1923695390498705664420265046249579472345337506454188160333196341181172288517831184228091497342421806096,1782344312356639090299648703572440001057176359807023602710876557582114218576788178533437305547038764049,29856974723800044570451415052889119,4736712157835671195938823138435496553516,34401264547526950503678560564980781,4199373111055454801342875610395,25962742186043669578223115644087581,4605853704214400821762163497897229359815946504157691972190574523796231428422047753011950888392068741831175458,2967430403525418814597585341019595368934692,1782891125037834843280741829128888082094450568296985577390372569394445749937979571856029283731265137961,362235157135993127840170233060392807723,25962752021862809779258375456337196,30506011840787566585062228598959405,9813313462074177831624325170201833363219524910,20771574463036098655009667813748016,91719710328787986284807904699482705262825159732530,9144340114755112942618933269879630462801358131,126764632968600562996,69017936546041208619382311562549,359576538647371299865823578582244830523,2967429076082324593615475382930757362560317,4333295842650173814526793290686203538750,4199373110760162767775937899840,25962445012733067004950200473529665,4736722380605915902956699162668294384963,8073811773133933515080201604500791545171815749,20771574463036098654976681659608391,122303661810090528225743513374509215049,80553385211664795711911521978771629424676099982355438952164683,122303256003417948548090835301592477005,199140794345482287699634967885259408577796373589331,40323728127613983951363633636978004,29031961576633902193030898422817262975115835763637494562492839567425823889266207467720277077333,294816733639495694996318748849509945897377705313,294816733639495939345880299153454550860699905387,15608849741239483920823462626078469270818854605361726658895793888805517540057130114455247963155879788916078,15758912638765152093878301954372201304317943793708663367967646910017526083189243427949835480330210616913263,217571327191972545202593835885267172458427973179303758309027120074198664526142164725921609569906033,121280769051555984268455521707599109472005803887812288530825706558459085138048514995027214362681632816384552311,8378003157813502621671429188784995399916118345641188933897823668822676104235004154369228643872120,69691375927707477293315879185787,1256565432930229941233481072042256313684115644671941800514090852884606801744472985647014001514608827936130,290802583170207788659885270475169223009342958980,1057562725078451573640943431423785517950746063583015712571934647486180850543556588671159418739107928485536251096453,1057562725062773086839097187790565222885463251219839910404194479537031014810957127943772129098469945234813291179398,40242687682545539761317280946236810,362234426345247027546482342635132530060,1057562725096369531578365865108245056195293617807988876549811843765380763351266923640600706302154948431709108022669,329669233399483757972621903179025919387,2967430405716394486055687212578685037161885,24309140885626566414948165253199162035877817758,265862232723677339672991519210048040351,136260555765832144891215490702471572896,9144301998477233014609364077439847851946159521,8832080672674216534359837585255741230600629667,1631361387635002802742304345586505555779840617553243557,2967432401262328468137103725624361966480806,1856107287260203313560559116121158589107020585479590492568846783212958032192017976277852840943476125095,10000216203717714525098491867571492974554576140079888218213260942636556286794965435743637869327598091323420072,1905103759289161199631071111248636994218010490426333673681289309810654798268531086620540991498742771113,10165348104068999673934470972033243234291928819300004459122367339072414733873336341924679205151527140755353002,81921771174454423420241331450012770578710324081269458610929235017349654492343561533629862470236598889964609056171,84176372053917303319015232822930534124990979328221445686808234350020575156453585639355013508685976844875266633132,232556611240855179999396410042612936509223499786150370312813454177249751063096083494486405860666797,1238647474992807507549021533797708538603259383396023406322703347212081988339544588631597216367660809432495,1220729517055385073864561995553161205234169316716187407955691027269186131805590410520919961622263114083760,1022704966094778638421783402950031854044914569799984829299125605578418728843610736408645447091,15205169654215291620354217849202172641589069737422724659012770087438832706331602577779859726316262981217716,1392044021322834710560254778876497702283388914208769691147674119293681185896092486526412750109307554615578930069983757467824697748917,1855890617977467866256674090959711717750103118835386270741156929816706411059367425457694703263275920822,15203455942471416760374674153141958723133143875462251672804748910047766443713681356480786933150930243268023,60190521625808869078453541940763335196336376600781659729081268680246341054,40242836246231324685605836648918464,3961619713264771834852264881605,196734181878692968323995854476166868422,329669314529127012267150834990901013959,372202663164069242732033835730715389384,329669314529127012267150881179784621513,68632568481779110755952637026030886488768021756232899103161105307145558924517248937852067721406164427,35498362203394485628873694475347246209674702,1236407730250629703338767692827051047108617638042573907637138620155716814376875560760261010897614682566096,362233777308130038105880238570134941138,40891873370475058345429379814436308,15758912638932026081059623054559312375112440052661999658776760407669638708800354344026448023300754529955285,8776623130278302407740299847505410430348058423920204594995342218864533822588776539440896908121599752380092583157804505,35487470508304469151083037754797410893278683,35498353562520027586880086589658481832340956,37731153544924371698782227111091766568029572563222969074501971094347416532620195092848865056323760575971414093279,24309140885626566414948165253271219629915745760,24621182517744830252548302609700835026864549348,19784816082737261471950353002553982085513922167181520361,362233777476504391001411351854187458026,562243742636088842331202325371370375587014721121589653929628070192130150516736474233994847523477179706859,8589247504806682855256206828,38313239094111395236626066630860337257164271,8378084639252556001114879926612531775042560455262038212102367208722083949384130219088248364445168,1022712923448827228546632964130328086091424547081664737464168865091265872244351657431558893041,40242836246230733957379544970735091,1022704966094778638421783510793113951037957166575147145594009083682640508277003347691510541813,570911791224741243513593725497486839,15758912638531512204592919838716599971750386487167450311542217410068212725613811003481929810901978237218298,568964071288992016605634679035788688682567530073731030794960279459198115973319272577279985723335904439803,68632835492390267326272609870025794610875979275056689645302106308777493878561083386561987460047416829,1855890617977467866256674090958938695168050719153464977694352104915124572831460062599903917950980173310,2513354867609434271659204104292559434337598350863871]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1064855449228952538627665332820791574233607668452710810240892304545152402805515253694772029298334467605865747583623522602330136511425503933693416102786148618947872005012847115827340063892076158528999913451689455427134992902725542777507316715048290291349958008902105444643754785040514550864721864207451624368331628376756141836218051403343603666971107477142335959876821165676212997415034041472313984675041396216577327157025602378809104380372083747308236074581928598471175860814035500932136326779952992357239107450878419213311532075292072284206935077357437225169666109575798713826444632057353449498216440675485243305076298945996774694194504777804096263076009393611399827579277649404761441204871926350412415833690011813834850994770486185889758604756763049712177201478439611231577539332133348451843419640184710040672711758051155874297440307695988623465097779671145832966053699051224336811547516105076478635688899765226890604845332620743946431951802430691258082644221317972557292010714071154167643982318557829942427389714925150901720345764631836331090513455149282686316064174480503865036622706437794536973309249706804498273559567803112305545497522196784781678236116038775811400890815276176408797242498074429420119112881477720374713629765604154969460779191343563782097995140130477996790017127362651416863429272033061771604520757997129665364799593136391873823742431040533732895154474251199804184439864932309718717023978886919590927965131221180569793650254926516625076663433849061631297476795449509628016131098997057541332421469023056916438923525521316791562462585062741144876788993938761805576054838870586826453093279058607530823682542341030922556375026777750886702575169550386464964631153726109799522679131466214985570812562871297059087357052885632990272112526563908040626245908189392434732357742904244266152316265650654476694446160914922053218127361082691833594484205426347451665872703488717777157063490549880283218900012005785833977265292336026663505962786037687363334569978366648675566473519935913211068217418874154481526182028512289525561938445570091591850860472926236568771526024483797759174370828958643517109566965654181291204529305372221812137840296174300336188804776327008599882338717349473080287685234017226782711214641628911118689935964475894054317262844157790664317158496630142212389034336389127319789065245486143029196147031225771250732030455362158519961307572662298780249945772868250953154302765551100144470842164940765750369716899445305693489160488421383901442306260761837567818469849410295454800340893101732246370583504200196259341885337317670847889008134629905245459930375644641653521717701603949474758114963870070192209745933782733252919299591604099054533347635426804562324338961346000151070031828676328381588172486041037542360352876814110809200908600427495476985719860811094637375059109997773058312990429084149690417531309566685071565043068759811976564309110636725640175246160549845949866738112918858397819051120518619376565521036144915037235737247950189065487373432077605786179650543493842078029528454795062977712465439318968090871943355906845195967439733743087012985683095631311015310300300379854148354192802798424363855884089601320722739995324925826989274936111087354497187867857820313447700988989156368040203661688465656189512218542558824190278246716597227599722502803303941023336461340004815912684541759860105953589863216925909956625754121830894)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [306806014112479769489648937331233336475817389568,4331966614783260394419316114584426884609,3644650234838800511252675735043,281815159054498534754738261753352334852,1022708944862935950253495721072342911524703743432458358682429341379450726968375557164554628614,1210124211857491226776467210521976051474880442948137251304433310143684097098554734667435716103,1234568643573505059811688558782888589407498063672128486312066995535936672695714775141636484616,1267161219194856837191983689797438639984321557970783466322245242725606773491928162440570842633,1307901938721546558917352603565626203205350925844102191334968051712694399487194896564238790154,1340494514342898336297647734580176253782174420142757171345146298902364500283408283863173148171,1389383377774926002368090431102001329647409661590739641360413669686869651477728364811574685196,1503457392449657223199123389652926506666291891636032071396037534850715004264475220357844938253,1536049968071009000579418520667476557243115385934687051406215782040385105060688607656779296270,40891873368057206742228918752423439,368963764171054698768682452689738978364568194161958531158928703132111487861038710271796042522097453084631317368502918928652152344,1843313926309965547691532203154447962548613685933358144872217046710597506984107211911100091252162539034,562238001002734475312764098858074948479982060034117611319525010063210226984506824946624784703636591717918,35537247881445889757286355971550751,14600964606825587427734722187089691474851185540275019358668432451148086567398807236692974781209430179556899,1807224289351045850939385916405571619788942699316091000983878708922503118599282411231910132510449839656,149014833624924935774482665472245805054880279099100835196414030803343250591380808447732605806006349355,4722653366777495269352516043917138964015,562238001002734475312764002517245022116004090076935875100251692250528553243089171117584931731512720731696,285803329829580036330057194135986023987,109478809488669219427327286965893471781345343704714882217061942,366884209480059597679202297474452401725,612000140148179729368214355342492614217599777718919355796768394503679510501177927669069289441258760731547329393438285,226549147702327620392660411494011071186903393317022283014658528245041251374089763670755741469355599,15100427684331237766689092575934192581223434269102735723809145314141686329420900297687895662287046484012659,68632568481779110755952637026030886488768021756328682266985310079595512138235621039449426472980295296,996467079677526580929101913581822694665880,1905377165678647939553645340097469393410504712470457506178130512352488932149536410871094574484853730975,562238001002734475312764002517245022116004090076935839177271796040406635892669896325340277124138971279010,15608849740805599322485571205918514205116241178982501772438243564579212874101380881427434316564677294927525,271177846434513826333103328219351494310,271182389694265044307278292403639561895,8377999082248426605951249636966660948335940155801841097027769686627976976696774534642605467217577,4605853704214400821762162708621271221174305505910258688797314427704023588339046347609903200191895846063812294,7358112524167438401264119066845191402313311511604130358555729059667663782223619216278282064309855776816607105,226549147702327620392660411715109597099634180756504582227953607170531535137682537967764401069076466,226549147702327620392660411494011071186903393317022283014658528245041261299371185698941610085167094,323798870581021709044331591555180482575724600272814831756223059335231501617295903216447229054749557249365476241928076843452700870140080127]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 70984615187428340080275159711887114564085198987176396695143559270371983217798580928063200200113374451160374406285033889178382155536316147970435170466215283544945758682470147601469772348019391041829833406793718171233047106833789397111275240962894719928009184713010965214795884863690896459495462967789160126675795076190476589496456399645588988317947446255383184601900760387621007619162339333292090733219598627422740635953737800570408013308795153391795202796107630459135727546210324616280901937419986153497990679991782485471966053691935027790431865337182437386915325014748593221592622078679142496546091107802515308052433785256894493359146119099861456328672139590180594740358912490757754406114718073968232694106709541232668597896526202100161435713840260397938976622364356315968421009656626613138794477404824801882588291982587039963346915902768212875186654580122776733740134270455674162115729067465848891674810139695912095776963623265826908803907689825208251671004514071349420373762950313415325611640018112395941160678793466712441080129360979705709390105907862993829745186969850529902254617654560962041590730313995499729741808677601126535459366592017014799182296995150309441052397199242192665651126035852615105802564988171531401376805060009276243414751696094187425087139740711155841309875068354009253336804808669990527619493870098894517588163730120936217138112385165916553959832590862097249600587171360125468397007637432933541416383908733774489814039891981708403820088624938388110801237620177472852483080802009571271404432397616022877340640847276758449089167643226162234711040145671346878175052764380191941171235765062091045132312453774637710115469359489431508389396299444331542309548334830604587800227220827638160715181028720002484990058306717160019170504691822500206604039313567611156258710997948389107216983210590727165424048789998785084946114822850694340372016386532934186982106819480909015189562623595346396811269718958764273676032563706959851335507610430894046350468859496447450450856447340930646478302245018544556427753569928583663257886635565399163367042044414110620333133293997185499904898996469973952958013426224932740494890245431277760765794294840258917045404084950979423379696092986808638893507646057785291212994286644788044589455299119528060959324099932855781288731473377612406638182353153060205287366208645475347468720452362489977145602284757647414994605185111071440348063028214816131378864020438235552521496199641291149752275094080405311617778987422762146471040407846083789291846608493289127007756000682489130940745056457573179362344152489397693414554579104644060956346951623818179293184209494364473131090512847644118189295139878215536385707590089913347140861643193772597769459351457150528811761261619753481402958062863993942964874201659235494365828380551850344149185854187950061191258855963595901855947529099750650781641469938149684009130679917059561760211743532248098936601574582680052050743964258127923131434164703791694146339357900)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [68633002366377448647372796981096589107135535188534302657642950828227516864049124345469080497419301123,27654925256631789598713429137452523338245043129519321657062808623662262130626191854340300452140,1923695390445741235912221659999584957489060850410739133565049027333278439508089087087345809990770340148,37731153544924371531875636909025453843858916852942903547349860882117505953776439319516419082888231972440117457205,37731153544924371531875636909025453848384143604479537853683697180227982763679122455430761605098085417614378643766,4605853704214400821762162708621271221174372905776926271148677782931330159436960367422180082509824730840805687,68632568481779110755952637026030886496999561986131060879572405210900289600350199521949597291258163512,562238001002734475312764002517245022183420411790385650725457143487695172406068840528883191163477192454457,68632568481779110755952637026030886496999561986131060879572405210900289570623922543445480514408001850,37731153544924371531875636909025453843859358564709093522994938979527694668361013258052314286121982711651914330429,237123230356393865509517084499910565114562650655978022422031498074833830305669009386082811282305342,14806495090107642470874993123260988897515767547020833448064009248872834317955072602354323048606564614254911,1807435017919837643212104280413671229661093826870263711417812337851366451293009892331411414746746958144,121294906326930462944793208193214367869248799430662099424416540127035261346873797145626773395468608821457432898,1220729517055385073864561995549542371161678542072717747647501046523876110727915587151430978289567841497411,1240887219734985311759578976071944161168104662289411424623931638193364422764406421386913646971032868860231,1220729517289033111791354951590099786043543082700931342294904042151635250027787196497898218908181329981770,1254325688421700174949716585798626450215367765159451085318403878666092128095489610678611381307255436718412,1220730338108886817768528018826377937662948305135167776437647167469831128501817939513221624636440756465998,1211771359140175600926298249704104160550461723146229178298047211065975961017097295731698114663354328002896,4605853704214400821762162708621271221726580043006725585329122957443009931705331338236964026337322546273300818,24755193895236041968161772894703365289791041880,151202084349707947698855167699363426420233448529994047632839801409753203590580184370956118983029403993,28669369172846363669675115090280393662448674389564957909879606567440744017908333534019632345434,690804152449224262842832007263297284221539321101062024655269207850713121607261847042710617432556793703221467885449564,149014833624924935774482665472466660937977577140298747384006895617821686078490260817497806581167927645,68632568481779110755952637026030886488770633128736311359948451206988513285700369106618856212749463902,121294807778161807121407943665754020143602318122983200259794609958890759059559150757435243342705348813837676895,4605853704214400821762162708621271221174224626070256942623820803641833280756075873222875214956062284177322336,4605853704214400821762162708621271221726580029842689126705599285346327396972622545688705661253462224984453474,562238001002734475312764002517245022116017254113443550456776270510541542455247721399441240398068411642212,4605853704214400821762162708621271221174413345696927781814935857072694202117966550227754512069941275238969701,37731153544924371531875636909025453843858806398041406021270973430397995154300121062268565809030527088529225396582,68632568481779110755952637026030886495354057870180555651104163776118795961072892412768421061448544615,153389335074490959623227669926701903668683916002085172256858436830641592076889012663944832935214035304,4605853704214400821762163497867584775609344287365680445971608858611858677797940946438326337607639946049466729,1057562725069490680527385201549943197955243276228394918233247237681976793132163579975795666449947004191405441659243,993532060070346623127187633828469757337658999356651759710938890139547378693532202536692667809579653841634675765612,68632568481779110755952637026030886496999561986131060879572405210900289600350199521949597291258163566,4605853704214400821762162708621271221726580029842890092100709381612730860697997839553065904544989608673390960,45039521993536950533286432213102902632393578351850247507192410045519885061493114872120300005279513149584135979296824068518257,896850407331178245548442100148695351711725145291878642846058525042,4762851489484524764299686640797747730604753685053010572819831411464377203314378129558795844699909185313946972718093536316457333107,4912437461100192498391180554612,2967419107278430314271948121839390065537397,10750244246116578343970461430548399188575760760,4991683760158784831750525399417,1676260544810931056515026775153643837512777406735626626,368879349547960068857082329375143506308,37731153544924371531875636909025453848384143604472955634489020238022323509176166970590911278066504455103067566469,68632568481779110755967474698482982592884184446528155648812432070302095442493852111833199674510127495,4605853704214400821762162708621271221174305507556567254623984257247261308783492243885742190900091348739797386,129097012340865387936006378289515701873434948292187977384608244793228723722027361618278278866424609732066128272,562238001002734475312764024752042683447260593582707582008731678603450489438344284633274218186511376036241,4287253527948847732894581495594015949380275615531537774809307548621780563315854903757201087879784009669307463496127066521,562238001002734475312764002517245022183420415406094431798486949853999714549242583161789040463059754267035,22481536029108124047941974923106342922111070624,15004118660417592185635122557869749477264203512721645793820138063524167767513481205627794932823057372393889,1272184572344690469675378224019603090964788792313426339,2967419107278430314271948193896984103465380,217638076786845073642668680313598454227557201191131064232226311623736809382147463541847200263942565,217638076786845073642668680313584970958795235387815622240035714037407928459225874327052928315142566,28392332280064873561942606476656718232545674688026390579793091466328548161140519741978690302377,523346377923425405530244177335230832653283650179992416953456605745368638303200008155208664684343664644750470321123771,766338759660074409054001255915629131189409929249599934,562238001002734475312764002517245022116004090076935934964820258961642985784233507529567982900364806566339,11630811632073863895650214910701828975330013578106331900208665121464810273984117211577084415810763782967139973790022618639719134247629257,45036969989621615127428860047227652825267020834861636121439570456389860024684106056554712632796070916406967604551184883495372,21156323113379946501125606187509892091499568816112427680520383470651703659642371424628926946507305501267305544279393497625039,116206072753179756908895132065591925999399545922222696429475492331376948746653380198449959610416738768,3421101782754475838185337677336795674262257126118960211752757102715424746970562611363557841,37731153544924371531883794005052774475070033015697593848350967514840536591840166061220803905123339810847303250389,173312599025492747410336584594380706195712458699803994589739929418152946520326355118999674630511814966785952259092558806559863273,8378084639252556001114879926612531775042560455262038212102367208722083949384130219088248364446187,14603204351567765231945279621955043079455242952901078144480642735680784728453256733143188062256860286267885,562238001002734475312824844326185913670251433549727574663860465184242888810411861577526365959140384289262,528966777667262268247206356217606640,8377999082248426746761669142850430870669442055272082637090427413904750914833739692585321786094065,8377999082248487492218019752825079639396745493018045992959485268637248225026590187656774005404146,1831284047323658982107483440905301045039171254063445476471875308375342765488510644333370768778535743987,529029348137634969220248439609635316,8377999082248851742635312077025877038504274902813041711850749927164960638282035503990588053762549,35498359544208228207994370729065984387396087,121294810017906549299212154223196300712046771502388208975883025335489764721738245449080868738252498483833582072,4605853704214400821762661124623774175191727446557474180134858885957295836213558678379568467971737908829860351]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2137866424021495116832285756081150587428823422129426888674327685603077056673485062406208820082156881360690453194758048901866228351385655426505076431894322800990911365522913281118563637723287052383770031696052540984437532405415894375890668962026160506242797496637016236001142089154469240253354390423818687070900206852615496332349117968437542622572082714274815398306987955417623729426071998691149006170104840354837225251783304498666714810771370034040015502992817525433289729992133422605145562551127554951962417193450971242662656857342411051278469893367494636857914996029297260164928376516048839263392968602811003965291898200646098757744141029437991666803541981497386950127617735386989073589591309217071965921452603770187141088280849211114172355392484444230581487428997841150591695967278571921784648120513259478379561644510424199171205829385465412697878662713722337207294265618071159206665262419535300648848959068422855669312311947866435813409595038719584658094631715642218275600240421217517039704184675742928573273654511660735825484269900657890503410715851698724047582957003231292686813005150494566836448527744788514895504844090726843006886247856599956180944605658449822559869551654732927326342704423868315806675985493658456141526299205506890208534682654047695503161716124854815961730781187808866121400784663646757803232634378751535302528577399409141283183065125093965052924298094063483218771021746132362453713230484369929246431505660223317271041336746917410692791732162188110900226247529092128463635822274601970731090440826985808488152401789959166841514054712562717155293564976108329708653917960981061043787599391714833943874577730390604073381662280911169138419517129281131532921151481395726897884381709973933071401088276994166143711065811543051774168578011452354071342449828323583747244820892731746878669002708352942797313914023715207261388539844495554183961953348629279967790168232822945369051919639701507655308759527464829610492960500444751570016533812808923472716234853535263000540875285089312708195919115504979456177109873736489981403614656779534995155620831313645227903371523728973995714595233380065822946047908006182587321173785101812657278241178635273001668903414735371410640911070603222494421741180803239344164052370424595110224185664603856223683821487494796814219206829522491939478847392237146680345672203889928096423874965636586243667502416786007039839249372194324272567745535946444657167565498599306585008140700148747856522933395210882973463130838793104536975939783949540308277502383400549810231129268965747216573985572572860685801245917301703394990656060962568973980211103108093399268683383335496500313561470104215018227849875428712604125588325450333514182343616351773017766447505259817496988021829396754437118208397632932112649910204252915714805250583822369273228549341808329907072561763825581270681523790612929583517447012765484344235758076038525810906590281142030065238801225121698829482135670309975509870796870288496435455181155557835476684392797200914111742995512416961112756403580245545295542637158433276939149116827603544618465788247351164334368416739299875865812945454929148548771157947573123245357746789703983507218021705896309414395059976146460)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4605853704214400821762162708621271221174305507556567254615000406414962970614985719137697152312337661874516480,14603204351567765231945279629370259919129312123893354426638570709690582105830264325766208131753954756375042,37731153544924371531875643374409830263523683901123678345435681182410912802828117214942499840391718896879391584943,562238001002734475312764009929750414396396796121982145096834891752299283093175618103398526920009883693860,562238001002734475312764009929750414396401734243082563527688388656560390509247683963686525634194067010388,234826097466521146961941120605418085630988873341154313880882185885560859521738014078885803078038401,573443286565999657013461176463452612935252226781590110359468212767637421268344002828058701902523763110894,4715995398491629457312055453613024899043027298179521285983258601723828182721704849932810758089746703731241974,4715995392476589762347160524743607995299853633338594827528022277285648299956314159582711268128397623033967607,70273807622374545286712491650182340686364305254781539612459414550914840233161558209516767656374547449,581401256661884020824133896147167002059830548150484258666341588507986418094434654967079495409090982360593665330598308753814527]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1249559204475775194994719774053771436246649079837410877636396248736995342222090023018844414444205629206659372005145323831840797795982457403986869889508237399340829626551815825680847870684105295933461022853689516545550259449240148395803467979181306465222538018092179148476046994359050321266686448950789558539096485180060640810138236498236213125274646942988356120580325228699606678526672516640429148218311519608834528967033411479528037874156701928017458855343045924914447936525262304061982856441723690404856953847090041866619654522579231061704293482236936607766914909674559101402665473269246270316399289405322513265298519177125251103620341031587400825500348418839078216644978529167192396969666912809224676207366036054009637094426993959489104473666722246333813570020808640617638895832536927829503305374714158376683495836229719269951265682401535205034936481884770046740607727861811444647678730077571727797543559624487743771928408713118972752469709358393752535563551875455569779441637300281001541688136475370406803293695352620339531991255170939896323432216556676255889830173323236698657603084282567151998191530540299818540448367322391977815852843495886292569318125507790518278977049514461056729783161383288830054907731114906874238806669010696486528212938327958508512168696288343456389724622220880840694649007273940515873397175287880313164007463563367028444577615448869005042381404232158703118910015938466986846452503048186746608087541816164112041708219119420116212856623723271543772060773503911505574244897863616949621899599462830429166367803982516001217384594154023424641802067037390386116115461476739956888013689768849144542126445143082201921289143087736785538667484111409738201162718299351053094470745009419523613657565014720461507291794789895303672292852723156796193067836669513092692103546283356158823990256690597467116049946680826845699814507229643533185755839933884996711856298538368942093387498099511455137122659426594892535032301731783185175006546382671272283903560164279917564161540050710954709479301269808581742378598210154944561894782175748916512381053108485421760329015970695152472867725468686076970186386311637906376027661026263191795800084776469786041339586069747506510598824385331087899780494644217705826319435324986112796512053018588999665018603300208800714557512539969746627666441609599893900926058487957428772040775714160581393226170788018107748576418353096605140746693064546256964506141649121331881343124568482542450600132908907206210428058500712286779882113326134610610824324175076121963752181018806665158790331470524126819518642734423345060618031604027682650991507569724481694097381830703397001647368692539122942393412230006734673546687458249790692694846646463015273519377218024366936048235260075386070110994461794863914178074218548439943430709920939372136691433354143766689785783661899294248527286847609564359668232915610976508495143226695241232854274328282666)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [124841914806491533010471606805423810308217110571118426565883227181605039132731194497676743]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 456 s18 13312 (Replay.Compact.unpack 456 13312 27160452291899106637187793125848147771241555726057496325466558127910138867421210309617440474355358783928988897355303723927862402073201676313829973188907520847591159198964263123514646849721625452041138382262621284709920688264336852649232544837525289744502065661161435175969312462034965371907060681325148470757114858857862930886789539389860120671576496930454541111044837514117860417660533723429178888810144774183122651679080627762168292756929021261416210689702928802352589922939479016999744635937491184774477374464035684288861199756493653937476236733010246765992154773245574426290492091156100697073368893202528218188922570586918852953800372163255753224608731845276310245549024463108783896334724311246608162131348725386482553202415012525411292854937428211504015503027000511045790569436163951264388830209753310453955869875567396124130469615864848154845984404460461426167705075395917192928571019676181721505969338564675047438710539722554477640047413232948659532505554423992794463192370217633997968961478007611393232507374094979265032279336788000300975322798977915026472624946979715680852789862239907316267737812225194664936470013601417008214661944145203997475788261007411835821862297350385578130243342330560360641685966246456102198836021350281652841325601129229299945488560571618212416454562287405885126623275016939470001957130444797227034575164817586883447306021663792372241810870366616071476872309537955368211753716343725702643992297604249699309640895642609316891524188064942293017188245034009458595985331253567896111168336151739504180812855003510887325105391466915926074245934875557531586654920491652456090755961711006635049953428989553605618636770093967343830335441551502350329414499509185474955565510643844599045831369585494320132097729838663639331578031579105774080628257743908098060967676508458588163875457349215540412609171180886245146742647649986132055796599027224318213541053976338703636911449006933188567960075813578413529768272926439749220017920312620483161636072919983047700311262545600129324193886042265630640197571907542802397480542208513528130210477906701337387795371289406717896057443646471746221828745324724249318394843658733694505034029117410148544298078795311445139976193943521118642154385161278712426651859078825745477338974417368995246395982543804536565637995879380953919771351850495384835126955936663997918898822898352588644578995044614639750958116499750091083502192985622855738287690263179395954018755378652414673108898520753112002828468052804001397163566355098619399268379937353915379093726984530422624449237811160596255651348)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305702533362844684973684949292871784730446945197445462185480290888 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13767
  rw [show get s19 13767 = 3618503031305702533362844684973684949292871784730446945197445462185480290888 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305702533362844684973684949292871784730446945197445462185480290888)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305702533362844684973684949292871784730446945197445462185480290888 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305702533362844684973684949292871784730446945197445462185480290888 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=59 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b28,b29,b32,b49,b51,b61,b65,b76,b77,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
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
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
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
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b28 b29 b32 b49 b51 b61 b65 b76 b77 b86 b90 b102 b112 b113 b125
