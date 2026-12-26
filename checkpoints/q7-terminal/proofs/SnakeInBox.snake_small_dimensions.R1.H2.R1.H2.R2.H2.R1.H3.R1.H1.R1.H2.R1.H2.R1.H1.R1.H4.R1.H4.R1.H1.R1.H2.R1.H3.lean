import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 466329117457) (.fork (leaf 70926889590849) (leaf 85214231748627)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))))) :=
  ⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827)))) (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 107211444477955) (leaf 16404059292234702979))) (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 140200551768223))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 53328528777241))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 4522455) (leaf 87421576536091))) (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689)))) (.fork (.fork (leaf 787387293610796814962434359326) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (leaf 55794309) (.fork (leaf 53332555800657) (leaf 43219853397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)) (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 38118957065)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 57731273482311) (leaf 452503003883))) (.fork (leaf 52828443) (.fork (leaf 53328528793625) (leaf 467537224469))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨(monoC true 1 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287332377) (leaf 70926621089857)) (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 44535523155985))) (.fork (leaf 4522401) (.fork (leaf 89618989211651) (leaf 4506029))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (leaf 88520954880137) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 40133852209159))) (.fork (leaf 67626072629275) (.fork (leaf 107213323526147) (leaf 102815008776219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (.fork (leaf 72020360486915) (leaf 97318390046765)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 435992208065) (leaf 53330676293657))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 96214717030447) (leaf 70927023808577))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 70925010280529)) (.fork (leaf 43756789853) (.fork (leaf 53926305) (leaf 4538779)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (leaf 137996964618299) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))) (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 70926889525313) (leaf 85216110829595))) (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 44535523156041))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424097) (leaf 4440533)) (.fork (leaf 69827243728991) (.fork (leaf 55614063) (leaf 53565813)))) (.fork (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))) (.fork (.fork (leaf 58384665) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 623) (leaf 53205321))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩,⟨⟨(endC h 11 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 16516610251866202171)) (.fork (leaf 461496689413) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (leaf 444985893593) (.fork (leaf 4489679) (leaf 44535388905489))) (.fork (leaf 58203051) (.fork (leaf 4276505) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981))) (.fork (leaf 57662313) (.fork (leaf 575) (leaf 4530727)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (leaf 48051224604) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 10 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (.fork (leaf 70926889607261) (leaf 117111747322053)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 53332689936415) (leaf 4972718))) (.fork (leaf 53008689) (.fork (leaf 53330676293663) (leaf 57105189))))) :=
  ⟨⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 2 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526426865689) (leaf 35737416622125)) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 56187573) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 124805644050563) (leaf 58022805))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 8 (by decide)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53823291506)) (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4374813))) (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 123709085556881))) (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 52212482138)))) (.fork (.fork (leaf 95117218521101) (.fork (leaf 631) (leaf 437334549187))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 70927023611969))) (.fork (leaf 85214097530891) (.fork (leaf 458543538941) (leaf 655))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 473577759523))) (.fork (leaf 4538827) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 123709085196433))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4506001) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (leaf 458812007165) (.fork (leaf 871577492225609516479488393248) (leaf 665))))) :=
  ⟨⟨⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 4391263) (.fork (leaf 635) (leaf 35737953558581))) (.fork (leaf 437603017411) (.fork (leaf 68727329169461) (leaf 57449295))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 4 8 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622493385) (leaf 80823433846787)) (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 138004481663099))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4424165) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 615) (.fork (leaf 35736342732817) (leaf 122606352326811))) (.fork (leaf 66526426767385) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 57645927)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 4497955) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) :=
  ⟨⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54876693) (.fork (leaf 137997233119347) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 55253571) (leaf 134702322458677)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 57088803) (leaf 123710025179351))) (.fork (leaf 70926620958785) (.fork (leaf 16408510665058967587) (leaf 56171187))))) :=
  ⟨⟨⟨(monoC true 12 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 69827243532351))) (.fork (leaf 639) (.fork (leaf 35737953542169) (leaf 140202833862815))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (leaf 72022507970563) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122608365592731) (leaf 4456879)) (.fork (leaf 16228362279233740827) (.fork (leaf 461765157637) (leaf 124802288115811)))) (.fork (.fork (leaf 4358463) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 58383297) (leaf 85214231765019))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 55958169) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 1030033819615609697566438064160))) (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 52231030431771))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (leaf 4596271) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (.fork (leaf 70926889394241) (leaf 85218258313243)))) (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 69827243728959)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 67626341195803))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (leaf 139104127393965) (.fork (leaf 87421577486363) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 72018749874179))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407803) (leaf 4268551)) (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 57269049) (leaf 35737416605713))) (.fork (leaf 119311441764553) (.fork (leaf 16512106102483017787) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))))) :=
  ⟨⟨⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 55024167)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 4571563) (leaf 140204578398331))) (.fork (leaf 125907840344261) (.fork (leaf 452771472107) (leaf 69825498701855))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 467805692693) (leaf 8246941245443))) (.fork (leaf 26941189365777) (.fork (leaf 4456919) (leaf 62129722466349)))) (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 681))) (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 4522493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (.fork (leaf 4424141) (leaf 69827109511255)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 68725987057741) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 102814740209691) (leaf 56711925))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 53401953))) (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 140200551833775))))) :=
  ⟨⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 54483429) (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 66526963769431) (leaf 70926889590897))) (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (leaf 442032743119) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 4424081) (.fork (leaf 139105066262651) (leaf 58384765))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 7 14 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470624609051) (leaf 13745036271623)) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 16512158879041937563)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 792339658304644129070137147424))) (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 58384657))))) :=
  ⟨⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293)))) (.fork (.fork (leaf 41743278143) (.fork (leaf 53188935) (leaf 57252663))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 16512123694669062235) (leaf 56335047))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 4260121)))) (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))) (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 472235418401))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 4407707)))) (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 38 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 48933972287513))) (.fork (leaf 70926084087873) (.fork (leaf 16404006515675783203) (leaf 48933703852041))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 66524816023605) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4342045)) (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 4292929) (leaf 127008962797667))) (.fork (leaf 54712833) (.fork (leaf 132506252353741) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407))) (.fork (leaf 42280214599) (.fork (leaf 53385567) (leaf 53332555735117)))) (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 124801482776643))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 70927023743041)) (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 43891023967) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 4506059) (leaf 466060649233))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨(monoC true 28 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (leaf 58384753) (.fork (leaf 139105067032699) (leaf 4358523)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 52642485))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 55 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342749209) (leaf 57072417)) (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 85216110796819)))) (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 35738356146207))) (.fork (leaf 443375084243) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 3 (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (leaf 5218508) (.fork (leaf 1138976170440675999679115264076) (leaf 67626072694811)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 4243741) (leaf 87421577420827))) (.fork (leaf 4538849) (.fork (leaf 123709085556937) (leaf 72019286745091))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555237) (leaf 625)) (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 53332287299657)))) (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 985462537371051437238592258062))) (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 58219437))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 649))) (.fork (leaf 85221748859011) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 112706183602251))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 133606435217507))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (.fork (leaf 58384737) (leaf 72018481422339)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (leaf 35736342732825) (.fork (leaf 88521357615247) (leaf 12644987756547))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 4473303))) (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 113810124972175)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 4555261) (leaf 643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 633) (leaf 437468783299)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 53332287348761) (leaf 70926889590881))) (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 458677773053))))) :=
  ⟨⟨⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(limitC h true),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629))) (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 585)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943))) (.fork (leaf 47832447000599) (.fork (leaf 49259331630) (leaf 4456849))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 5 (by decide)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 466329117457) (.fork (leaf 70926889590849) (leaf 85214231748627)))) (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827)))) (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 107211444477955) (leaf 16404059292234702979))) (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 140200551768223)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 53328528777241))))) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 4522455) (leaf 87421576536091))) (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689)))) (.fork (.fork (leaf 787387293610796814962434359326) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (leaf 55794309) (.fork (leaf 53332555800657) (leaf 43219853397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)) (.fork (leaf 4489677) (.fork (leaf 138005018599635) (leaf 38118957065)))) (.fork (.fork (leaf 4473219) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 57731273482311) (leaf 452503003883))) (.fork (leaf 52828443) (.fork (leaf 53328528793625) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 70926621089857)) (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 44535523155985))) (.fork (leaf 4522401) (.fork (leaf 89618989211651) (leaf 4506029))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (leaf 88520954880137) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 40133852209159))) (.fork (leaf 67626072629275) (.fork (leaf 107213323526147) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (.fork (leaf 72020360486915) (leaf 97318390046765)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (leaf 42334217805837) (.fork (leaf 435992208065) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (.fork (leaf 56367819) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 96214717030447) (leaf 70927023808577)))))) (.fork (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 70925010280529)) (.fork (leaf 43756789853) (.fork (leaf 53926305) (leaf 4538779)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (leaf 137996964618299) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 95111044505613) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))) (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 70926889525313) (leaf 85216110829595))) (.fork (leaf 15940131898786537499) (.fork (leaf 44964896879) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4440533)) (.fork (leaf 69827243728991) (.fork (leaf 55614063) (leaf 53565813)))) (.fork (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))) (.fork (.fork (leaf 58384665) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 623) (leaf 53205321)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 16516610251866202171)) (.fork (leaf 461496689413) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (leaf 444985893593) (.fork (leaf 4489679) (leaf 44535388905489))) (.fork (leaf 58203051) (.fork (leaf 4276505) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981))) (.fork (leaf 57662313) (.fork (leaf 575) (leaf 4530727)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (leaf 48051224604) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (.fork (leaf 70926889607261) (leaf 117111747322053)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 53332689936415) (leaf 4972718))) (.fork (leaf 53008689) (.fork (leaf 53330676293663) (leaf 57105189))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 35737416622125)) (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (leaf 56187573) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 124805644050563) (leaf 58022805)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53823291506)) (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4374813))) (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883))))) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 123709085556881))) (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 52212482138)))) (.fork (.fork (leaf 95117218521101) (.fork (leaf 631) (leaf 437334549187))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 70927023611969))) (.fork (leaf 85214097530891) (.fork (leaf 458543538941) (leaf 655))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 473577759523))) (.fork (leaf 4538827) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 123709085196433))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4506001) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (leaf 458812007165) (.fork (leaf 871577492225609516479488393248) (leaf 665))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 4391263) (.fork (leaf 635) (leaf 35737953558581))) (.fork (leaf 437603017411) (.fork (leaf 68727329169461) (leaf 57449295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 80823433846787)) (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679)))) (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 138004481663099))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4424165) (leaf 55401045))))) (.fork (.fork (.fork (leaf 615) (.fork (leaf 35736342732817) (leaf 122606352326811))) (.fork (leaf 66526426767385) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 5014110) (leaf 54303183))) (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 54494462076)))))) (.fork (.fork (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 57645927)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 4497955) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) (.fork (.fork (.fork (leaf 54876693) (.fork (leaf 137997233119347) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 55253571) (leaf 134702322458677)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 57088803) (leaf 123710025179351))) (.fork (leaf 70926620958785) (.fork (leaf 16408510665058967587) (leaf 56171187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 69827243532351))) (.fork (leaf 639) (.fork (leaf 35737953542169) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 123705863954577))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (leaf 72022507970563) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 4456879)) (.fork (leaf 16228362279233740827) (.fork (leaf 461765157637) (leaf 124802288115811)))) (.fork (.fork (leaf 4358463) (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 58383297) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 55958169) (leaf 653))) (.fork (leaf 67624193450011) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 1030033819615609697566438064160))) (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 52231030431771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (leaf 4596271) (.fork (leaf 4571537) (leaf 452368769771))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (.fork (leaf 70926889394241) (leaf 85218258313243)))) (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937)))))) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 69827243728959)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (leaf 139104127393965) (.fork (leaf 87421577486363) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 72018749874179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4268551)) (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 57269049) (leaf 35737416605713))) (.fork (leaf 119311441764553) (.fork (leaf 16512106102483017787) (leaf 56351433))))) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 55024167)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 4571563) (leaf 140204578398331))) (.fork (leaf 125907840344261) (.fork (leaf 452771472107) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 467805692693) (leaf 8246941245443))) (.fork (leaf 26941189365777) (.fork (leaf 4456919) (leaf 62129722466349)))) (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 681))) (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 4522493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (.fork (leaf 4424141) (leaf 69827109511255)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 68725987057741) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 102814740209691) (leaf 56711925))))) (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 53401953))) (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 140200551833775)))))) (.fork (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 54483429) (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 66526963769431) (leaf 70926889590897))) (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 55990941))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (leaf 442032743119) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 4424081) (.fork (leaf 139105066262651) (leaf 58384765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 470624609051) (leaf 13745036271623)) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 16512158879041937563)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 792339658304644129070137147424))) (.fork (leaf 4456929) (.fork (leaf 4505999) (leaf 58384657))))) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293)))) (.fork (.fork (leaf 41743278143) (.fork (leaf 53188935) (leaf 57252663))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 16512123694669062235) (leaf 56335047)))))) (.fork (.fork (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 4260121)))) (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))) (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 472235418401))))) (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 4407707)))) (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 48933972287513))) (.fork (leaf 70926084087873) (.fork (leaf 16404006515675783203) (leaf 48933703852041))))) (.fork (.fork (.fork (leaf 460154348287) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 53689057392)))) (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (leaf 66524816023605) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4342045)) (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 4292929) (leaf 127008962797667))) (.fork (leaf 54712833) (.fork (leaf 132506252353741) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407))) (.fork (leaf 42280214599) (.fork (leaf 53385567) (leaf 53332555735117)))) (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 124801482776643))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 70927023743041)) (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 43891023967) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 4506059) (leaf 466060649233))))) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (leaf 58384753) (.fork (leaf 139105067032699) (leaf 4358523)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 52642485)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 57072417)) (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 85216110796819)))) (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 35738356146207))) (.fork (leaf 443375084243) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (leaf 5218508) (.fork (leaf 1138976170440675999679115264076) (leaf 67626072694811)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 4243741) (leaf 87421577420827))) (.fork (leaf 4538849) (.fork (leaf 123709085556937) (leaf 72019286745091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555237) (leaf 625)) (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 53332287299657)))) (.fork (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 985462537371051437238592258062))) (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 58219437))))) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 649))) (.fork (leaf 85221748859011) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))) (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 112706183602251))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 133606435217507)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (.fork (leaf 58384737) (leaf 72018481422339)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (leaf 35736342732825) (.fork (leaf 88521357615247) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 4473303))) (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 113810124972175)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 4555261) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 633) (leaf 437468783299)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))))) (.fork (.fork (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 53332287348761) (leaf 70926889590881))) (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629))) (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 585)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943))) (.fork (leaf 47832447000599) (.fork (leaf 49259331630) (leaf 4456849)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,15575365796859949,534221407312892507806696536832839757,127596536662731886674,955101107435453978611800,3961659608259595000986059673690,958347734392426859696219,14383355602767973,127596536630518583405,8451416384296620163173814384,2520761214370643857659362973193361171401255171199112,38133178422389894449331625460338828,8451416384296690531917992078,4586521565243456971681755225444324577454,534221862874826964826637699710554294,126803903128046244032,8212023098997335974059544777,3822993396831870252159535780042,36775956683,38386766028,38923702477,41071448270,43219194063,49125494992,51273240785,51810177234,53420986579,53957923028,54494859477,55568732374,56105668823,56642605272,57179541721,58253414618,59327287515,59864223964,60401160413,62548906206,64159715551,64696652000,66844397793,68992143586,170744811747,968393193505261845844196,971639856491031745892581,1901354979558,1907260625127,69233787912823995730330083496187,127989809984170758397,70363060031578063471875343061255,15624128417435927,15575371702440216,1038482444534174224814363,8507328170868614942659023158,125935917858995441985,4647530085390916138509706900419436974435,303476245283290184458277224,955101557795416715661673,535943936503463602277570936607707504,35977850630873488849076213317991452792426875,1761687081340,65232436786385990002377797505409,146312696194,170726461827,305741993610885359085577106872766697860,150605435269,145238757768,124298760585,146312434058,37322139533397152902651340084777358,11285402223239670384301947193794464793963794834,955102134256169019085203,162678575508,54766539157,265865153430275551564107400766810493334,1742373333691410145766646057126061950341529,149533659546,121467850038112489883,534159391468684467396445190305714590,118260847290719539616,121467608145554379174,117432083801528930741,4377205961605675264886958593551009681867,4586566354429101257452281882572462297579,252573684006177816238196290913606439404,546983182625080778814998620563149304,8153984033592630577723019771,1044975734498907775701502,15575749368877567]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 137947582423888621158144806752581042247249451847702910046289261665227553665512996022352324715059507204744312471722626929899783802300273378079790203272427877393526714939093476106604387029706571925581242784628649289013397632223397758974338624946907634536147852707080320348342248381733170902261662321643314276308073369487182753362302777179276813903242059127561754051139718567364925240667352678553263517569888871163516633987456979342978314024227890381620230531579049386811791786560693653907769521740172344872138462830871695016078461137290018677992513240335810577714589480171234130740227659758438861887339261935648613484138224552327238110111735978384627459925734604357089459881568709199285512626069761760236225250857448599542244916179356172962259896067022165020415253786200400004905036013340676816350257111600950577141427324077433095246821380290110851683975825261297169615379559801222369490606136203834895673059027735021021103953318004769905342094924415788174157920144784212631387961053358035448385411222892285479459303248431126958523734869678925196365600271048658659610039001074152667131614220892459383662691624687543285235612026854014192201856293912103443664140962351598264717958171686778636868375456059106542795910116171259614636848480801260661325023323963671295712679045700415033754102612791020592427033604272775603400776619616648659755531251398595463663704114447799738604187685902630720462853920147649017351619082783636661076447816771132978823572823128406057072953718282491378346384696573389266101899672872543348344275016488035029343722234962550822805348290697533987447728007124803952500770874382506571439420943571875234756827395783023885582581297753191023186976022136188213607469012283363398419025695957914615615571281112880825913569618814647386898575082436468542047981076937866268241020224189413876394749320627722557994287788788895267202468026685992361912490937041461377154122732961276401268967881855128765150789709525461162007812752278085840594086882013373439876684352993076284453810415520292740539217669628161341529465352444726690583135694200930934094551316741592292269632752102750050075873196099850179368165739815106236271855426432779032147239155321217363365899279444857764690964037647963776920566590591788595830188556731476800287337737967316473611866591065041162947565465513432722025612280637401476550833386296210304695522624144572312364342176846605727812120641627188283936556404294792155001318952148867177496222495888587745130691795465313803843794690098761705191789443100764887369037677008632375789394034968243808037492756421066143024665628955210140248509255629209473487139834150276624383409848225956437761348233352905483690681978401254288656226467833019987059116074547909482158470070233528978582181728761608657415379910898712440917813446318277658819366883651502317075642061097749277779322161633545267266227313827398699563206871205086914038649411433112088859385851987589657822464162102260943872518073048221884456052348185071893741137509732827775556710474881221788064955018491046743511894735163548104331137157688368063449479710532349873779803064674905463239248275021668440860103886015325493200371845536630242968287170936957334075502614977654202413632589510)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4646865466015383120349840967733432128021,106551312390378831843913,265865153430275555696232120871325012573,148461097566,1163422145273910660807002583675810985783782502979162277080473899653,1840079803014,15324652449206930,1797660381845,133426549400,15320253865824921,1798735696555,311057201673539447808240220712296157869,148997968566,1846523040440,121503641340619854523,1834710438588,306806014093868873628156406454549713856738529986,15223485031092939,14634074856264396,1786386158286,14682447462109904,337644682622688423273093138116352283345,121467801659600868050,15421421283807956,148459786970,123125328636371276507,15131114779874013,119089606531404501728,126764729727234609889,38682501290526603175637321275183071092642535,4721985020816235739213540194724495856363,147386503916,147924620013,70581075010332554258768285504241,567179788214572678761046820105851645,147386045182,4615343940339763719919879951103,15025548778312450,147386438433,14928779943711524,122296565148254540581,127161046494980150055,1051739115552189626389288,8398524109233535368553403177,8345329897430965788102202154,537896722543766716163323447144977195,126372767029025149740,8371927150906203168004215597,546821161032739108244619823184712494,305740289611161949215212099532488086320,38682441475266792854423040603865357403099962,4692738435204877347167925724912043529024,8451413137669663190292730699,125911339853,168668389893294801499050938833974037451705407354880082219870,121503834854666343266,126764681347112178531,123918058929422537573,124314230557874656102,8451413137669733559036908391,68800059097207241285036877648745,69235813985132034476676201386860,20402606960,1870148244337,15122317612913522,69235813985132070505473220350836,70581075010332608579074835452792,15623750214062971,14981562944295811,35536663516926800410117125085893508,120674974606304744326,69235813991036703948119510979467,65443336313468968690506807743374,14730843690865551,69235815202176403069772645077905,69235818830280045900932190638996,4498792517521652513444419078441591968671,14590089022247840,337644682622688421649509443652269511587,303082401606292808860307489078749959077,54762345382,129132827559,186099059372704534510309371665287582633,329669233399475295934678516137870136239,25962128096455789640779783696323505,46710264754,285804709538530755002259443106014761917,148457952190,14827588903343046,127596536656289436619,249914985150582943811691784691282252749,4377674729290290404002019519846198383573,546815377376875566947975494476338135,127596536630517535708,546977626750184466028324873293632478,1038482426519775446143969,69699441631523972782483849450474,7959590620239270255058326508,118657212436439765998,36997412994932236559293698757727217,1798197318642,1785849222131,1051739561584473791108084,37702355150994731937315185530250975979049983]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 600508650564310951550691909723734245247199289477534204970884381801144348151037603317812753086900442238489078976944012003994515542436911455709948857476653729230369667904125084939582685494697405948853038724976064050729690706591027741679959656557658518635007770741774598239723060512143740353161280209070169079708331885546701818817314580050035109980930292781626929018771209175623676020983277229871067757639700094138814576036546997576804090022883099349609466313836886596842584181651034579522538241456549460083300199631788537403081174031531567461629523927597920991065083990092753814359435829499109291864982188924017028856282801804480000048569430260415163243573714287686555655123902523814319577859003778107253676969008285587050158486385338271918854978910301752172960112631348654420308281471137102645963525300746421487494652408564023208600577031094660747378703906159011052514484500145231974164924429170305527548356017477053845510881730629540822846095154149471863065734489817053136358079473815660968092785160704359974646973500226885089286411010533059265713648751542279902809539685766287579362595325184554262907598330089022786491910477882156930171441924259833352680869654226810612647609358590480999489563971714796776965631825803804241156776860250347619377107449326077431338560314218382678997411865725343434918191355951919508683825397102945527407560325683228668225089073279808432146907658211766121807537219745200107891073501155152456714716585332434331629818519414444897213065598065767870139264266325008098716689565657755376499129709219685898506068021168580622141136754729190103464864476999694593625588807286313997661599181926104208518407732529703203431617866118336908128625081298558910590167846259808683615329905279034026804194997573464499552226652956199581194404759512273056422539363194258062508285025889081862106244896303617628205752384443590249319337470784570889653183989439163617137083075587806395587984064386275336554939201122030358784116892164720980638059097236745338479549926577374159821818206260746435061655262198779046361626411236522575508538051540517463827140967005851598074782800682039379704307781484633373197088200413080390028785625781854016102176977028646785282739756109438092886368672672871578078761826812423967702132993902638720663005709409235185978154913247700538309315292492139027412482568502987849278231890402257150623820322771502816383231439928178923818238857318028769685635159215353993240659259345920576902508996267179986312741013374345223506626807648986880079383524142889449255740341184363497143895279112229588477116681188901607841859052233670538551340051428521185749334032501228571336854728242876175020289754545837554788806463865361610599503705730572382535401574229191570617192524432084785599854558555753644844927120999145076174757386509221952663349093011225458136908164180492746708604170191433290817943330692254963601550317709399692656050334023000713535220862679494733882853517868653287789752090086832084748388595325050594630263048571074855364081870158777320766078093545887627585764374602525291046783143205541976279182913369197908056825973085847163693451583336633329959889962199780211659359337030967917499287200425710991087025021785530167591039329552997604794123284369061070633935120236344204444432610912525324780648)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [576495316749756603471949587488773127,37484250259842012524943799266415653,1845984662567,1845986104360,1857798706217,305742804907268296669350351100885472304,1031694024579704590013491,301819652241779611036573086726954787328304976963,536106819703285084814494500604974151,30506011840789485154589468643824714,7932994252207748413214790734,8451637450077511537241461842,2504638410930206115896554092240310257161306,536106582018797542021481719973123166,961890536075294134080611,546977953566354837368717446662427748,550709530694923200685221908374983789,128386078372599272564,550709530694924381276842625786287230,169212779005188827455496568657705710234080588062081547343020,165927108565572361743176272631495447344402011384119904277678,5358039045545741793034449818816,124314375698778887363,3169205088571114717585278276805,4586521565243390470135991539815485871309,305741993333568655955527711118776997070,166442027067306110298940161347053400486553968609068484498653,3961699507091521129016755229920,65462505040969630341123549533413,274454940333379726998607084,148459984112,123918058931033347320,1897366488086045331549637654945482211057703455635328479533871327352011637464864015,4912455596463784758257938601232,303472702211391326654403861,303467979844908465599124762,69235813991036703948121926898971,8451637449356935600889206044,38682441475266792854423040459743572257477917,30506536735829361033118351235912990,37970849813664483375029323816408352,36997363477330665144080504037938465,25962752096817538778953089885312291,25962742118342495460176383590798628,3961659608259324778411347678501,4912437462133768681051288769830,3307908780684086572792722691368,2693854246634682870958395888937,3644650234838908665829292250410,3486193907448872446047302980907,3644650234838872628229737813292,3723878398533908756916214699309,3367337155829698736967937299758,3486193907448908483642562450735,3486193907448908483642564023600,2773092081736095763897082582321,3486193907448908474844321944882,3723878398533908756920509666611,4516285765982939033117445461300,4516266421989107470946063881525,4753999269073784576075503768886,4753999269073820604872522732855,4635142517454610866992379991352,4635142516864261006841076127033,4635142517454556817199781778746,4120135278462438790265752261947,3961659608259595000986596676924,4120135278462438794664872777021,4575694797429831507103957062974,4575714140242945341170752361791,4575714142308998702820923479360,4753999269073820613668615755073,4753999269073820613670764811586,4912455596463820795851050587459,8451637450077511537240413511,1762224018762,1774036620619,1810011362636,1810548299085,1834173502798,1881960846671,1894310384976,44785719597174923942692205560665425,44461201043516497215909049540089170,44947978874004137306083783570953555,45435113311025921607346067968169300,4736716620114328340358944851130610750805,352258076017783333585737262795894166870,38803245693227757678421519636638503999542615,44217990394058842542234905365321049,528804429274476887153904025895802204,7883151592712914041070687583,346276550036751212157670131024632616289,43893293574614250444038526504080739,43893650181148394655126076870432101,45515886342906384077954306606962023,142549751144,43081085991640702926038158618203498,356910374003030539140900587506875372908,5437267208060006130627993769326,148459918703,148457887088,148458935665,148459853170,44867027501375695995801217406473588,45029286778204909359192795416761718,45029465118952888198867122942449016,140937827705,125539552712201344379,126332283006326478204,69235813992955435547764557419903,4540659061074092115039423811630672221569,4540659385592645773466222652380730725763,123125328637445150085,124314472455802131846,8615846824533484254498002311,118693294010553800072,119053577582696928650,123125280256248845708,301819652241782613457116206974009190088104285584,301819652241782937975669865400735973245198603668,4569902563759190751883505828081927558550,4542657041382540230140409335880746472856,4542657041382547483695327023655794906522,4569903050537021239523704089207015314844,4599146553222119876367786105658270651806,124710789224084608415,125539504332078912929,4586521565243464228630873813984763254180,308732703575593820312563752339672625246113994152,125503519518209742249,125539552713275217322,4601143073207005451210001295472451392941,4586521565253371375722615702271308928432,8424816474508384708024341939,127125013299914675637,127989761602974455222,118296880485785015736,119053577583770801594,119089610778836276668,120710959421247788477,536106255205041478798066194369844670,7991968198422224904444122560,4450268961212288568267574205531140756931,120711007801370219974,120674974607915554248,120711007802981029322,298741730137293544901424400766932388662967637453,8100778310805555430850565584,4453598765664926688139461970258468607442,358911356831211748473276594984435455443,362234426820674038155536112635136316885,367551338803813701647151340876257695191,368880566799598617520055147936538039769,304413576891686011279253352534727824860,3961699507091521096030601090526,32291636424574613711617968346076640,40080557174451183692190109838808546,25962752021863695240988312292726244,25962752021863695186934120842270182,25962752021862809743218582783792616,25962752021863695240988311486993898,25800473008111698387069222691640812,38782482959815115313539482408293870,25962603507745050052967617268782576,4912454387537766925862673225202,2967432401262328468139465179081774431311349,3021877579969678622293605116270857345144312,532374232413220909309776935421842937,19787154851044627027640975861104396559166751822288360959]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5026999510725572075953678954635633481846402888763984582953411480509127062978500908397725178997913889680471312107094446110538211479080581706223359371637912242403206084505616099707779764131874555394003860598336989731599532436076193367896485364822757485644812188334298415509853450210151657290129619200411732544874893209758340172079462480481773382376085435266329222421561766880446128865130744308926705897848091907381083505162338148628470647447945461945599361630028461796653943851788372448246242045931560342440330558926324056370764694270748385284624707507481759112839948678656055853837350648085851809225490341879764028956510998448383559178383374619707383790589835611373720529272455067095502450908139807857426876503074158201546250015519454847586821202309071619177748109975865500346731793335501127436878043552834270645574461689354264768025078970733494972040839428989444711776450988458465545242187966569071635688397661886482198285299558130392763781625419420098453912554937098214218498887134168395592120606167865351943360574571190872419234876695357779075391013441547030678950651644907744408234198755547934924003929855145877828476943541990114267031506235390795952181879833444090329732005794109834412314599741556491481856208380223645936900166915213871435704463171688973705327422351270909234191810639851537052718290494401623552646974586585850530106045366369029876289254491784273023426348908770885973958030344071449609958211456734194181893867414011667211332807248120144507260881458274280621399441060855419320990448413542015787655888717447676734033693700984355519207197274308156552837714481379472199165049940803305395485742879814760359884882479435583194568396040162180001100215020788326012551136748190386159102370881187982357243775554485934397556564921161736523418688910259445007063448208132854869032993562398869470693101451534516310916993669973906856555434731433914001840469090021995483994518327902619559892007437043963192845136515457997268056336991636415208293927656594523217426679806754981415580344188086650181913091740738970579939035053133047861423607568225177134293902310535775496361036445514878654397261150084864443447905802736164481203974938092772914181164877204139214396785135195258288946606169209182169318885875101026613932115501672741066209881579720298823118118796142741280706853738909524703972471466766241516418557369077717553196402580969960848561171051579099692876962020711940982028915014800352328591832834182173281870052154668086664531759116934304634393479356841263110122959050133266039604635221838301417256486435747914800522864642945889252535357920336147587070022145868934130388907425619487223673671435396570655288076115137699905397831826399581111488162495832715376112517821884287896257247783508424824878998814313661925633208802156379275998795316508602550590122055465567141578439524599371293512961537928793129881463045280153066816936238504979655008168377041632938924131248920347009092865820224995261872917442856642635385879682522822007841406447100927980664809023520294842807109069359495894661968561513816647291114985594641562426488679363935624325361691655654379691886411218913599143886334938927060459043239871420649981648692759873331795163571674472203843121435302201440900655079280007950658490024571643668301176932185325475651698607291241674346220373220198471352701573017802096098125826353518840495922349655901634241150363582184541599111171430805718928967320342901365710880086795012043813096154309848178934534329778856973508101556378572854485777293144057011484949257965044446553727233515973863918794677626240358153497177615793640256453353157590104906598458023266063479879038481703372001)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4393111670615706698093539061529038657028,7991961705168306560635377160,20051239430799757416204888411770572072635878151093851662,64551319513147405644548123235866,11245428567980757497883154739335336227280108387506107057950878176811,4660958333155991651464060905344822941230,2480469027766967314089891468659669113226186436220468,536106195780292816667783229658469953,1051738321682768973370953,311810407884748741370513237499567616751556400717,961889959614541830657614,306725816185460810574775086749194765570157680209,4601143073197098295116248301415473092178,8615847119681389467405227605,559878120757249813249022404762637912,300738741180654053410690347535959348660437882465,7965372125988961606546855522,29856974733472189069246165476152932,169678657649612057668437506153959404225901243201579156346472,36711272118320581806446543124420628863620720,7965365632212632336587396724,35977481770104668449321094406041303607514743,8534839054684247048303482494,7989543853420790799844021888,1051739150345100408493698,536331471165347983835383558224057988,547040583436076065819227706903074438,28558900526089675608296515823441543,572681550304903623136524536368699024,536106255202623627158832537973921425,35988370805846138451123387977271426370606738,70580908382810644895949970019989,11390232969025149342117628682345795279873160067334614944420552873628,4722649634814009722271933780220228703902,40242836246231324307301269732038303,40242687687381390667784776989447841,4586521565253371361702729918281860060838,536106195751268856071321699225802413,32535322462355480378041288624576174,212686864563100137711684613937781184175,4586521565401924166416975551269754967728,8425041082045989695397926577,69451851452853045021351550752436,1038482426519775445096119,169678657649613797132023460798484059767879658513767965234876,11502127278923063202962330371440378607707083664119350299811251328708,169747532567888794239018763135057429564841241870726171039429,44866938403547513268572036190738125,4601143073197098299838614784285118305998,367549959491002583521650454820613822159,529029348126754341461529853692057296,64571188210913269085731784070866,120674877847670691541,124710547331526498007,164308793274419321158922239264132828745550688959129515562718,308777484743723761585354457613269256992110712547,70581019603985004606715928286950,305741993452414526947213056143098517223,2504638410930206119524807686988434405168873,15239491553525693846747891081944657995539887812751109387213719669355560474280873531122,1041729107541934894618355,8533844848983537246489581301,25962752021862366913267822138201847,4736716620163874957330856627724289185529,1048517509358860717889274,2415424210763712664900197061250953437433021700609788,294817087559744044396636871868980779003093817088,576495772315336434556851234006439681,8507248038050211569595913988,165382180722250952782516611217998242064680360006034920412935,65252272841234244872074148288265,38803199172519208186006181361863183881869066,38803245693227757678421519348375142498998027,4736716620114357355759441416728324380436,51297048954965137991171360861042478556268677894869386635820285909811305494798767905,10680970119221223494068424540799121151941432596220371844109513932639072191767301547287223436678949,8507248038050141200851736359,3499194219104874054899119427514818548103508314327458160918212748178582819789628977048557358,764385595246623956203740462532802318689808481751685884808121389849166059323,70979993988803441683885584726323581292729504073879589331527605305190439158103941470187758229152118408931956557260548839237,71898097679443545259632134421550732333572344390569927874677912308823497889346767371492638675914541725003802317009318942549,37212347230356599942544404846900692026562434,4736716620441173526130781809301693175683,28481961863023376006146881891708578020532013997149641996647101887277393827932690882546137929624,1050798922408695842971139656750140559033825520124196638865457800743052373555714289905154106073428420096633702815686,562238000034767567955348177274035313492597831894913031895096485752086561394224136093682892869591086766025,1480962033854423930632692080680104357894091,11727283561687470700052705862573254942338942801975326175776984897501,37484279947431151083997409745246174,66797440565925106888756683446244,4646863663891627600460940204167673255910,1323520501884420503454987509290565923881464397120365460140955636,567245862637950685594807562069448694,4605853696284815916690212268228897286585262414120747867535288845900270224551602138206687080128659828043257852,2604335385862691171567819147226161896885205093619711]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2942090721395761620647678825881176234632511174221704441600784066785085975277213677360700052048757610831819693556032735654682514552248711472550516711920939635693871000425393366970143091825582961535662709107560899650861824487590702565235791721599899446747851766734782577937471127823107942216082387586921553543755653055097833729453477544212276736206165357872070028440910722842185163751884498186015393613186056242858230507885666400215737914125197191568590779038595732516475994370632221847354682850993442241587489949172510082657180223731036927416195363461271010380490712898476887103701560112817966646717744411621260356224426648178412740636274833729194806658067407805836006195796233415307898906581959334397787970722395275373622320150179202345675830978329030929168159874261017774913169177866279112977954115874816598407991283374799029939050642211395505305245921738453720638266461870109617080219440320586015000118443336854423903643027461990198108555024264265021414141988793146351650368510858332809336009367300881662398509564119166974847132773509828445040093994796712400551288494075906291303320636870493011810094500413726135112656572309320391855010049707179611185933372277160508933119242826220179642217924981380769797320700374430772924104687339455141976660132843254971964402746468300632920675185763160498900446804921746348366836007454923625274258743061059559751263717309003240307723054989932367232286933079972507945218275312510518289935531129465797107566036503750759692289460900195615491244483229438107878672384380132441053940309134634518967807539770001047823338270668101907154693271135244275645267082733874774632500051676049356941977484333688397170607429782460618105871500811331674559700441601297633555099999205353820084411731655737800069169802936399616875335570206218581040596809370342520271915447463829771552339438212705272288953717156136458806290017504157367711012734420042855992296397981658098739349893590785058790921918253876227325359655975334778507832164926611173955138092348932371704094187191430805217056768629555315629139886471600361857610174933552089972956623433862575104198341921766824350571315916438746978227132394898808632411045334908529743932603539332808124393512337010913489859422294262240060317872108589904627374248972966403915886411019753610060892910855525890605271434831260975086604975342677710892940725322642180496382871348942414507282305186779958441468231788796621952781837348720132102919933128257628210610289885366102284755885528519122265741372422255764133788689361464947212443384879706537394173104271316284001836965112149016312656820915102396184241749537319910281593407728524658834688775767896839092567340595786759450877101564978553385696176748943198123130252901535883175187659882118140987677375814998326854617490630709262246232488502857051898758155082497098867028518861286502258691391138761478586871290586767451048909970922460895283582939238205435954986629115248802369563439350840819543356547428926411248196790130694576379065901855937839832153608802301093227117228311079402177123992681915328448241722421481335174092030777147914248352505945685909272744023217801981330402528850187806707678848959906684)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [174235018351640168589523038835867598441484093300602265671681,4605853696284815916690212268228897286585262414120747867535288846569357920039287363202478338799240869109143583,304843548511081834755642163931322702134875953185,1372336369643885125311645585579606104562616688275410567450171428,28481961863023375995291262774236111204595632646877578057699792287803340168719661394932789254204,69909257002873137187027163322445,161562561265188049738157654942696022331434816122683608111267,129097012334850014525666162331413756658842671037055928085542728415097949595719062148949128548032928042576877733,4565832383102442811886097930409,4605853696284815916690212268228897286585262414120747867535288845900270224551602138206687080128659828043258136,3477185237557625711061005550551358708569176967849123966700773872145955994141594769428683052,37403011669403698552559447717484846,2604337348567827428574917052485071349235388896385330,317875807621280274473383282847491917785927817601,8524415509204698077293483107884346280269303310281969141619320743592433087212217911751974092307305611879138267733531028,8608144772372036345619576068097151459605097756231708215788710867076455245976649484301229408098936057615852352212933025,1050771029814756786242141405159936789116679632818480087432387595063400227867205610145544762412810976620922705910244,1354808666516445528244534307616977230412156781386852108008004073,4605853696284815916690212268228897286585262414120747867535288846257147487259858639220978282982163808025418218,10125714474249489057213367351519934819414088175,122296274870204635634,28204145664730654128794479172668533643760764363600134289243746109887890284657307106456985770495]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9556150057630300983223041643875826771416963473086330353746457149415481710726754049905671415498728916243303836415062233148185302584866721858204363126681155306879472916695079197688452387439199262624986303402772691388491509965954353647671300632174830443721295885203349695452534554317331359791882849888626696540884406228021148770182648495030241124601241247668023484716350331782982211494089210206422579906511431635754124029434734726259861139267087676836444448224302536366280014016454714505405999860876568689066171192005625686020059464435304362613756041331341118121099247455420316771303059849806476420079347051865397904074419908226258932876681362558211381420115643941384141817900962348846672671826694940566255166879171280842992296720237059585401489335401841920882685943571040527944185733830780885188258795486300349776044806430054627070291275231486078530656298656619077216174445693659754115019511229107743613036473025354370318514959885945105550607713864024456051030379822667689132959776317060157516030977431984488288568744702760193798361040403412593608128971029859384773732578280593349778435281276312789699062342802744907531400579801336326025199366855305562950376270117095366083265919597960719863694108673453805893048448545578892190539918812923026437784749575489452847912579616412413313590851047172723266041061577834532910763731666851839036074665028847178755728749213869671139458294339894208063808926469780953483750272255227174077839978748416657885232031620457983461161599204849567587883710680223521292802352021263774619943350504115771204116011552100530231442687798371687830313138627968916045219062720133309743905623072606387802140328845526063694405543080162408166581455800922222364159750097626754219650975289440755142299908885431568059461437714100754019333482518156068897764146620828050622872324206385931869356764064515169271565712341903321836000299575021056626195491147290991909245457845657837918872451199139453797996397800509083568137628991752517851231303578051167503146391230764246756775925186555189178376161549647115624706867533848477843674845892907269710467025510215472262283632149198982781189325666812259220332465047457497291339594160673613553805946411822737986806360150724691078964500177969646371157850529262379637231257697808880138286121959836442371199402493139056438909756147616234937363100032702953870505686835934454841425970956914714540793855224186464668377917990997038609618649728366519434317341267386007545429207291189706152669484330877591191103935387102172087740966551288202738194350617146342148036241067901250888881637773889859352311187627219796327578337958786396542625459833873494577512270609827283332882306260737656870848305149734615401358386271116900946702374052437674476328763421972048689474006672571682286468759344435316896120218574148650869912856667607137126842637047582667297970738305)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [562238000034767567955348177274035313303865040786224104923741314196810330145459245386410871444446440954618,1834172783355,8369173125208409307160058623,21268923138627950267276329494016416511377334763762227972,169752217435575359617532972573745760913107407673063134239502,93322268455587476032088550840777670808634853673335913467188685461101334,4736716620163874957330856627724289350432,4646878104967265400450282054610588900132,4736716620045032713559460121333972998954,329669314529093158654852810641228864301,69909253366503371418209307630383,562238000034767567955348177274035313479117858561337711997762978077900341142703849826670003011607429487425,305741993521735540893473452034923830085,25962752021862366913267822138006343,307071221517524085315119916800511417171,93322268455587476166799909087144537888758030784961559404803018975189851,4605853704487473414385677346236005412990726102460468731257861420887771053847189938644016356072608464042564469,309095714189227546534383674119370971887750809385663455808892883731532112326262867893915353088027607679133320155863952,71203956475700167281967203702262677335264523696484816848015636690499267695023721686138244423833354042486368814116329266123,2532112090637895158006066362260036458368928101043132078654795141957337806400239547385898701480503779434201176691745856495,96928815824068204197543611789463694590360428963296193706930502677957309844165914308048860926591745428883456589330937557580525033384447188433406679901784424684543]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20292467791750883242109227137046093905802007844023843720815188429710250928550239891346886815449671106542724623467475211405583853602327330407439632331966957622798323904818464508874593473536114302481634463010142338154674592850801856200597787667132056947328174010383277045960424117367565026729191656045234157246801601369518763125930680207534749962449259243520886077120483908762725943031518669910574168150343616643611049629024222338327102969192556202851910860859801224652524999367397635329861486900153805562582892148924819250571744353414077071863597552247340609842580205380646201619786529897350690262400757811857899538079870132648641063947940430325761889868817304165549821705624811028759774568040876977982632948544462831582403209162669388436373936951387082809597420856234379494551124064556531174745935570773632303855339353965844584949509590844202318884540143332976025918603986229940882844166145968361594404317342158792686143230755848969253681454072652259980383220978928870828414577331872227691892533629725206065123528084082549965899776653106300167944217779223935587511985312124552879479123221639448939099834801239101333336432275007384469187866721272531150805367632129689854445833147125740182990005073899288734172762945909767422346356423597942573973135874201523273953475864976850935788914666317666041445137904398808647446165461292435672725320156276295528256719675455849942659671781076690165142222678730501438179672819598598041787835195411136997151462514111392896695725814721913405434514586236956064759699953599963976282505077544560305100469021483089422044282451899598597385422036178573303992997389942820985297653786320101550781848260089584767613305669968472774996736340808142729498193725901742528291734723743930052271064251793605628706587294718587668780931249892146052524717654168145037161816080929743039176635835474248569632826920955194617014738427591570930939385383225721153990357596946116356523675083596254895642343417274607584673238922190180623605825647913875162185686843835031932385629028562089654051359593844100710230385652681085445925617791622785833323494158655390916428469177308941507022498671304761227425750541269716690298161846762688033391317868297234398881648721452430911956905543281676424195206497788316646063566180340050545190699113846134364139504385103251894968046837755950783560960723707716063697258076805836177915240830964658182040763654481508606952692107232142577950540049675544030440269896208893917922247609074454251536187365493423298872732729441118978089072856823425474083187488012139279334546530279462471542082050445470449710585752850615455377961763579886525424549681445000087805749700265697889484812912931505832082426738243084108282095350043188448703909004033060102676933353836713774509885203762089285349927673504424842697459015752487598904993928898225362922636483403806607935184326333205323451416619275900)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1390567451588365753895791450256361766553182641551878948558838956,68632568363619087885174338046146888831038212986599622183073760216760408802370324797729740898231754026,21268923138627950267276329494024885042862877121948163371,10750195229504924530900638385899874640948469048,317876188716927786628867845950215517285981265209,231054765738519843322332216131267359363730245625457043135803043741975682010504318254413192494161255,231054765738519843322332216131267359363328192349333484755527636329746451020757679559719380400053635,127023689585994155366621659813551002788558242435819678623597543565314925251148075324814193197587983975535713723,169752217435575761422953163506242406619523436755883136130503,19515472294023466657126766702359612324628188856976514505,766340221607808317678741907752102808027208518245129676,570911811031784087796875900380323279,38772093087678734081890180005097944737812372447506360087353228253248770550872274908094392581346581768398772528617168374814639814450653,177461643077158327941438493160407637681934918971094394902608382442009896638634755592337373769566275971537083160697516569484916428526418439230416068090,92606082653530126574837256713252080673994990545972743633903103]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1174914629104574849440421071242226027681570688470966340954961136716152751236303439091521962418487132194834537124126827611952057825643333495278930003946634697754694008093524979873838757305498483943685466619478015242909043977877028898857872338927682991789430370972018396715189760351265862245478058923929946756925844134961101136654800224919919526416035324461062603163418025883025654058794532121163764217882061439674410703798904354099591062210893867970833628720325514956942437288508876014237274268593824909220834670232971260162390070082734578617656645493190363419381013084065848621190025402533162714358908844604968618885195143002967561132469613535094267478474189556845375454820517636845127227504832647582972469970181284395844036643783262594805795415353518863837206031561114437314669157709809288108083595618214991570962776009212834108234982128635473541262169698049505830929866629573110215975878529089356364814434042846973568436567953793279814008267396356803311497292840267236883057583241623442111182178208428415754037846913589837183837925468538615281703263654592879435933018603028288783306957177240132121632880507422455944213468315346330692374694236834144577089441254855038503539503391438920497892061616855593569498973599822732950172589941556262620151756928300498095094166510865576318218494085414915335690118836805817331654008857331635539320051797453661500200800669143360016530413359407091550158466570699076026824494654989060610797740037742520947543649488653152058753111182049078383411077908448113504593828293233434747422246597939722683559405006627013273048582835422709826294182331707047766122863812774620304834353119978920904154398374127288110849817856765896668876006119066441361112173513293676208414689794144237765124447343917709171523657339381592979393739689055634343273947556502758768983400451044791880852099617084063017882018329857140576665148897097622101752494702249939939054324196357816410429469716487271386647354777047141735763059315933671670178762149670540416872307551000026344245272094682624151435295790112357995369394808618477481089550285594510507494712896139639369156768508982386875358340710228481646025888712318605481315956069916640127999716205898006174230951099392701973106275952012774426737619712448949980100335785136483649125303193638249380616763291391517208334837795286176886280110667717635143779982178153909398379347188494847145473016705797393342751076343071316790415762363477086316599077291324618277744122996535061830561782978200387184619341757323543713479283298458150215579905695191485989037042700791551075290543654314481927609312610079756119735807511498516334073631613835128018834367226023497732503042727859070479136878596078555335637163952685732374134337326291207780695342093169844951904727610114819193972664286136887856983823773308679404084490351643816564040669570002112847768235158536935612431890928815298650933587901)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38803245692984348953718776664379711219474027,4736724327756878534389210805982197096060,8377999067824595689108195010120562930212553197098769469737373838393734908055134055227178447118060,69691377136631531492494957649645,175401517386083552689561918865833988542398756396783,7879799745257247265131699954,7880733741073656192465739507,65442650848543003074790019931895,1048517509090578805071608,311810386090721330184174050541118525898697514750,291119349386708020956235820473979608832,749588251079104786551686926004322189505699322156397896134635198626605932300,368880566759980905943779345092555448078,32453885830527166342785341260570390,8589250751613568313783787292,8615833542823565050775150383,2967430405310508553880243159746167185710943,8451637450077722649916710786,69909260629505039908664060518276,11390232969025131387570058804367589641097262915991620019614029815688,171016477228976841759180617838366397257465014099861,7879800040531506121725288342,7879800040531506121725288343,38433064346607223394665960183425022976597914,362235156987419769615671374736182615963,300739714525800978816941963495115880513386160029,25962752021862662169265993644679072,4391782523769368449924198087377937342371,38433064346607223384994553680562180223672230,319035490404372013899692321789979369383,32454083905769155516305810110488490,1377623209902819603802937617893691905810351,50825570873217902228428568798736677046106248763074430834417597,578198365717096877491838188718497726,11502127278922895574570535066199272317871510437321119036655771164608,11577820488559671052509663648596910441100716287140263710369807179715,559878120757253355600389289494290384,20057225741506101453704816671243252056457525191206084572,1323520501884410638318935525695867940066493179000872602213392366,1319101422262698415061195129941929742909557120767969921916313583,1408487350974604749138216771328406912674854662297137773379952635,4601143073355558255924246928460346302460,570896480361783624690214555511234559]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1990080913578788116411611447003234710527967935601716550676644231718530445283565846400440024363559856893978228648663568295619919212071760798459607728056708147841516212284368740425384185528221144843119560491744401731209354259313561420096933061512162461056651895309756624461872981346346424200392645861390919716764189790511379951987067935100198032262838543797757320004367993664586428584860236395219443050520452144770615583645601654251139313367736515491645067305350598071224612335098203779774473206999254934890704477832809821274115809471506615107041122536937294140645598635881355399813198870100575122080947849775235452560388775891080688419574117748322018567784501530165381166722450902172974469258210139612628017479858221342781113557256475184507646938457926497967741383057664329428786253116174210051036441376981931452865952042368511803193802644676263258199699521297801547184462051168315559566457780861131524333370017358389193966658309831488985082203790009387853721384854338925493457400969475468634534450073524084698085813263206731506620397818551909284270643478612834755512475111438428726349876411712458382831829181264520951129559333345326095109421419820003859209870653743161012255804296427627767409816591644155412401666749213265656716146000818493005869269230427133450096224649442015361217374840891244877146701671517393931120107031039031725893625940451576204641018162929815970405310706177198753935578710731346292415742315601229257825194817355652526665832741776243330302076985180459727785822969905723334486184316332804149169981540594221988537062469037119291814461504593724623681082445962156667365909348791601202964107166185131260020838484384631087935305505227456517848241631832660406353966280543211603902293804505263431219503979520004304869776065081388192369980909890193716616032884789868944712901617404772204751546461383670061093704753408171967088466639002198875651171228432970175653586472466421875557292957243154707028059442519061233212007057795635516293647496219875197075241944990834199108489471221164738107996239791975465838527807062784389873580913968683035532149451854437336261612146590371361699753387633582743478162037859448647490908756914034328018515111658024189180756479447717537634796265703457448556380004208389560707978901600278103704152300583688602525234575628596595906582962311069552963997562897980570562201342903814598248133864197175073525901417666577064356521794462484854736217419568328426768687118013583424998939671532497188714507863810065680235569226325656763118578079721074002383608185743801161259283963876743697837765590395516381627217930329919367383297751152642355370259269251254970592235432720542501399392245891671926971640913895314543197347044930282222233013558056858223239234167717947769416652648281438302803040838631945040787880480882795699552424945364810994245432208129295683314700354523172501867117974420892596229151976960761166611277967230158581308289110818386421778466734247695068085915401344556245883487745873211318556558801381673929263208942022263220151942320142767268596281586369654217030298854697936363193680)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962752060549764136457824438624266,4736724327756878534389499069343697641484,1327939581506125053829131917804183442750678311766391157466177562,89089556828844310800535456779826047468395876606737879288813018647994395,93939809865726150352854141633387851710474390493851186281300320900456476,1327939581506122861576675921449806137223429237233775282510471198,499381105309514847987153117003036105802373972281332182474693030203552270753824,93025709042249530206989533693617600224368619939783076559981376446767144,777064022445338164608810578063445799353391868091485266766411630665361629227,25962752089563983969351706162405421,3169280052007283877461758484527,762066621993574197008453699484695518622814505512523753484732885282144231485,35992595757355279197165471778961212500451391,1038482426398829167845442,536106215588545913548920349832355908,36711272116292281423747021041899271748689989,291119349386706811735268300665452077128,29856974733472189069246165207654473,32453885830527166577005508574847050,225848276956163825383104022371214703359748197063387739841542000767714582912702511473417251272630349,126764632968600559694,4536115777825355249546074103889,4393627330597469938162397496445734330450,4912455596463262281318677258324,3010980567886529650049082850984933853372502,28558900521253972311823613499908184,24621389435347596529836554104179475899935203418,92136368135488820409825533218536740046412969916752688217921130179895390,3432042894007368710081994375686859096318077666009897883853163690633020847239807055381504099,64551337650578510377358805016689,41524357311828503497881665786438613883130658471508303560895097418179846262,294816733640162257066179463830222065960216535164,294816733640162257066179463830222065960216535169,744813914163317817304232141148996299165516809618393395027876564405802082446,51141424388686806368749807393311351783578055672752198836290146201332989250553094289,64571149525287041417598193475737,729932077483440037649852937253462402404030744128485320206439656480921723036,35977523641029924589416978703783980343337118,35988370805683869270773860276774662429581480,1041729053478947349438640,68633102543734183337377817608640779837456108563654676707222202225993640107548778689886194864656326836,19784816082781873847389791696186270850768188240023363766,29031961576633583504251859226918724924548333790689370304180589788392048434843255450448599032005,543308610158230141686536649725550791,362235156947802058039395571892200022217,2967424424514961720572660952206643135914186,44136910331282511389182649236365515,543245663383109015148061970426601676,1856107287260203310949860638232065788283310336503428101534878060555763704181642783690385930675399270605,15156421302885585082289860431801048022157583474804274550471659306432194880240060540793046457599318059753678,1868684779922844099856283424171131924716134036745259956789114971683223867259436362989127390054064431311,68632568481767174512574532858968133091847699820881429776446791749030075112380216203181842840630173904,15156421302885601378577671107689738169723090749829562962218808812328161557608640508129190745479859574776017,9926824248004596990060417882142884424077108380355879049140748128068999891415073449055904613517872191703720146,124546711080724577760905046868688878971475872987214763861289589241980344462294155866212938057991589044900962515,68633102490769755982971950005734725792067835913769257609105338641585474609474616673191386565293744340,230320499813122982440643667872001234675227959895805740737964782025934384205961060752396868028309726,1886785634691285446360788029143002393364326576220576795507539827110697641036912673384768371799546241255,536106255202627170681089146604331242,230320499820582830986790467504331968397430272497312582999924997787541343859358453207584868661305579,249905005610832218566351839765571739885,37971087498152025915750356237787375,4605853692456860129564123280199228934267560131651165086336217643133306866433116764878116076011526250452590838,8377999060861584675083801412618826588723217848440242638663890654756831194796933634349786321756408,4391782442619921782219608433753717842170,4333295112612308054594315580825606922491,212686864563100137416446630164515627261,2967424424514961720572661024264237173842174,4452120747922708850937690708215692992767,1948302061325807656733764654280685494264884466464448395282014625415977569139395121225429679903319630080,20048219235257634617911089311486462720759950474576240897,28754924683852093396519350613295049494645334089150802974094074687279852578075441658407656988931,8378052046674323950859611311689803822336089778020793924992204096392028424079625899314642398847300,27720473559135136586141923208961697981596428390029847437289684172953198917,65006904419115495274362685202758,8377999060861827545759654576820456831011790855358245373116811037038845796529277826948095704932726,38803245693227757678422257218138090881065335,38803245693227757678422256947869334532694392,993231483369484122346451060768854584815117707829516813780227978857816188505363934039107853346335285607900576326021,2341293569887230814198271566282382835655049,28558900526089675536214732529705356,25962752089563983807204523095138750,68632568306578101658338380554041360817356207507411773837457945549095272714064659438179052799882535366,4679299414620114407380515411617023854071753159264533052322426127712633838076774294107601343115398595567788526,4824971663255732212799966805232319054253087237048440622258866524131815948034798010383160286226456044214018238686004316470708904447]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14207356955467182235093256335067409533517335450037360455619507209432600926609360227689210752116026496663692536788729976634535346804456874855260145643074580416585602970156266884713329854380446546194863048230765985988041682088181765180102057106071372873951767124646087848182621315545058079877440368013067085063265922774893083637623125119090120544779420528109665504048342205050061106515355682362595363170041386663857142114959049441673336158041181371049639834379868679541143772584635293411801316267525896716452070036502084027311220479174847891820559177546062690685195212273351788195579917786739241308563300696320515337142890928326362098338728975790642885695648487116435304476500880815427265454009890349630445487057526011406672568040558643779170584233152632359411930231869296676973929062368900417620983809085074640862373853240321982107621099513594693400397241257568399143852604249955798984703869323427452101959972823908043734018182834289691454098255911865336094074911691549521067877983732165322592275823595248150394008249805488426998046974837474998696434668599709578756241822666178856449436099705216981308243892888593279172482261827428981884301806634798448257036075601145796082688423740915934487085812555882273116490642166250724672265113284350692377256864176384119510754900675007514749147548819577755514865185728938186708452029870065207015588808017701501146633697605051613425152789429934701305052877847908314188919498922815037234213069700183781944269530439322091342268567127132893960954042902131491186862741024536978655936904111358435133956621247954196778881926660922477656129018857359317260829540336943390025717308606964992792721712140085630911768189555954527784930539636769465872797326349076704921587575511624993079788382025074093546511178753353904057110437620070255424773587362015920378987925387441732153139793666261028588501966645767899153020457344633788358099407620081509901559419140227183313750521561940177582957488322311110170296159757022872641261005347839864338734000744260772757929898334678914163790124497804732494200106831583193460986463790240645185992456856539644303635159603271359055131444421215263943220160983398344755416933126890517161821377074945957126372993048528248362877310649539621586438252383903857371610421713231623900945728007410561095721321507849298109460510894553033083151973640928328527355221534381355837322933520362132847517165483271818378652023985482386753788084963290360777414780917738588008163165025222165194915013324563707315278049660772034795818801761244131795003018671643056080370125256651318090756351061518355510312619641550992770178379965466428690580952428544271233553946144770786728097234403611743442606424649143831041788605216404231481475394732002753207235387178240700770559899837468559136254413936541119446922151514671742323577180201859881720003773963534886491084138977043613509649168245262302223815822425668460909599380174354592790709412156700189576859241061342684559846732806256142007878133642290204912503995893746037796275506639862273984036438234958708421090679826685034922250750730812183000060432128240878214834429356456441996467888558631416822688382775802944998198030568655416910117245025324727170018493592336118342926424630707516200313547829036715756021165034494666970509522775144813977819538)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1022704963484080160533463611236629198151111707956993453664285804146233422271035600873998885653,578212478047348017252301833633571606,8589247504806682855256204055,38313243082525698025324901408893797280097050,575683031775436857494040434391038128040638705190705023503717055995616174210255370965003218387142675899163,570911791224741243513593725497484065,15761153204293780285139549444109808982083816479425311260951256095038976794366888757008219461944709094679333,68632835492368880484341742421801446781452880200184037322688667791784725525453809098222906813674791720,121280923600505046737905688983390640503664850371759714200921606539410094428548870744977018856517637137401750320,1022712923448508539767593768231790035523922574133540479151919086057490417821399640159880848378,220541684163797450087446523852608382154334310685503163175088523533196569881161665371768932658160635,1307901938721227870138313407667088152637848952895977933022718272678918945064242879292560745468,1364938946058593480553829886942550741147290067918624148040530205260841621457616307065695871997,1389383377774607313589051235203463279079907688642615383048163890653094197054776347539896640510,1438272241206634979659493931725288354945142930090597853063431261437599348249096428488298177535]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 28493573405432575040905359412286307560118870403748132132382433387805235922168588666525612077843567904005902451237282039638973781061803355313915760079723744686370371348966555256000700780856369587896029974014847806991107462004505585536416649921073746253127240657009178413878459170315919330367173859026303678400347881488999665654371157414908511764655134326511594643677234985954643023832964365598488106390475765377597726117144613778824772868524866560167071463358038494826313665900657098025337607650607070929059080249474451650027802526888911011873055735825808810780064567186751121936256819983232182429941007569382611940025395136797738998469070276708331702959691035986280228881822584817915207925455598740217268883346177485835592140869455725077492332020816492016074959490746212689277574585360765844808741384871348156897222528284407054061936431379150198968184729889114625597498432625851967655655200302415333679350034667111963466555538325716521145312119635036191227316664737982844310438540320286154078620190128231056615181165825307800784614595534468968748407382813737109835543048579205602317973434641113419595713662934819133014490715013475436963758274058422100429761528550846693671304400937167562209490270387674823606189690053967182655265905288509480654942269938340238149375176950339056449219103806463349044657059657900520879072900285409377744105626455477930514929681808872392742234543306406248908377151653805835750366663185379538488211039114511318348361511103705510309645566555329129892833070062061201152294366149298726495474491564562458509767185072358641526337465116536844611834435140562862830685853878374300575672365767612822308505543663503535558360814972327151038376088186898220483611341457928474661801778483092163683600727565509697624537879093472142938380172220797873778919972655075857658743843273327974980768106838691947436069997482629085699368041698181581891623436944310664544198496605705485959621746742564622862428439433664312526929516071755024074954572997035250265811751395406981163153343725360687148893859885987101651142808203540703655175003626824191394378524129738946711612689716995303388138979152585155094358680258929214895986237250589299480727104531756188706110290274534538219788654794165935967091526804645846863550234583941606426207538354538557200880277189005485281839281537174098832249009933037272690381796725531821438737350098124208535500949285279317413840174258973811007306708113553320355201586558806846443042818277093341821002140281722470472386323075507093049738343162443687280250674357161709416303896989915344872113458306405005574163512190563003170105738423905048284288939437172820175163407827022912660210943339802683391921472355501928955203010358390180407012824618363189531070251296199126087547360813864569545397486924849674078129197454885588303753174739400998112898031258704798515318226599660013681319545161709)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [124841914487802753971275708267373242806244162446860114316104193406150616180713922819630456]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 377 s10 9216 (Replay.Compact.unpack 377 9216 250321119089947615335198161331585836420677171844401833384673366351902732888643831131372706544183024476483337858911147091492947046523898094968337473681088619207052453556347625141383697718003777816207594378920623555408999324823744716315630973218474430016561193589572692056475151805265000572571336860125592221887797413465097356353577661134060441801481412960579239698854427917097431108726787791677732863259121829672742568695945648223773946960151774776016211432740902653852308068706690816496276247716256208254060045813412554451936226840371310699243242609182646021040657754185577988741786497309860044063762438208824236107209384510518912360824234998314739908345266742505243326936738213948147775414116675608923171978622084802042974692350521841884248607162965856666434085690987598099191721670661747356246479960275428915131555649665400210090437329574845061562537689521098385367119155825984010396715356883084382076404694667987190675808776088499079287084042608709617146521369033502612994992850030663843677487089349397077139115867710923351807145594984804696061046226392057561471977325881232738991874586698215183703855846938138169133519125761526945725343196127225653021809624428212927621327446640592054941439811809574204973886445816014443240662700194745071892793992648201538442407869176935308692122932460999965288259284728488544118458266947580546698486552520777725434308050603551773535777813554255514860020404393472968149801878531411381117999533453243562731810431363724569202246335551309741094755010377880032666933423202832178956869960489451025105652697357019513079366698581400928281004871147018944864193698776489765606898475510726971257344156300976507225788523533938595929267007206610808511848369211404375970221726125075631235279170709593293532524581173894009628487124179449648125754558438600368497346473787451344012182466975772554219963937231539229508526267276204452122765651210182100154303494712933485021577128685220825587235842327389827964717745455046536560022162885462735770455262173300677357147075436682720088900460446947286435000812523124422870186588882175444872965024178670562463865369300525371592735591458339002995666818583007992817225103819480502287585874753059760121900141990284535585570002058993098170565053666145401515942574558558254619118176046250942508122179990003372974590949458588369686)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444194788976842197546991625464631823433792085189637756158600 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9592
  rw [show get s11 9592 = 3618503004345704444194788976842197546991625464631823433792085189637756158600 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444194788976842197546991625464631823433792085189637756158600)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b50 : f 50 = false)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444194788976842197546991625464631823433792085189637756158600 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444194788976842197546991625464631823433792085189637756158600 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=156 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b32,b49,b50,b51,b60,b61,b65,b77,b78,b84,b86,b90,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b32 b49 b50 b51 b60 b61 b65 b77 b78 b84 b86 b90 b113 b125
