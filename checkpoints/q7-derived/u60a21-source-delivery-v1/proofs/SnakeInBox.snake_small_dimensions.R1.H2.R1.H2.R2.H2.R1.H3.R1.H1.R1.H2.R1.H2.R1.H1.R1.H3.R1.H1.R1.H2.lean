import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124801482776643)) (leaf 122606352326811)) (.fork (leaf 53565813) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4358443)) (leaf 4399639)) (.fork (leaf 4325697) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 118209782145159)) (leaf 56171187)) (.fork (leaf 990414902064898750246514917392) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 56367819) (leaf 437468783299)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4473315) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 26)) (leaf 4497955)) (.fork (leaf 812149115309177476872504115208) (leaf 4235779))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4211031)) (leaf 599)) (.fork (leaf 16079734143533146123) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 62126769446957)) (leaf 120407194820635)) (.fork (leaf 113809185431687) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 657)) (leaf 57269049)) (.fork (leaf 121509793341517) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 441898509007)) (leaf 62129453998121)) (.fork (leaf 1044890912811712427400822308902) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 88521357615247)) (leaf 1109271653573455062324326301760)) (.fork (leaf 141303956250817) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4538849)) (leaf 639)) (.fork (leaf 53332689936415) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 4407775) (leaf 56515293)) (leaf 58384669)) (.fork (leaf 665) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 57072417)) (leaf 98416693764227)) (.fork (leaf 4571529) (leaf 16223910910703919227))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 464584073995)) (leaf 69823350956087)) (.fork (leaf 4424129) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4571575)) (leaf 436126442177)) (.fork (leaf 439213826761) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4407779)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 70927023743041)) (leaf 124801482793059)) (.fork (leaf 1129066605497276867736515969096) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 54139323) (leaf 4587987)) (leaf 53942691)) (.fork (leaf 1158785629363652716749034520660) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 97318390276241)) (leaf 107211175518211)) (.fork (leaf 95115071037453) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 99517815234611)) (leaf 125909315919971)) (.fork (leaf 4432411) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 85222151577731)) (leaf 58384717)) (.fork (leaf 4489679) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 54696447) (leaf 123705863938201)) (leaf 85218258313243)) (.fork (leaf 56628540153895) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 985462537371051437238592258062)) (leaf 58384685)) (.fork (leaf 693292364427837485998026178580) (leaf 4456897))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 585)) (leaf 124801348558915)) (.fork (leaf 132507057627309) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1109252612881106658073752371264)) (leaf 53778831)) (.fork (leaf 453979579121) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 53598585) (leaf 1010224360840251973481320742936)) (leaf 250)) (.fork (leaf 931005867408065628105368862776) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 625)) (leaf 53332555767885)) (.fork (leaf 4374789) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 7129)) (leaf 24740957888517)) (.fork (leaf 52883652708) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 35738356146207)) (leaf 4522397)) (.fork (leaf 99509896388629) (leaf 4374825))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 72020360585219)) (leaf 5218380)) (.fork (leaf 4424105) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 34636696870927)) (leaf 673482905652376172523805573128)) (.fork (leaf 136904298930329) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 442301211343) (leaf 123705863905425)) (.fork (leaf 4522421) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4456951)) (leaf 102814739554331)) (.fork (leaf 67626206978075) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 460020114175) (leaf 58384737)) (leaf 136905372803301)) (.fork (leaf 123709085556881) (leaf 138004481400955)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 438945358537)) (leaf 443509318355)) (.fork (leaf 1049843277800734667185862017064) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4587983) (leaf 1228113899115955198962762645616)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4276533) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 688339999733990172990103502854)) (leaf 54876693)) (.fork (leaf 673482905652448238364382035976) (leaf 43085619283))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 66524279119897)) (leaf 911196409186092209084383756336)) (.fork (leaf 655) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4424089)) (leaf 4588001)) (.fork (leaf 136905775308983) (leaf 39192829977))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4473333)) (leaf 4506089)) (.fork (leaf 123709622493385) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 78624276406403)) (leaf 457066963705)) (.fork (leaf 4243837) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4473303)) (leaf 55056939)) (.fork (leaf 16516663028424859803) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4358445)) (leaf 1138976170883411369896697167948)) (.fork (leaf 911196409186092210184164016208) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4571523) (leaf 54499815)) (leaf 56630151028807)) (.fork (leaf 473846227747) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70926621089889)) (leaf 139103322218701)) (.fork (leaf 136905641205941) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 737863646672391243276268879882)) (leaf 4473301)) (.fork (leaf 123709085196433) (leaf 137997233119339)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 827006209981051255601953849414)) (leaf 4342043)) (.fork (leaf 132503030833297) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 841863304062557166928214392852)) (leaf 85221614641283)) (.fork (leaf 56631493189671) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 55974555)) (leaf 99517413531813)) (.fork (leaf 56548065) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4506029) (leaf 4440501)) (leaf 4596271)) (.fork (leaf 437334549187) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4243741)) (leaf 69827243532351)) (.fork (leaf 50601672770) (leaf 4276553))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 62129856897071)) (leaf 54680061)) (.fork (leaf 48933703852101) (leaf 16404006515675783203))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 52642485)) (leaf 70926889607285)) (.fork (leaf 4473239) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 4465183)) (leaf 119309428007063)) (.fork (leaf 583) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 70927023808609)) (leaf 51944013910)) (.fork (leaf 1005271995260933923337441165334) (leaf 451160662759))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 56924943)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 451026428647)) (leaf 827006209981051255601953816590)) (.fork (leaf 92918464454791) (leaf 681))) (.fork (.fork (.fork (leaf 470893077275) (leaf 443777786579)) (leaf 4596271)) (.fork (leaf 747768376060085868192602570766) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 53328528744465)) (leaf 4325661)) (.fork (leaf 15940171481205268579) (leaf 44025258081))) (.fork (.fork (.fork (leaf 58384741) (leaf 136904835899561)) (leaf 110510650499207)) (.fork (leaf 35737953558581) (leaf 48934106505287))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 76424849481731)) (leaf 123710025179351)) (.fork (leaf 99515801968661) (leaf 58384695))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 62129454243913)) (leaf 4456945)) (.fork (leaf 140204713140347) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 46734412161093)) (leaf 114912858317001)) (.fork (leaf 16228415060087103611) (leaf 734096635537178628))) (.fork (.fork (leaf 66527500754985) (leaf 4538755)) (.fork (leaf 35736342732817) (leaf 16223858129850556443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54368727)) (leaf 141304358772929)) (.fork (leaf 88521357598865) (leaf 172))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 1247920940039705221737177874552)) (leaf 85214231765019)) (.fork (leaf 448207512287) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 5218508)) (leaf 45501833335)) (.fork (leaf 137997233119323) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 66528305913909)) (leaf 89620063739907)) (.fork (leaf 101716973494325) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 119311441764563)) (leaf 464718308107)) (.fork (leaf 1010214688548219814063071363096) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4292893) (leaf 66528037642313)) (leaf 91819355463811)) (.fork (leaf 458543538941) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 16084304263614980227)) (leaf 46843117578)) (.fork (leaf 1143928535577249675705230868558) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4571585) (leaf 980510172086854270676569718796)) (leaf 35737416605713)) (.fork (leaf 4342093) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 39058595863)) (leaf 136905372803303)) (.fork (leaf 72022507954179) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 141304358904033)) (leaf 129207851311203)) (.fork (leaf 18143888236565) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 123709085556937)) (leaf 114912455172233)) (.fork (leaf 53008689) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1105924)) (leaf 97318390243373)) (.fork (leaf 4440461) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66526963769429)) (leaf 134702322458677)) (.fork (leaf 55528894341157) (leaf 56711925))) (.fork (.fork (.fork (leaf 55450203) (leaf 47380054034)) (leaf 473980461859)) (.fork (leaf 46734143692805) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 85221748859011)) (leaf 822024830477183337389646970892)) (.fork (leaf 4588017) (leaf 470624609051))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 55089711)) (leaf 4555191)) (.fork (leaf 940910596906454227163330347068) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 16084238292916330507)) (leaf 4407759)) (.fork (leaf 130307497500845) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4522401) (leaf 125908377215173)) (leaf 134705544077493)) (.fork (leaf 95117218521101) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 119311307448473)) (leaf 61026049810447)) (.fork (leaf 70926889607261) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4374809) (leaf 51129505521691)) (leaf 792339655980340863884071403552)) (.fork (leaf 85214231748619) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 40266702889)) (leaf 140204578857083)) (.fork (leaf 58203051) (leaf 4555265))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53332555702301)) (leaf 15935627749403353115)) (.fork (leaf 1030033819615609698666218127392) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 53331750395921)) (leaf 1158785629363639204299945443412)) (.fork (leaf 66527500738601) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 109410601984131)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 102814740275227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 133605898084451)) (leaf 4506061)) (.fork (leaf 4571573) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 4506097) (leaf 4366867)) (leaf 95115071070253)) (.fork (leaf 58399683) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 92919001325703)) (leaf 136904298930377)) (.fork (leaf 35737416622125) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70926889590881)) (leaf 767577834835439091427274276886)) (.fork (leaf 455456154355) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4489633)) (leaf 4309253)) (.fork (leaf 34636696870935) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1158785629363652716749034913876)) (leaf 970605442699177659059233914888)) (.fork (leaf 130) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 56875785)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4374813) (leaf 463107498759))) (.fork (.fork (leaf 4588021) (leaf 68725718491165)) (.fork (leaf 767577834835439090877182820374) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 478275953455)) (leaf 16516627844052246619)) (.fork (leaf 107211712913411) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 138005018534011)) (leaf 101717107974313)) (.fork (leaf 58384693) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4489713)) (leaf 4538785)) (.fork (leaf 44) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4276569)) (leaf 139104127393965)) (.fork (leaf 91818818592899) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 65427989127267)) (leaf 137997233119347)) (.fork (leaf 70927023349823) (leaf 53746059))) (.fork (.fork (.fork (leaf 4227393) (leaf 4440525)) (leaf 53332287332425)) (.fork (leaf 112711552868493) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 673482905652448238364382052364)) (leaf 4276521)) (.fork (leaf 58022805) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4538769) (leaf 473711993635)) (leaf 56351433)) (.fork (leaf 1129071441495703231432567619656) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 51132727140421)) (leaf 645)) (.fork (leaf 4473317) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 812149115899509319876720754696)) (leaf 4456953)) (.fork (leaf 124801482776611) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 454113813233)) (leaf 123705863954577)) (.fork (leaf 4571549) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 123709085573321)) (leaf 4522389)) (.fork (leaf 1059748007188411278803332268172) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 56154801)) (leaf 35736342749201)) (.fork (leaf 57662313) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 137997098901595)) (leaf 455590388467)) (.fork (leaf 935920755438411884356153589818) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 577)) (leaf 138004616012003)) (.fork (leaf 4522497) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 44964896879) (leaf 4473257)) (leaf 69826975162423)) (.fork (leaf 55401045) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 43891023967)) (leaf 61026049777679)) (.fork (leaf 792339658304644129070137147440) (leaf 53002939))) (.fork (.fork (.fork (leaf 4538837) (leaf 53025075)) (leaf 56892171)) (.fork (leaf 68727597867061) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 14844950634499)) (leaf 62129454227497)) (.fork (leaf 55269957) (leaf 56498907))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 132507057823917)) (leaf 132505178595473)) (.fork (leaf 101716973658265) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 911196409186092210183895384112)) (leaf 57731273482279)) (.fork (leaf 4522423) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4506057)) (leaf 136901614280857)) (.fork (leaf 56908557) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 15971647750865510403)) (leaf 4210999)) (.fork (leaf 31339638497305) (leaf 4456873))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489665)) (leaf 4325657)) (.fork (leaf 732911281978543928618877485064) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1049828770395719859609753681960)) (leaf 68725718556749)) (.fork (leaf 53330676293661) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 58039191)) (leaf 4555235)) (.fork (leaf 85214097530891) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 67627817787491)) (leaf 16480616639220310139)) (.fork (leaf 138001260109979) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4571561) (leaf 106115288703129)) (leaf 35736342700049)) (.fork (leaf 970605443289509498214958530568) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522453)) (leaf 16408510665058967587)) (.fork (leaf 48051224604) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 633)) (leaf 106114751766697)) (.fork (leaf 4555201) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 990414902064898750246649167888)) (leaf 62128917192777)) (.fork (leaf 464449839883) (leaf 4456929))) (.fork (.fork (leaf 17043571204103) (leaf 1109271653573446052925511303232)) (.fork (leaf 4309361) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1188499817268455151218130681952)) (leaf 66526426767385)) (.fork (leaf 4424177) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 137996964618331)) (leaf 70927023743073)) (.fork (leaf 129207986053219) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 55630449)) (leaf 138001394393243)) (.fork (leaf 54909465) (leaf 42414448713))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 112713163448397)) (leaf 136903762026697)) (.fork (leaf 4506001) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 139105067032699)) (leaf 4587977)) (.fork (leaf 4473321) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 693292363247137775041065943048)) (leaf 123709890928845)) (.fork (leaf 132506789388457) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4292891)) (leaf 45631544647683)) (.fork (leaf 443643552467) (leaf 4440565))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 33538661785629)) (leaf 141304224751809)) (.fork (leaf 68727329169461) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 1238016210762704572061983604852)) (leaf 54494462076)) (.fork (leaf 58384665) (leaf 467805692693))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53332287234073)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4227369)) (leaf 35737953542169)) (.fork (leaf 4972718) (leaf 133))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4260113)) (leaf 72018749874179)) (.fork (leaf 35738356211759) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4243717)) (leaf 55253571)) (.fork (leaf 53795217) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 4588005) (leaf 29139004465157)) (leaf 53331750412365)) (.fork (leaf 48856629288) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 649)) (leaf 53330676293649)) (.fork (leaf 69827109511271) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4456849)) (leaf 55827081)) (.fork (leaf 138004481663099) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 85214097530899)) (leaf 5014110)) (.fork (leaf 16480603444543774819) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 48934106112023)) (leaf 56628003282983)) (.fork (leaf 52212482138) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1267728283084220674327277469824)) (leaf 4555181)) (.fork (leaf 4522451) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 89619258433539)) (leaf 46440415236)) (.fork (leaf 70926889525345) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 55237185)) (leaf 98)) (.fork (leaf 44535388905489) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4260137) (leaf 57629541)) (leaf 67627280851043)) (.fork (leaf 4211023) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 445120127705)) (leaf 72022507970563)) (.fork (leaf 127007083520135) (leaf 4243813))) (.fork (.fork (.fork (leaf 40132468775) (leaf 138003542139035)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 16476112489837125755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 881482221023039860632889884708)) (leaf 29140078370853)) (.fork (leaf 42334217707533) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 106115557138605)) (leaf 139105067163771)) (.fork (leaf 62127843385361) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 767577834835439091427274276902)) (leaf 4456961)) (.fork (leaf 66526426865689) (leaf 55990941))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 53332287348761)) (leaf 41877512257)) (.fork (leaf 131407143526567) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 62127843434573)) (leaf 57088803)) (.fork (leaf 4530727) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 57285435) (leaf 34637770743847)) (leaf 31339772813337)) (.fork (leaf 58384761) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 112706183602251)) (leaf 124802288115811)) (.fork (leaf 4432411) (leaf 102814874558491))) (.fork (.fork (leaf 131406606491791) (leaf 472369652513)) (.fork (leaf 615) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 127004935774343)) (leaf 68726792233005)) (.fork (leaf 123709622493337) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 673) (leaf 72018481422339)) (leaf 55958169)) (.fork (leaf 137997098901619) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1138976170440675999679115264076)) (leaf 70926621139049)) (.fork (leaf 58384725) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 57432909)) (leaf 16476099295160590435)) (.fork (leaf 138003407855771) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 124807791796355)) (leaf 132505178546321)) (.fork (leaf 42686259806) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 53762445)) (leaf 112707257376845)) (.fork (leaf 67623924883483) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 461630923525)) (leaf 448073278175)) (.fork (leaf 124805644050563) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4506083) (leaf 1030033818471898054197563752480)) (leaf 123709622067353)) (.fork (leaf 80823433846787) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 708149458509379421723259224078)) (leaf 4456887)) (.fork (leaf 51407077454) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42817151055) (leaf 86322064891931)) (leaf 137996964552795)) (.fork (leaf 4538777) (leaf 16512123694669062235)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4555237)) (leaf 4530727)) (.fork (leaf 112707257344069) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 732911281978543932467369508872)) (leaf 4506085)) (.fork (leaf 72022508199939) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 136904835670185)) (leaf 52822711)) (.fork (leaf 106113677861009) (leaf 4358465))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 132506252353737)) (leaf 57731273269289)) (.fork (leaf 55073325) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 123708011454617)) (leaf 16228362279233740827)) (.fork (leaf 53332555767837) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4555257)) (leaf 440690401997)) (.fork (leaf 4424165) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 101717107974297)) (leaf 58186665)) (.fork (leaf 7194383321030331514884) (leaf 5021748))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 5021876)) (leaf 52231030431771)) (.fork (leaf 121509793800269) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 87421577420827)) (leaf 693292364427837485998026178568)) (.fork (leaf 99516339658901) (leaf 4571545))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 16408563441617887363)) (leaf 732911280207620468745741565960)) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 35736342749209)) (leaf 124808194449539)) (.fork (leaf 457201197817) (leaf 4440451))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 18144022454287)) (leaf 56138415)) (.fork (leaf 101716972740661) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4342041)) (leaf 629)) (.fork (leaf 641) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4407791) (leaf 47832447000599)) (leaf 70927023808625)) (.fork (leaf 54532587) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4473337)) (leaf 57645927)) (.fork (leaf 53205321) (leaf 54172095))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 124806046703747)) (leaf 61029942616163)) (.fork (leaf 70927023611969) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 130306155323469)) (leaf 136904835801289)) (.fork (leaf 56187573) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 122) (leaf 458677773053)) (leaf 435857973953)) (.fork (leaf 123710025162959) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4489645)) (leaf 67627146567723)) (.fork (leaf 64328477483107) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 118207768879239)) (leaf 470758843163)) (.fork (leaf 95111849844781) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 133606435217507)) (leaf 931005867666333555936184696888)) (.fork (leaf 120406926319643) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 55614063) (leaf 52228882915351)) (.fork (leaf 114912724033613) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 931005867666333557035696324664)) (leaf 35737416605737)) (.fork (leaf 57465681) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 1049843277800703140339202981928)) (leaf 15971660945005240323)) (.fork (leaf 4358441) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 970595771292620742025836265480)) (leaf 69823350956063)) (.fork (leaf 1247920940039705221736103870584) (leaf 53401953))) (.fork (.fork (.fork (leaf 54352341) (leaf 4292941)) (leaf 4227357)) (.fork (leaf 593) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4358523)) (leaf 46732801122309)) (.fork (leaf 461496689413) (leaf 55777923))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 643)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53332287299657)) (leaf 4260161)) (.fork (leaf 44535523123217) (leaf 57826173))) (.fork (.fork (.fork (leaf 4391269) (leaf 53975463)) (leaf 119311441764553)) (.fork (leaf 57449295) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 762606125262424593148619816980)) (leaf 4407703)) (.fork (leaf 4292909) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 455724622579) (leaf 62125695688749)) (leaf 990414901474535384244131266576)) (.fork (leaf 69826572574823) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 72019286745091)) (leaf 439079592649)) (.fork (leaf 53330676293663) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4407695)) (leaf 4268551)) (.fork (leaf 141302345244833) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1163730740281207899548793618518)) (leaf 53332690001951)) (.fork (leaf 4587981) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 125909316690019)) (leaf 4440493)) (.fork (leaf 133605897822307) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 30239724216359)) (leaf 141304224555201)) (.fork (leaf 57613155) (leaf 4276531))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 140204577906811)) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 132506789388489)) (leaf 53331750395977)) (.fork (leaf 120407060602907) (leaf 4424117))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 65427854876743)) (leaf 99513654485013)) (.fork (leaf 110511187435657) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 107212249784323)) (leaf 4587989)) (.fork (leaf 117111747322053) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 1129071441495734758279226654792)) (leaf 4571535)) (.fork (leaf 16079778123998781467) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 109411541508227)) (leaf 4440531)) (.fork (leaf 4276505) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384681) (leaf 4588033)) (leaf 132506789159081)) (.fork (leaf 473577759523) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58219437)) (leaf 4358525)) (.fork (leaf 53823291506) (leaf 4424081))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 112705378295877)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 990405230067978467210733617168)) (leaf 66528440279095)) (.fork (leaf 1178595087991454503741959667804) (leaf 4342113))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 46173003905)) (leaf 4325755)) (.fork (leaf 53332287348809) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 53221707)) (leaf 955748349207967563039883952259)) (.fork (leaf 68727060930605) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 85218258296859)) (leaf 1178595087991454503742496538716)) (.fork (leaf 635) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 57990033)) (leaf 66526426865737)) (.fork (leaf 464852542219) (leaf 4506023))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 70927023824991)) (leaf 53582199)) (.fork (leaf 4555177) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1109271653573455062323789299776)) (leaf 445254361817)) (.fork (leaf 4456905) (leaf 4342033))) (.fork (.fork (leaf 4440533) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 48934106603545)) (leaf 812149115899509316028228730888)) (.fork (leaf 703197093815532109814848192524) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 97318389293101)) (leaf 653)) (.fork (leaf 72020360519683) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 123705863954585)) (leaf 58006419)) (.fork (leaf 140204578660475) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141303419248833)) (leaf 87421577486363)) (.fork (leaf 48934106505241) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4588003)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141302345474209) (leaf 54428711542787))) (.fork (.fork (.fork (leaf 4563499) (leaf 138005287166179)) (leaf 70926889394241)) (.fork (leaf 53959077) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 124801348558883)) (leaf 114912724066449)) (.fork (leaf 4235779) (leaf 466194883345))) (.fork (.fork (.fork (leaf 55220799) (leaf 103916265447477)) (leaf 673482905652448238364382052360)) (.fork (leaf 69826572574767) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 466060649233)) (leaf 4505993)) (.fork (leaf 4473237) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 1208304440598833875863278780520)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1188499817268455153417153937504) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 42334217674757)) (leaf 106114751766673)) (.fork (leaf 57105189) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 48453926946) (leaf 931005867666333557036501762104)) (leaf 55433817)) (.fork (leaf 66527500755017) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 45099130993)) (leaf 911196408632676376074215096368)) (.fork (leaf 575) (leaf 54729219))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58384705)) (leaf 25839664226311)) (.fork (leaf 4497955) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4563499)) (leaf 4473241)) (.fork (leaf 99509359501333) (leaf 62129856700463))) (.fork (.fork (leaf 35738356211743) (leaf 136905641074869)) (.fork (leaf 24740152582149) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 67623924949019)) (leaf 4227353)) (.fork (leaf 732911281978543932467369525284) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 35736342732825)) (leaf 30238650343447)) (.fork (leaf 1228113899115946189564484649072) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 46574649350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1079557465668652625655670014100) (leaf 4227345))) (.fork (.fork (.fork (leaf 43756789853) (leaf 87421711769627)) (leaf 4301323)) (.fork (leaf 871577492225609516479488393248) (leaf 138001528610971))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 112705378295821)) (leaf 134705812644067)) (.fork (leaf 647) (leaf 4473289))) (.fork (.fork (.fork (leaf 51809779796) (leaf 120406926254107)) (leaf 671)) (.fork (leaf 30238247673863) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 136904835915945)) (leaf 110512261111943)) (.fork (leaf 128106594902153) (leaf 58384765))) (.fork (.fork (.fork (leaf 57056031) (leaf 49259331630)) (leaf 15976151900248694787)) (.fork (leaf 114912858284177) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 58384753)) (leaf 99509627953173)) (.fork (leaf 62125695672361) (leaf 475322802985))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4268551)) (leaf 4571537)) (.fork (leaf 70926621089897) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 851768033450251791294591041560)) (leaf 4292939)) (.fork (leaf 45636067449) (leaf 442032743119))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 871577492225609516479219892256)) (leaf 4391281)) (.fork (leaf 437603017411) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53286355050)) (leaf 119307280490633)) (.fork (leaf 127008828317795) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4456857) (leaf 110512261243017)) (leaf 67626341195803)) (.fork (leaf 55530505150469) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 55040553)) (leaf 58383297)) (.fork (leaf 29138736029701) (leaf 4505999))) (.fork (.fork (leaf 31339772813353) (leaf 48185458718)) (.fork (leaf 822053845287203943693542785036) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c842ff4bfb8c9a2fd61008bf98fe208ec48e8bf717f227c44fc8bf497f32fe4152871f0fe20c6411d896501022bc42624bf981e611ac42c8bc513de227c5748aeb098a259430e83190e3d2fde4f989fb17eb26945e2889f17e71e1442c4bf1859a0ea421d4bef93ee27fc50586f9035d2fb65928b2d17d12fae21888530a5211245928b2d02a2019c2e987a5138e00c42f58be98bfe28b413e4be793ee27fc4d28bc5113e018c42c878517cb0fdc2624be392362f7a5f0c61b17bf1ccc2094bdd97ba28b451b827d164625925eec5ff16422ca413e8a2f12c92f6e5d68bb517b3108c563874297af2b245678bd588462eac3a14bd397a62e0c5d6887f1596108a5e9c2d7153e2b2443f8baf08452f4654c82d717062a5c43f4bcf927a2f3646b8bcb93620cd25e4c4530f321dc25e3c45308fa1dc25e2c6a30b252f0e298870903752f0629883e303752efe298807103752ef6298890d03752eee298860703752ee6298828f03752ede298877303752ed6298845503752ece29880df03752ec6298884303752ebe298853303752eb629881bf03752eae298837903752ea629880b70ee12e9e298894f0ee12e9629886510ee12e8e2c68604974308543024b9f87a218125cec99d0c092e6e3b887fb0a612e663b884ed0a612e5e1d98770972b18443b84b938ef21dc25c8c45f0ee12e3e0748770971b1b543b84b8b8ee20d9c2294b898ee220d42294b878ee214942294b858ee206cc2294b838ee223ec2294b818ee2180c2294b7f8ee209fc2294b7d8ee203342294b7b8ee2259c2294b798ee219b42294b778ee20c0c2294b758a62075406d4b738a620e2c06d4b718a62004c06d4b6f8a62274c06d4b6d8ee21dd41ba4b6b8ee2116c1ba4b698ee203941ba4b678ee2212c1ba4b65926618125b1c0db0c6a14c25b0c0db057a14c25afc0db0f3e14c25aec0db090614c25adc2e90c092d663e5860496af12bc3024b55827618125a9c8910c092d462be8604969f0eb43024b4d8c0a00f41464b4b8c0a056c1464b498c0a16941464b4786ea02743b84b4586ea24ec3b84b4386ea18f43b84b4186ea0b2c3b84b3f8802036a59ec92101b52cee31080da9673036c0628840966f036c4af8840966b036c33188409667036c17d88409663036c3ea8840965f036c2608840965b036c0a488409657036c44d88409653036c2c78840964f036c10b8840964b036c37988409647036c02e88409643036c4cf8840963f036c3bd8374963b036c23083749637036c07583749633036c4288374962f1af43024b15869a1812589c3750346036a588c37511ca036a587c3750bd2036a586c0f106e92c2e42b8374961315141ba4b0783ae0dd2582c38d06e92c0e00a8374960327541ba4aff8d9a0dd257ec82906e92bee1ba814300012be61ba889700012bde1ba858500012bd61ba820d00012bce1ba86eb00012bc61ba83cb00012bbe1ba805500012bb61ba899300012bae1ba869300012ba61ba832300012b9e24c81ba95cb047c0dd4ae392ee06ea570c29503752b7e22c81ba95bb06ec4f3853095b706ec36d853095b30db40dd4ad7837614ac2984ad58376240c2984ad383760a142984ad183761da42984acf837611342984acd837625b42984acb837619d42984ac983760c2c2984ac783761f8c2984ac583761fcc2294ac3837622f42294ac188160a3255fc08f05192af6316828c95770adc1464ab98f2e0a3255bc45308f606ea55ac453020a06ea559c4530aa606ea558c3e908a52abe48b8452955b183c2294aab88ba114a554c0e708a52a9e4268452954b14ec2294aa384f6114a550c4530b221dc254fc4530d421dc254ec453065a1dc254dc45310021dc254cc45309e61dc254bc453030a1dc254ac453119e1dc2549c4530ba21dc2548c45308221dc2547c1bb027a2102546c1bb0afe2102545c1bb04122102544c4530c020002543c9c305192a16420834b03752a0e420881f03752a060bc828c94ff23041464a7d8b8a0a3253dc23f051929e6394828c94ef101c1464a75924e0a32539c629051929c615a828c94df1e4c1464a6d851a01cc3024a6b851a243c3024a698c120a32533c28d05221812532c28d0a6a1812531c28d03821812530c28d06f6181252fc28d01a2181252ec4330519296e000864f08a5296628d884094af23c44204a558bf62102529c275108129463af8840949f02fc4204a4d92b62102525c65d108129264ca8840948f0c944204a459082102406d4a439082023406d4a41908224ac06d4a3f8c56210251ec8410206036a51dc8410aa2036a51cc841072a036a51bc8410042036a51ac841136e036a519c8410d5a036a518c841067a036a517c8411026036a516c8410a0a036a515c84109860002514c841113a0002513c28d062a1812512c1670519288e457828c944316c41464a1f84660a3250ec7130519286e1f7828c9433000430a8840942f05d40004a158e4e0002509c01b00012846000849106e9283e000811706e92836000887906e9282e00083ab06e92826000803b06e9281e000897106e92816000867b06e9280e000830f06e9280600087e706e927fe00084d306e927f6000815906e927ee00088a706e927e600085a306e927de000822506e927d6000870706e927ce00083e106e927c6000806f06e927be000890b06e9) (ReplayFast.packedGroup 6 0x10a6b6c25b00ed2f361d48bcd014535ae47787c69ad31734465848102be1acc6b2825b052e01da6b3c5190d3535964ba8c950cf9358e3b287dc9ac3252c231836b0eca1f741ed84f705860d3c35f874b17d9357e224815100cd2ea65d88bc108462fc643f8bcb17e215ea5b9c15100ce34a258fcb1f16da2dcc5d481c29abb03ec47a4d5b8e6a033c2cc89a89ab31e3428e4cf7840e04e467b843a9a8f01e44cb8d470e1d355e51681cf11fe033c59685990bfe26a45fd873509113556671846e9aa7269444f4d5197062f5443f4d4f82be01dc46584291a9b21b440c4d4b8a3206f2555c9ab1556166a6a4ccc10a2631642cd4d478f5e0bda6a2c36f1119350e25581349a8332140db4d3f97662eec211874319d6176269ec715029e047267dcd3513e634c42bb8b31166a33ea69dcadb07c934e642e8a6505512c4e6438b7d16f60d8436882f312b21f3c2b38c75161e2c4c5a74b2988c61b640e44b2b97ea2cac35f8965165217fa57fc52f15fe0a2269bca1b196e0ccc526c183149a092269acd310aee2fac09888530a5211240a880670ba60b0c5ee88b7134a2cc459a8be519f534ce67c89649a63214c294844902a2019c2e982c3069e252c3a586bf17d934be57484c49a5b15dc3a5827c9a5714445fd8bf517d934a646984890a222fec5fa8bec9a0b34144f64d1986ee34640da4d279a2e2232692c8ef0e9d348e1be814f11412fde653883c97cb28045f28bf69a433194153879507b12f761a78687077e15dc4a5874b0d7e2f7268fc2a31a3b22145ef4d1b95de2bd46004d1991de07325d1cb15174611a418487c49a2f0dbc4f64d158f5e2532689c39108293446477837c9a1f146429f4d0d8ce61f12685c78117bd34263d781f69a0f197c682c36f0019340e1c184ab000d301e57c8af512ca280451b8bf7098a301c1fb8bdd116e1afc67f86869a0326044b24c0b945a28bc2ff89650d7e302a67fc94b0aed33f6088834f17ea1d2c28886bf0aee12242ff81af146e2bb467dc965180233e64c0823a97a72bb45798c0097ab2f545e987710426114a5e9cbd30a6212f40dd4bd388a618bc0dd4bd597aa2f4c22982b903752f4e29887d303752f563b8858b08a5304e2e08c1299ef33dc363848f153e2b445ea82cd07522f4c16b85d9176a33c267bc87f17062ebc5db8cf719d61d0c5638acf19e933de363848f04aa176416683a917a533d621182d7179633ce16683a899e333ac3a14cef84aa0b341d4843b078e15ec4a9887f139a2ebc676c48f0bb2108a675c9b10d512f2e5e5818e979b2f3404f4bfb90422fea5fac0b317e92fe64448bf897bf092c5ef4ce9813224da673c639057d33963d0848499c7042c4374ce18abe07b266fc3a1005933764e086b899b70d2440e4cd98a1e067a66bc8e30bcd335612f874899a710b40574cd1928e1922667c2db0f813336250812a99970edc0234cc992fa1a0a663c4db02d1331645885b299870fcc03f4cc181de215265fc54103a532f61c38010997727443644cb986b2209265bc8ed0bed32d61378758996714545f14cb18bde2f8a657c26917c532b65f180970c092d965b28be2995715745f14ca983d22f8a653c39d17c532960148be2994726f45f14ca18d6a2f8a64fc34717c5327640d8be2993714345f14c9983362f8a64bc29f17c532565f1877d17c1324e5f1846517c132465f180ed17c1323e5f181d117c132365f1838517c1322e5f1800f17c132265f189cf17c1321e5f1873b0c0932165f184190c09320e351807a9903184c5f14c7f85362f8a63ec6a3138931ee351888698f31a8c2ba4c778d460ef263ac6a3096e0dd2639c6e317c131c61e18be098df013c5f04c6d930a2f82635c68b17c131a618e8be098cf2f84017828c950f2a1c5f04c6597c21aec1464c6392922f82630c64b17c1317e16e8be098bb1f0c5f04c5b89462f8262cc12d17c1315e2b98be098ab07fc5f04c5387722f82628cbe30d962f82627cbe306b62f82626c82717c1312e5f0851717c531265f0827117c5311e5f0875b17c531165f1843f17c1310e5f0865717c531065f082ef17c530fe5f0899117c530f65f08265051930ee5f0874d0519297652e8be098732f8413c8be2986f111c5f04c3581922f82619c96317c130c63338be0985f0bfc5f04c2d8fb22f82615c6a303c130a64a3864901a9309e323850b0ab61cc4123886d02be206444a842900ed30965f58130983f1eec54d829897ab2f2c4d882550d52063c5658ad117a9308e1b784ee979f2f3c5e589b10072159416682d704aa063c3548bd6980f0d3c57c8af515de2cac3a589650aee28045fb8687180e1312610cb851842199428e8c1d171215ec21d8c23179626c45e78b8916f609540c78c0d0d520c4c5eb844505ae0d742b2826d027205cc60f4c23859a0ea454c82d698432a5c43f4c1f8c46304260ecb7b0b82304a60dc25f0e922da45b6886698332df460bc72501f6304260ac5c116fa304e3c68c1195220ec2607c9f713fe281450486f8981b2f2c4d88ad3159a09540c786a917a9302e4a58c098aee2602603c8b707ed2cae5fa834f01661d2c35f85770bfe26045958c0584763002601c8ed0bee0a02600c91d180227bc4f8889f098a02042354c01978a216407987850102227c4fc84c497ff2f2c4d88255031e1aa45ed4bfd84fa)) (q (ReplayFast.packedGroup 6 0x2e146cc8c169c4b214c294844902a2019c2e98a3114722c94596827d1c2617fa711c04b09c205bc5f28e21877e2592692cb4f0f8a34942494c1d8b8211cc1ae80c70432060415d80270bc6220c3dd874505321acc60e8bd7890214742e6866507a52f7e61e8157037220cc1bf857113562f7c5378780982703cc2358859113e27bc5e24cef99de37a46784c1195f62df46078c1105320d7409387450d6612042e683d30cca111428e831318262a5c5e04bdb97ae2f6a703c72307a92fb64298529089205440338beb02622bcc469811117ba22dc5f28b2510a614a4224815100ce2bb45798c0104762bdc4b289810aee252c5078bed11a6381c13e4e1f83f622b467d8beb035e04c457d8da5053238762b682309c3726a439a4e199542330461d89ab02a624fc43186d31856312c4194d5f9abe174a580ccc9132e2c042c44bfd869e252c3a586bf17f92aae6608a5d1555385e6608a5d03f2318410f4e15990e183403c4e1397ea1afc3d282c300621d2c2bb89810476300457689a513ea06ba6cdcad515a62b345dd8cf11b3533ce5b28cc51061303656a8c0d19e60b5a708caf915ea2bbc67d81af13ea27f45018a07178a227c262896510b21e141fb88b7077e2fac0984c1995f6303c60c829911ea0ed417e86470d3a142c04a855a9b4b283c6d28e0a981329cc6854c0b966e2ccc5978b27069e2f7460588b704fa2f943a58c0912c9383e0348c47100d383665b81290f0e1ffa705c1cf11fe033c592859904fa26a439a8e069c1312ac1c14e0797ea1444088848917ba06bc45b8aed15e62bdc5f28cfd14862caa702ca1d0c3e1ffa701c7ef17ed2ef62b88bbc9c03113c64789049bf333146328df89bff1cdc2374dfd8f62182c0904dfb81162e7c65b8af515de0d8400382f304e6269c1c1813511fa262465a876111a137e642d8c5b0b2937de642883d1a0a300a683cdeb1a0e300a68ec7811a3937d665b8a730ade060a6d1c4d11b4537ce45687769be3095431f4def8332202c4834ded96ca17f40a588309bd72d9c5b4821098430bcc4f08b8c9ae7061c49c4c1f998a2d9441883a70a412ffe1898bff0432060415d80270bc6220c60f8745184235ca6f4cbab176a2edc5f8c42317e20b5a665c9f713e2332a6f3c3d51bcb1c8c1804d459a8a20ea6f1c2971b9a265c6f0cd890ff9348e4758cc516ca263c6918dbc9bbf11242654ddd9a86001a6edc48917f617fa69ecd3d192d2ea6012860d132d2ef61518bde9b6b06646da4bc1978221fc5de857b175210ea6bec4491afa0d8a6ecc8c91baf0e440554ba997722ea26e6cc81112a18ca5d4cba9158e2b243a182d719d6361e1d4825505992ea66c38ba89b2b2acc55a8da31b2a13926cdcbb3177e2f0c6cd4bd9891e106c2ec880d17b136865dd8dcd1b41375639881089ba70b3c0028ad89ba3218428e4dcf8f7e072269fcd3f091d342e2b88d0a9b9b0b343a18ceb04a936ee5d98dbb1b41372e5b38b690dd9351e3068d4698232df467b8c109b93334c4f44dc7939a02e26e2c519038936de6718db69b87307428e4db78cfe36da6bccd790531370667287389b7f17343ce822a9b03360443f4dbd931e23ac27a4d239a4617f25e5c0a308462f2c31f4dbb88462f2c1664d47995e1ac46a34db98e2a325a6dbc5db1a7135a62e684810d66096c03b80a713761c3440c886d119635a40af8569052e110405a8b4c9b6b0b4c02b4db38ad20dbc05a4db1982a14726d7c48f0e86203420d4bdb89fe095416686c70752123c16b841b0bb220345ed4b4d89522d340994bcf979e17ca5ffcbff04ed33de67b86229b27364c43b4dad92a6273416b4c0790c2304c3928b771b3135865bd8b8517120ec443f82d701f6273439289530dc92dce0fd85af08c60dac3b287dd07b613dc5b98d6105861c442bb856d0532346c67c8c069b3f367c4cb4dab853236a62b687109b432efc5e18da09b4f12ac0014da595e62bb4600823b15ee073c47f80cf165a166460589a90e6a0442571ccdd0d6e2b8c0f54da395662adc5344da185ae21fc1d48d809b3f110c6a589069b3b33a42c04d9b88460b5c43f85d90dca123c4e689529af30f4c6bc4d998dca21fa6cbc8190851365645489350789364e3a1880d0e793646060814f06ed363e17e855b0d3a02526a8cc811966024c1888cd192f62c7e6688b1e96e7214c294844916e536161b7865e9b0f2b3c54f8bb117722f0421187431b0e21fa5ebc4ff083617644068bd69a8f321c6a34ccb99961bc2694c9151a5131f61b78928961f2c3c63e4cef99de0b5c5d68d851aa12f4667782d717a22eb46c2c57b1b0a108a6c6c7550f6d362e16186be97532ef45d482d69a53321c65988171a8d35b63598d6c9a63214c294844902a2019c6988bf91a521d8a6c4c27312b9361e675857b1b0b176421d848f0d8d360e37287249b0310ec2bd4bed90a614a4224815100ce28b4469811116561afc5f64d2997ee34a41b14bf7990a2fda6bfc0670ba535f60a88d7b80ce234a5f0ccc317c1335666a811a97c725844d04be187ea1c645f0813f17c52ffe4ec82af19ef05cc67b826d179f00e45e78bff059935d6231836b0eca1f741ed81871272271c6ba4d69814e20646b4886c9af3173409384811aef1acc3a24d75886217ac0188bec9ae71acc1e98d718b9a12026b7cc13105e) (q (ReplayFast.packedGroup 6 0x32dc1244e4399921cb2720cce30f1138fe55088329c7b32dc4664a43948620aa71dccb709e12f4665b85ce99d732dc0c14c0b999a23a25fdcccd0ea12fa664380789c2733243764d9b99c6014269dccb703692f1e6328bc695ab2d9456a4d31998a34c258cca79155538ce5438e329c5333047144dcb9992372a6f5ccc91bd537b66628dec9b6f0c9c6db4d6599a63592700cce71c012f7665d8bdc99072c646414c2b987630aa633cc671a75383e6738e0e9b3332ec6cc4d3999c634e269bca811a6d28f653785131c2d380e5a98e029c43280c10d4dbb9b4236ea508ca1107ad382e7058e2101b60ca42984e219c4206ec20685309c4321041cb80da9c17382c71088410046036a710c1bb0e5614c2705c0db0d2e14c269acb6519462b526bacce3063d2f9e52e8c5f13552f260af88cb10d92f1625585d4978f3314032824d0b292fde6408bf69407280c5e38bc5179200040cb8374978b1dc402d837494072f24501877113360dd2501cbc70002141c1ba4a0799861efa574cb5b0ce62c546014a0d9986127a6e7c4630db22d846e74d2b973e222a6d2c36f0e8d34be4388a711bf1354e26c886d0dea1cc24fccc7507221f3a609c61d054a11ac60989f913e2354a609cd2f182535ce3b287dd07b635ca5fecbfd039e23fc067859913521cd4088834f086236925fecbfd039e23fc067859913521cd42448d2a97fb073c47f80cf0b3226a439a811117fa06ba6d4c35d088933ee54e8cfb013618ec0c383db0fba1d941b584630b5e30440d74bef8d3a2ffe04a8c1d8ab62fae28589ff8c8e389671283ed13fe01143888beb1b4b04c46d24cfb900a1c04337828313ca0a740b28cfb183a2b5c5ff4cfb983a2a5c5e049ff93fe38941f681cf11fe033c2cc89a90e6a122469549ff808a1c445f5813113fa06ba712c0450e220ed47124a05940a1c442b68af913fe0a62502ca0515d633ea502ca0515ee06ba712ce2517de27dc4d28cfa9c4b384414c4bdb8d8e2f6c2474af595ea36a47124af595ea283414c4e259c4a2ba467d4e2595e638940d749fd93fa22dc1df8a0693fb27f41fb8a031c4a13125fec9fd1c4a2ff24fec9fd13ea2fca4fec9fd13ea354a5f9cbf31789281e5038a0512c938964fe89f500c528164fe89f514060f5a504ca0913ff27dc4ff8a0507ad28364fb89ff00c534066808a0d1c4933e66808cf9141a27c46034d01940228444b24c07934a3002708cafb1c2128465088c0701b623141ba4c07980e210440a80da980f000446e83749423284460380010bbe0dd2603c8410682036a508c0db02fa0dd26abca6f198229744738c550b35305e43f82d7139a254c37286c7087615ec59c8b2d164a305c47a87d713421cc44368819014e07ec2d7846306d61d943ee83db030e355c5088afb1c222f943888577180e0c4c51a8a3b1a0209f42ff893917cd355e3eb89a10e6221b440c80a716722cd45988d5703f616bc5f58d750e2215b45f782989aaf04c450482990ada30643888b8d0a7a23bc2fc8c75134a355c4fa83ed035e0ed4323850b0ab6025434e82fd062628d451d8d349aaf2bb44d289f5035e355c7054be780621d2a504ca05141238845f34bef940a28245f74c1997862efc59c8a9718322cb45928afb181e0a645be8af715e628d451d8a3d1b3609f42ff8965182e384c47a85d30fae019c4d081510e62112443685291032214c0538da89833369443f831307da30643728953139a2a6416b4cfd99be0bc43e6879a9667339c1434be59a3608ec57c8af50d0e260445b8be512c933be66f892e95ab33142fe4d0d96d62d9c6864bf799a62db45b3814119621fa25f6caed15e6300411d8af712ca26045a18beb17da129c1b18bf70ec52b5e56b8ad515a62b346774e37998622ca5facbf504f934d669a8e37164a09f2602ccbb04892cae5508c3b188e2caa698cc65021a29c410e4aa799ce13ec55386a696e72bbc4d289f7053215b43888cbb15da27d40d78b731a6222d41b14b3782220d3c2188131166e301457689a513ea06bc59b8b33165e2c9c2448cfd17f62fa2602cc0b180937a60f885fe982b0f3c2374bd794e2319440883cf0f1208746f2cde507f9304657d8c0f053230440938acd15a61d145eb8c151bd22a5c3a18ceb15322f425ebcbd70d65388e5a18b4103ce32a42974e1f95f6303c14c8af315da300457b8a0f0ada387c388877717d62d5c0988e230cd138e66738c4b188a26ba71bc9f310a614a4224815100ce174c5968b31166a17fc70989649c6b35ac0e64e339482083a6d0cacb15922b1c6d04b7596de2dd43e24dff92f237fa5eec72f191a24c25fec34f17fa10c4262813107ee2f7445b4d01953a06ba60eca9b18392c8e4c085ba9c2b229470a870f0f5e183417b8b00965720cc62281c7185614041584bfd93e228045068a31147226945fe8c01165615dc11d8b231a012cae5188a39165609f2718c93f0e1629a2717c0851c5b167c2664d8f899a167c3ed4d61998616d2710ce21116d301e022856d180e191c14c850b1ac223d46c74de9982a2a5c54c8de89c571cc44364e2994ba087a5e6cbcd05ad353605387311a99389e6668b6916d60b126ccc49b188a190a701ccc11c0534365cf8d0c980f0114323850b0ab6025434e82fd11ea2a845498c070a3a25844d0873110da2064053856d0532) (ReplayFast.packedGroup 6 0x2f4a590cb211ea12a166508f6896432c846964d51962a1a946014cd399a632ec6a84de3999222546f14d9f999232146cf4c518b7a32dc53e8df91bce1ffa6fbcb53198237da70acba115423852691cb5919ba348a694caa1173a34a270cc063098a227c4b283bf1c312fce03184c5113e19a40258bf29507319466283a30b2937fe6718abd1bfd36d626f8cc91b6930fe61f859f0dce2a0a5d2cba506de27246284a5f94be24d44808a84995b290429c82ad19593e2e5d287af0d86314271fcc3d038e38fa7c4cc3d037238fa7c3cba503ea31425d3cba5006a31426a4ca4108e232b260bca971786305a68ccb53198232a458a8c85196e1a14267886b1a320a226f7cc851982137c6f74a5d94ba29dc6a44b1b963632e416c4dc1974e37027c2ca5d19820f727c1ca5d19821c0a7c0ca5d198226aa690ca7f198a348266dccdb16e202c27bfccd916de16da514ccb9145221227becc65198a1bea7bdcc65198a01927bccc65198a0f627bbca5d198226aa7baca5d1982166a7b9cc65198a08725cdcc65198a1652670cce1173600627b8cb43197e08827b7ccc516ca14827b6ccc516ca23da7b5ccc516ca06b2588ccb5162223427b4cc85198220f26a0ccc11a813d9e6428cc1120d2bfe6608c8515fd3d966608c850511332e6608c850a5d2a3e66c8b6f046d30a65b78cd90e35320e61c836f045e320a587c063098a227c3438e18944f289c3d783a5161d28ae61c85ad1905388e6608b551c452a265448a2b18512ad655a8a8f19952fa6550814f11562fa27b1caa1095616ac5f44f6195420dbc1168be89ebf2a843d7870f17d1386e55083eb17d135ee550816317d13a9e4ef83631d4e35ea6bfc9df1d4e35fa6efc9df1bbe386a6b1c3631ac60f6c27b4d8b835e362c2ff4ddb9bb606ba6b9cd73035d3d760d782c3069d3d6e0d784890a213d660e4885310713d5e13e87630bd6129a5fcc27d0ec61d2c5fc4f5584fa17ac0984dc785ae371c3db4d879b0e0b5a7a9c2d706ae0b9a67bc3b100861e344174da987620c4c67b8da897fb0ec40218cf70d9d35666ac83b09abb35741d84bff862613645ff896100bd375618984731b512f8e5f1831297df2fbc17e8312983b3074123815e97d708ac6ea8bea9c3b0a643bb8e1d17f935de14c8d77024d3d462ff81110d7d37a601885fe99f733ec6f44f4f8846028c2ec87aa9b27364c2114df19be2028a7a6c6f509b13d2e38689bb014d27fe4ff83450e19365e03b8d971c492f3e43f87b7179e15ea6c1cd8310fd3d2643f8053010d3d1e02184730d9d3d160218861105d30ae391847518553d0e39183fc9e831c8c3ef4c4d8b3e0e246264f3f8b3e03f46154f3d8b3e263279dc59f0d313ce62cf82569b73053c6dc4b4f829e124c5a74f37829e195279ac14f13d53cce0a785e4971b12ac0e58b8c9e6312ac08c8b4e98eb12ac3ae8c749e5f12ac07c4f2d89561722795c4ab0ced3ca625586fe9e4f12ac2174f25895610d2791c36f07022e3264bc36f00fa325a790c36f017a31d278fc36f04853c761b782589c67032c17a8e329e37032c3384f198196065256cc935108e2b62534c935115229a2633c93509ae319a78bc9350cd53c5649a83069e2714e411a8c969e2314e43d68b4e9e1f14e40d48c749e1b14e42cb4f0b8a720982784c53911c13c1e1c881da9e0b0e440d04f0387220382780c391084d3bfe32089409dfb19041a94efb8c820f9a77cc6410ed53bde32084dc9deb169c1148c669de7169c44c8e329de3169c4318c2a9ddf1d8c13182e09ddb1d8c21884a69dd71d8c4a58bf89827259433483bf02dd2c8e4b286691646304a774c7af00162e32773c7af1232325a772c7af0ace2d3a771c7af0cb631d2770c7af0fd93b7e3d784569dbb1fac6334edb8dbe319a76cc0e315b13b5e29b8ad89dab0c346264ed3844e29a2768c4d114d1290e00b8a429d9f05147194ecd897238ca765c7d11c653b262c38e329d8f16847194a3f918628fa762c4e9147d3b0e3c78c2a9d8301b46154ebf909e2e3275ec617192d3aee1f88c969d7321ec5a74eb78bf231d275ac98b0e493ace0ef88f49d6320640534eaf88c60daa756c8530a513aae088834e9d5310c40984ea78eca0c125f9c4e117e5386645b8bf387ee2fca69eccd31a7a0572683ccc91a0d2cae5958e1897cf33045f34dbd99ba36f25d4ccc91751351e6648aa11742351a6feccbb1bf9381665b8e04949b32dc5264bdf99822aec550849d18de2f7a6e6ccbb1b992a0e541868e9d4b338c4c44ea399ba0cba666cccd0f4d3a8665d89429d3f32f43624a85950a25a274eccb70a4d3a6e65b88fc9d3332dc41b4e9799be18c274accd7117d3a4e65b87fe9d2332f401b4e8f99761ec2746cce709f53a2e66984d4995b32b40ee4e8999ce1db2743ccd30fd13a16669815c9d07334c1884e8199ba200a73fccbb012539f666e84f49cf733241e64e799992265a73bccc9042139d666480569ce732ec3194e7199921622737cce7135d39b6661816a9cd7339c06b4e69997a272a733ccbd06a9399666e89be9cc732ec0904e6199760b4272fccdd03d5397666e839e9cb7339c1984e599992024272bccc9081d3956664892c9ca733241204c5198a2208a728cccd0871393e67180f69c9b338c2a44e4b99d2224a724ccdd0d6d391e66e802a9c8b)))) (q (q (ReplayFast.packedGroup 6 0x30a47ef87912002150c68e89ff1a5e37a46969015985a28947634c29a08e3abc5b48b671852322c80a90471d5e2e247fc8f911b5a410c6788ac7178e064c53b8bcb1952358a821cc8b1d5e357c5c48ff91f2236b46c38ced03c6007c6c68df10736327c65490131652358c2218a771506410a80acf7b14e229dc8218d6308864052614cb891ff23e446d68c2917123fe47c88dad190a1a146f584431a963d944358557208629c47bd8bc719e2361c6f881011b1930a66b18a771ef62f1c6788d8719da078c00f8d8d1be20e6c80982f701823b846b58f351aea39ac5cf8cb11851411e5c48ff91f2236b45358b5b208b3dec5e38cf11b0e33b40f18d8ca08734747c98b151e21410624b8e8699272b0476d4c9196da2d9c00386d11e6234246488c931d0d40f662f815714de2aaa81fcbe514062bec75881fb0b5e3abc6b98fbf18be2da45b38d0b13fe29bc5f384cf19be39c42218f091eea40fc0d2903ca07f29bc62f8b5f1eea3a846ab8cbf19722ca464c8dcea07b30bc7105023985a409c5de501d92de406c80e8de91a5a408c7bc8f7d14c640866228ec6a04b40940fd8eb11c56370c7058b3917c540ae5dc8bb1205333d46c3502595322e248128d8717662eec67a502594062bec2d78eaf1ae62e247fc8f91153236b46e18b2519ae2f945b68b671672382c8128b57026e09ac81880ff011240046b284971b8a2d7c5d98bbb1f7640a46748f6f194a40d2814cb5714062bec7578d73138e337466b8be516da2d9c0ab883f20523d746f48a2d1eae2d7c07f892320023f7c6b2887d092e04747928d891b8a3cdc8098cdf205634745f38d63194240442ab902ca04b2ce45018afb0b5e3abc6b98b891ff23e4454c8dad164a38445f28df3165a2ecc5dd8fbb12de406c8128b891ff23e4454c8dad203625bc6e18cd716da2d9c80e80dd2002359443e8f25203e34746858b150ca634346768d8d204233c2812cde9204a34b267ad03319e940ee5f28cff14062bec81b50399c162ce45f150379b1628b47e25035979637c4819cac719e140c64e38f571dda40be5168de8a05b392c7b74be794de2f9a815d01319be3fe47c88b6b16ce2c542678d0d1bd61f146c6868514da358c53d8e4ca0532f8c7158cd717ca2db45b58b671dda34b407f8923185a40047ef8d6510fa3c9481389ff099e2d32813ca2512aa3b1a812d0231ef23df45318a71188a3b1c4aa8d0aa047406c4b79023203624244b78a2512aa3b1c7238c4b188a2b9c7bd8cf114ca3fac67650239a1629c40868f7b19e2311c6228ced01763b1c5338edaa043121c690501f94e221c47bc501da03624244b78e470c3229646788f791efa33b45328c471db5406e2a7833b203333c46764b33993e0b246588b32a02f2dac5b38b9f0f8940563428e76a0272da45b38e7b094a39c2808cb6916ce1a144358e7aa01f36447b2500d90d6367a805cbe31a9b35340fd500996d62d9c5cf87e10f89401e57c8d1b15de2fce60989f313f628045f9500580123e7a801cd891e4e2da45b38aef1bd631ee73882df18f5400660e8fff9c162f8a7feca73025238f267bc5c11ff22dec67b4ffb94f610847264ff99c162fba7fbc5231d813fd642d8c5b1862398a7c8ca97170a2dec7c84ff3952235627f8cea11e721f6a7f7cba100ea3d8a7f6cc311d1d28464d2806314223c3a7f5c6530a9e3b6a7f4cfc51dda25446564fe794ea3e3a7f2cb791fc13f8e1d18f729a8b39ac6a28d749fc3199454b8a911b5235645e085c09fbf365c7158b3917c53f765e18bbf1f763f3a7edca1b13ae29327eccf5916be2d846e08fd78d02281a7eacb25165a3f4e6c58bf49fa3150c45282971cee35946a7c7b3163d389671280090a46353a613cc271c493f3e6d68d829f9b38ac5f581231b2d3f2e3e6820b1792365a718c6191cb92ace5598ab71c613f2662d8e629f8f345c75c4fc58f4a271c6968f5513fa3d727e1cabd1da12c867558cff08da0fe45904fc1965a2c947ccc46d07f23ef26d0cbbb176636847cc8dba9f7f2cb45928a2f146e3ef66f48d2c9f772eec5d98bd89f732cb45928aed134a27d4567cf5d159d3ede6548afe9f6b2cb47d9cb251f63376c7ad8a2d17e9370661289fd1d5a357c7ae8b2d164a2b3e5fc8acf1dd53a265dd8b6116be32ac32c8e7505a62c343d98b0b1cfe281c64a8dc11d11282e5968b25141628246b98faf9d52271c6f48a2d1ea93eb64f989fb134a2c3a7d5cac9164627cc4d24fa7984a27f47568d5f1eba2cb45928cff1a5a2b3e5168d8a95932cd46008b31184a2b244f98c1295932cd46008b311a0230945f989fb18253ea65df8bbb17662f0c7d48bbf17762f0c5638ac9159633c46c18d871b193ea67d48ced19e22b3c5688cf51f4d3ea675a8bbf17861b1c6e38d8d153e360a7d3cd8d1b052fbe59c8bee9f4b266433f8e409f472cb46f44c678bea319a7d0cead19fe35f47558b25165a34b45168f509f3f288c61b8ec09f3b1d5c51283fe9f370e4c76d4bd989fe2f627cccced159e33c27c6caed19f23e344f989fb161d3e5e5be85c119ef2a4467b4f95952e2e1c5be8f919b063e427c9cd1d009a342a7c8ca911ab93e3e4cc8dfe95e332cc03a85431d092bae5f28f8d1dd12eae6f88bcb175633c27c6caf71f192c8e5918aeb0cd21a1c0b74aeb95d62bc46004f8d9a66) (q (ReplayFast.packedGroup 6 0x33dc0ce8f9317123fe47c88dad1482333c2b18beb16763eec4b79027188a3dec5388d7e9677335c5b48b6b2076409459d8b3f167a26cc6668bff04a231f460d501da0aa28d47d19013166636cc67b88c71fbe067433283d31ae23e4c5c48ff91f2236b45208ccf19ae2f445f28b6916da2dac5b38eb11c562f8c5978b6f17622ee48158bd912de40745b68b67188a30d47bd904917914076813901d1ad202d407f8d85206204bc73b4db3952e36ea599cfa31f26331482a8a412026333c2f884ad1852411a7d1ca971b76370a808cbd120222f927c9d055148228bc8098af91a363e4c7d18c1316662ef482a8a351b662e247fc8f911b5a404c59c8be314823e8c82c8fdf145e346c57c8c13198a333c66b818b02262fac63d90291b1a408480181151d212cce67b88d51779413666c85431d8e30d460e502197762ecc5b08b5d1f7625bc59c8a1d14fa333c5b38d1f03b22e7c8108ec71872311461a8bc7200233c4676801f1be232ac658839b19d2150c69e8b491a8931ee5b48b6b16ce2bbc59f8b3d18f5416682a8a2f20262be468d8c1304a62ef27d1cbd11f453e4e54b8dba9c3328743828a31145e2be4577839904a63a4c685856f1c3230cc7604db3952e36ec6e1502192de29f450e90211ef53c2e5b48b6715de3c2a82ace0b20262c945e889c71eaa41545f28afb1f8a2a646d98f9320b22c945e889c71eaa415454c8f931b86069c826505999ee231c6e18b8919ae38447ef90591f26370c81c50599c563ac40fd8df304d63d5c8148bbd1c563ac40fd85af1d5e2e247fc8f91153236b47dd85d71b1a41645ab8ca10d0a2cca82ccd63207a35fa7c9ca99152e36ea6d9ce0b167236cc6e18be515f62c947e28b891ff23e446d68fbb12de33145e889c71eaa41548098ccf17c638ac75881fb0b5e3abc8268cf7033a3e4c809819d1c563ac40fd85af1d5e2f444e38b251eaa41545f28d2d15f63f141028de9203e35fa7c9cf5718b63dec5358a7114ee34746b18b6316ba2cb48238b15190a3a7c7c98f31022941365e889c7164a3d5482a9013199e17c42568c29208d415e68a86fc9b672a5c6dd5049a09236cc6b24bd195322f4282aca9917ca2bec82a8b251f8a34b470890571b86413482b8dc31d6240e4715504d83f62ce470585af1be62f8c5de8eaf1b862e247fc8f911b5a3eec5e890072026333c66b8b6d16ce062c12988d51fbe33dc3e488eb074e37a4801800710fa2d7c8148d8d16b23dbc6468c8f19423a1c6b18c1d14f2413282bca971b753c2e1338f0b0169415654c8bd1138e41545928f54a0ab2f945928d2d165a2e247fc8f911b5a401c5e88de91f7628645de505383c64062828cb5d16c62dac5b3888b169e1d3a63dc88f199a06241288f0b9e16361463d8e76969b2dac5b38b4d13fd28664b7870514fa287c7498a57025228645cd8d1d1fb6413e6228ec0a03b2dac5b3901ca09b1c1450f8e930252286468e8fdb1f3d2f065c48ff91f222a646d6900714fa41043828fba95af2b5c5e08be297a3280c54b8afb1c1635cc75785af167236ec0fd8dc3208b3ac4825cbe31c55404e5928be5202607ec2d7904b153241145018afb1d5e35cc7d1900717123fe47c88dad1f761c146bf8a73165a2c947228bd1143a04a47de4e01977a35fc50f8ffc9f47271c7548f55145a3e8a809ceb11c5640e454c8a971b76370a599c5572085286650c8af915de28dc0fe8e189757140c1c988691755410e5b48b67201e39ea531cbd114c638ea822cb25165a40ea820ca1d1c89412e54b904b170a36046d086c69e6b2af46aa503f8bea4052808c5f1095a40c280ecb4d1e9540965018be515f63d7481d82051dd9412e5928dc31532412c6e18b891ff23e4454c8dad164a335c7088a0317ca2bec66e902516de33645968e0b20762f8c6af8e2b1d6207ec2d78eaf1ae62d7c5d98bbb1f76242480e8df316ae09ac81880ff124602248008fdf204634b46f4901114722d5c5c48ff91f222a646d68fbb02ae088c5dd8bb316ba2d8c5af8cd916da2d9c62f903f207a34747c98b1519223cd46748f6f191632346478f1120813cd648482231c8e186452a8cf11d4233b46258c92a023358c650868520222da45b380070da236247708e77099e2a3a808cf6f19d2391c30c8cf11be24044435900ea09733dc1b485f1034e12b4614904698e310f46388edaa08f40ec6af8e0b17123fe47c88dad1c22280c5f28afb16722d8c5ae8bb317763eec5f1896f1c563ac40fd85af1be63abc6b9903118b6411c814904b18b62f8c7158eb103f616bc5c48ff91f2236b466b8b6d16ce100c3c8838f20022ffc6b2887d023a3c9479a90491ef64114674904314e22f1c5418cf116522ccc6f85043a0863472825cfdf20962f8c7158eb103f616bc7578d5f202629c453b90491a3a358c1338b15173e3214788501398b62f8c7158eb103f616bc66b8b6d16ce3dec5e38ce919e233b400f8df10736404c17b80c11a1235ac79a8d651aea38048008b9f101e34745ff8a8305922ca2825d04514fe3632824cff91f2229c453f8d1d1b1a410e58a9016a0532eec5d99028a08b2e247fc8f91208a36b2614c4ad2076382c0d385f106d22e247fc8f911b5a335c7088a0317ca2bec5b78cd9049e2f8c7158eb103f616bc6f98eaf1ae640c462d8b6316ba2ecc5dd8fbb12de) (ReplayFast.packedGroup 6 0x2b5252cc40509ce33d281cca1f04a639126a4cb170f0640247928d48942b328456a502594e63fa60948e92a087155c3e690429ebb2f9457d8fc514063d747768c7f162e1e0c7f48267202d381628183931a7d41565de90551c0a40946168b891ff23e4454c8dad1f76088c54b8a151b7640e48138cf7034e3f247085025977a381450a8a412072409452c8e1117123fe47c88a991b5a404454b8dbb19ee406c7dd896f146a402c8138c451ef629c46bf4fff96723ffa52ccbd117ca04dc1359030942b2a5c6e18a991b75381681c905517a2271c7fc8f9117ca2a5c57d8b891c0a2c947e28d2d153236b46dd8fbb0446242441f8373142a33dc52c8e1116ae04dc1358e0b1bd23d5c5b6900b1ac63214650904b16722f8c7158bb3177640a46c68c2914aa3f7c3428d2b1a1627fc53a8b15099e41446e58a6d19be21ac72083cf19e233b46f88c6318d23a32695cc290bae34aa52ac4fd1cca29546cc4c298a060e4c80c4d2b9cca392430c86532031412e82a8be515f62c947e28b891ff23e4454c8dad1f76088c5e88d2d2072381452c8e11026e37a44e3826b1eae2db4705900b1ac628e451b900f1fbe2be472e8e21185e398c631901d1672412c695501d811605dc1909034a0173abc2d78b3920152db651c8a3716da3664617901ca01f112c5ab8ca1201d34ae5af8b5713fe2c543398b9f1a5641441338c8b1851397651c8a3704462be48118e2094b32f445f28b251a5a29645968de8a01f1a148074a59947638145f28afb164a3f1452c8a7116722f8c7158eb103f616bc7578d7e94b32a5c54c8dbb142a33dc5c48ff91f2236b47dd890912de415452c8b891ff23e4454c8dad1f7625bc80d901e94b33474685901b1ef2296473281d91cb9285654c8e0520723fe47c88b89034e384450a8df914fe40a46c64df9964a381481c84ad20aa2f945c48ff91f222a646d68fbb044640440d38e1117a234b46f4896f1bf2294c6cc4ff5947228dc57c8e21185e3f2250acbe515f62c947e28b891ff23e4454c8dad1f7625bc81c90111c0a069c7088bd11a5a12b46f48d2f1a3a2e7c5ad8b151c160da4111905516d62d9c59c8b6316ba2f8c7158eb103f616bc7578a1514ee358c6428d250a863fd48004a1597123fe47c88a991b5a3eec4b782231bf2294c6cc4fff9ffe2faa72fc14d1e2e18dc7328e490c32194c6e94e05952e370c54c8dba978329c462d8f7a9a572c545b58b670ce634aa81cd039177939a660f8e6894c730cc763501b97662eec80d5039965a40e2823cc350eae3b1a81cd039144a29045188a2d145e411c5e88ff91f222f9454b8b891bd23aa48038a991b5a36ec7dd870514c640e45168be517123fe47c88a991b5a3eec1118bd11bd23aa48038a41208e41545e08e05146a094c7ef8a97153236ec46a8cf703162e247fc8f911b5a172c81090291b1938168188c2d1f91298e7088a6311aa33dc4759031185a405441681d91d8234747108a731c09298e5f28b891ff23e4454c8dad1f76088c3828bd1144a29045188a2f20aa41045358a731a3a298c5c48ff91f222a646d68fbb12122a5c6dd905511d6328c67b902712aa30d47248ae319d22ce48008b5f17662eec7b78cf10da233b468489b51cbd298e8188c2d202a1e2c6cc8a631d822852702c56f1c09285650a8e209cbf2fdc6f85039965a40e2546c4b11b9140e68238b33200e287c82a8bd11ff23e445f28a97171240e446a8a8d1666401c5e88ff91f222f945c48a991b5a3eec5928d2d143237a2546ce11164a34b46f48a99146e28e46d68dbb1f7633dc382822311d640c46cc8a5103563a4c7108a73185e302668e89d71d8140e65998bd11ff23e445f28b8920723ac40fd85af1d5e2a646d68fbb0e0a30245928d2d1bd238048034c0997ca2bec5928fc4a073411c59990072072302482a8ff91f222e247158a991b5a3eec4848a8d16722f8a546ca8d1516397a604d05517a23fe47c88be51712302454c8cf71b5a23ac3a990311a5a37a47dd870504463e8a604ca97170a36046d086c6a073411c7088b33200e287c599900714fa3fe47c88b89153236b47dd87051c8938467088df303f63ac481c8e2a96672f444e38b251ea92db662f8e629a3730b48134d4d82aa403a614cdc51edd411e54b8dc3153236ea807c5571b97403c6e5501398c23dda6c8cd911c25408e6178b2f94463fda57cc1ab1b313e8e5318a511b3140760d58e20a0ab384482a8a35203a3e8c57c8b2f1532408c57c8fa320aa29048098ccf0be2069c2568c29208d408e5c48ff91f2236b47d1901d20aa29045e88e1117ca2a5c7dd902315f23ac481c8e2aa04707ec6f98dbb04d633dc8119030965f2cbc09b8d4c95f32a5c6e18a991b753e8e54c905520263e8c5968b891ff23e446d68fbb0e0a28c45168a2f17a22a5c57c8d1b1bd23aa46098a1d1b7633dc05688d51d8e342c6198a731c4215bc7494fa39f462e247fc8f911b5a407482a8a41145a28bc51a9013199e335c5e88e1117ca2be45b68b671a362ccc6f48ea91f76304c50e8c091d6240e47154c0983f62ce46f98be311d638ac8188c2d1d8e33646048fdf20063c2c43e8b4d1aca1d5c60e4c0984a6302470c4b33965e1f246a6cbe31a9a37ca7d1ca971b76370a80eca99177a40740fd85af1d5e415451a8fa316722f8c8098b331b66))) (q (ReplayFast.packedGroup 6 0x40bc6b29001084206448254ea59c6641545af8f6c9a1b347c1848b151bf2382c805903b1afe2f945e881571c662d5c5b29055138e2dfc5778b7b131e2e7c6868b6f0a8640048238b5f16c63db40038dc51c12350c7948f2d1e62132474d8ea51aea321458881f319be358c7408be719fa3d5a6b5cc6306e6088c4a284031d1a312c7314ea398be3dd266dce7d19b63a8a572ca7b01423dda60ad05516e229d455e883f1bf2411c80a903f2002336469f8e7d079e30543748e4f067e40d2817ce33194641345c48ff91f2236b46fc905504162fdc6408e73205e40d43f78d6513fe358a786ca7519d226647274e5181521c5c0a38e5093ff31843a08f76a09b2ccc82689ff200e23545de4b33965a2cca529c0891cc527fe59689fe99eb30ac76649ff977a37e45999007143e2e247fc8f911b5a2c94705903b13fe402c6bf4ffd82aa155c6ba49ff9666401c5e88be51f761c144ff8ffd1f792c5e2818bcf879e393a656c62511b23992826cb2d209a2a5c5c28b33200e32b467b8bcf152e2e146568cf71b022f6c68f904d1c662e2467a8b16979f2f3c0c58bbc995b2e247fc8f911b5a3eec5de8cad1666401c8268ff91f222e240c590291b1940be5b48b7f16ce2dec6c48f2d1ce237ac16f8e9694b3357c6508c991ac6355c5944cad9a3e4134719898f162d41365968bbd1a3e2a5c8268b891ff23e446d68fbb1666401c50f8e331ff23e445c48705195a29644c78d8d15023912826cdbb19ed37766ee8d74962f333c6fc8b33200e38cc5e88be5152e2c5c3828b2520762ef45999007143e37e451d900b204a35fa58bcde91b7633dc58b8e0b1a5a28748268bbd03b2094c80a8d651dda328c804c7cd1a4532b63828b891ff23e446d68cad1666401c8148d8d15022ef450f8e44995b3eec6fc8b171c16402c81d87051afe2ccc8038bd117ca27fc6968de91ffa287c5de4b179c662d6482a8b170f0632b4133900896672f44754902f166527fe5e88a2d14a627fa719ce3317792dc65b78b711d4538ce54c8e331e1a37e47088ae5121225bc3828f0d17123fe47c88dad164a37e47088bd117ca35ac68e8fc5146a28b481389552016312c6228c2d2052406c5968d8d1ef63df481d8de9206229945358a771d523fac6b190411a7e329c3f78ae71a9a391c20b8d649c672e247fc8f911f7636b2623ca2514e23dec7bc8c47188a04347198ec91ba62b0476e5041951641027e2cd6b164a2f9457d8fc51bf2382c8058d7e9ad725bc7868b891ff23e446d68df91c2229c46b59027188a406c7bd4d6b92de3c345c48ff91f2236b45968d6a9c6b38d46ba4d6b97ca2c946968df91c222f446f4901b203d3c365c48ff91f2236b47dd8f0d17123fe47c88dad1bf238444b78d6b157a29fc8288df91ad6384453f8abd12de2e247fc8f911b5a3b2c6958f7b1ef2319c0868d3e9d9725bc5928be51a5a2cb476550519a3a076442f90511d8e34ac50c5051964a2f946968b2d1bf2384453f896f17a237a46958f7b1ef2311c2438edb1a7d28666228f7a9d9737e47088bd11bd234ac80f4d6b9ad625bc7868b891ff23e446fc8e1120aa2a5c5388ecb1b7640a467b8d8d143228d45128b2d20a2347c0ec904d1d8e34346228d24a0a32e247fc8f911b5a37e450c9047145a38443828b250cca0f4c5e88be51bd23aa480390511aca347c0ec9015204240c2765cb25165a40ea6b5cb2d1ad534966748f7aa0433f2c8104a19999e2c945e889c717ca34b47aa8a19200e2cb45ad8df91c2229c44b7822320aa2f447058de9201621c480f8b9b19d231646b18d1f173e34345b78d2494332cb45e889c7164a3d545f28d2d1bf2384450c8de89e1b2e247fc8f911b5a3eec7868b891ff23e446d6883f1bf2384453f8abd1a56393c5528e4c98cf17d45128c47188a319c7654b3f98b62e6a695c1e3102234fa786cb891ff23e446d68fbb165a3c327fac757186a3bca786cb891ff23e446d68b251bf22a5c705903b201636ec8148cf71b1a3c346bf4cdb88f2336a820d00714fa4102692cc85162a28b45928df91c2241545e889c717ca2dac5b38b6316ba34945a78543039a400460187ef0d0a3d5c7fa8d649ad737e45928e0b201635fc81d5043994e410a786cb251bf2382c4b787051c2241545e88be514e2347c7868b9f1bf238445388b251c16402c81d896f0e0a41545e889c717ca28b470088711a5e3d548038b9b1eae2d6c58a8c591ac632143f78ae913c62d8c5ae8ee49e1b37a47548d2d144a27fc8268d0d19d21fdc4928f791ef6043462e8cf11be141365b78be32099343658a8b5b173e1f8457790091a1a099c3a78d0f1e1a35ac74d8d2b1d493bd63298ef4967740446b24f93899e372a572c5d70f2a29fc55e8b891ff23e446d6896f107e3dec7bc8e4f188e2b947f58d3e9b671a146834e1983c620446e94d659c163f7a5a6c2b31f913fd63c88ff4a08725fc8214f0b94ee31645e34cf59b0e05dc0458cf4a007361c31385c319e93e8e7aa9006951723548034e3d8f7a38f2529cde91d51415e3298ac1136a415a6fcca971b862a646dd505798d23b6a686cb150fc2343482b8ea2a0a3401c12989fea08f289482349ffa00e29cc820d041200d34ae0f98b1094ab31b455e843d0d563b6a825c8f91ca92db63e69011862e341a52cca591b0d32b66e28cad191a) (q (ReplayFast.packedGroup 6 0x3fc45cd4e9982ae3dda7aec26b1eba3a626c7cc5914de355c6c78a82954b2c5418485f1180537ae58a826b1dda3d767048ca3000e33ca710c1e3102234fa523cced003e37c2776c4cf18053ad65df8bbb17663ad47ee8f531596364a5f4cba10c1a2fa27abc559161639d2777ceef1dd628244fe8dab1d5a357c3d28f57145a29046c590311f193d5e6e08f8d164a3d5a6a4cf4515323f72501c51300823e0a7adcc371eb53d565928f549ff3078c69f4ffd973e3ff263fc3651d8137b6640820b1ce53d6e1b28ef097a31ef45e84eab8ade3a4a562cc5315053b564c7868d19dd3e2e7c58ee695872b0c5628ed497eb2fd47558f5b1a5a3e32803c6e11ee53e8e6ab8f589d533b943684fad9f5a34ca591cfad16452cce5998bbc97a30b1c6754b3396662c948268bd117ca3aa48268bd1138e28b42a38fa29d5337a47548d2d0c3e401a599d04d17a22f9454b8b33200e37b463f8b33200e287c68f904d17a23fe47c88be519fe280c57d8b891a923bb468f8c7f1666401c6a48a1f1ff23e445c48a99205236b46c68fbb1502062c3828a4c9ddb37a46c58eed153240a46c68abd03162c947058d2d201628bc5188a4707f238447108d65114a2e247fc8f91153236b47dd883f0e0a2a046758f5d1bd633a47278aa51c9937ae3e68ca317123fe47c88a991b5a3eec41f8157209a32f45b48b6715aa001c6c48deb1ce225fc66f8d631aaa3e0c20e8d7e9bdb37b48268a97170a1e1c67b8d811b421b1a6f6cde9153236ec67b8721164a34b27cfc0091f3d3d765c48ff91f222a646d68fbb107e055c5a88d7f1ac601047c1841d1aa938865c48ff91f222a646d68fbb0e0a062c5408a1f19d63fdc710856f1afd35268268cbd17a23fe47c88be519fe280c57d8b89173e1f846a487e1209a2f447fc8f9117ca2e2451d8a2d08da402c7ae8e1116b22a645928dad20623eec3828ded1c0a2f146b24d499bd2362c7768a991b5a3eec0ab8d491c1634b48058a2f1462291c1fc8e11131e2d6469a80071a8635d466f8bb3177637b48218b891ff23e4454c8dad1f761c1450f825319d63fdc710856f1afd410e6b290430736358c80990349a93413465e8d489bdb29cc6bf4c7f952e370c54c8dba9a9331fc6a44e0597123fe47c88a991b5a3eec0ab8a971b76413465e8b6916ce28ec3c3846d164a402c67b8e112076410c4c787cd1ac634d40038d891ce22ecc5dd8cdf0736404c81a4bc5943e094c52650559b7e40f63de8ceaa01f1ed4686cabf1f113c36560843d07fd413654c904c9bf30bac763504d965a4132719c7ef1ec941365de904d17123fe47c88dad1c6637e45e88be5152e3c345928e0b2076402c6dd8fbb2052343467b85d7082e36346b2900f1ac640f46fc8f0d152e36ec6868cf7082e35945c490291ff23e442eb8d8d1c6641345ab905519460c5c5e28e0915d2347a5e2c00716be33ca81ed031207a35fa686cb891ff23e446d68b2520763eec0ab8df92052382c8058f0d199e38cc8268b5720aa2f445f28d0d1b1a1cdc6b28bc5206238146fc8f0d171240a47fc8f911a1a36344398fff0e6e3594719904d16ae41543428ded000e38246a88d1e9bdb41346f68b151a3d37b682a904d1c662d5c7868ccf1bf22e248148ff91f2234346c687371aca21cc7ff8b7f19421a1456a8ded1806341c36b810f1a263c1c6708e269c0b358c62f8a7b15552f1618b87cd1a0e2c5468f4d0d97123fe47c88dad164a3eec686904c9e1b2e247fc8f911b5a3eec6fc8b891ff23e446d68f0d164a382c81d9029178a3634702900b1afd38167028abd107e29d44cc8e4e978b2f145928f0d19ba2424719904d16ae2e247fc8f911b5a2d9482a8aef19c6347c58a8b9f1676001c3688dfb1c123c946a18f271a123b84574901719b22d8c5d98f311efe32146488cd715c6392469f8ce920ae35d481a869517ee31da59dd04d1a3e2c545e28b251e1a24247198b5717123fe47c88dad1bf241545e88be51676413468f8b15178a37e4592903b1c16402c5f28bd11e1a38cc6bf8e5d121238cc8268b5717123fe47c88dad1bf2415469a8ce9203a415c69f8619195a39946b28cd7202139768188e5d207a302a59dcde91a5a255480a90311a6a33a480e8e4919ae189459d4c0b9aca403c6b14bc5971237e4592902917ca2f44786883f12121dbc8268ff91f2236b468f86730d4a133c6c68fff1aca38145e28d2d1bd20a847328e470ca623cc69f80591a721abc6054bc59c0a2af44848955204e391c625877f1f3634fa795c64516553ca67fc8f91171240a46c68a750dde37fa752cc5f14f610847bb4e5d92463972786c83f01b2055c719904d16ae2e247fc8f911bf2415454b8b7f16d62d9c5778b251c1640ec8058d5f1b7640a467b8d1f1afe2c541848d0d1b1a2af453a8f0d1d4a001c36889dd1b8a38247928f291e562f147978d091e3a308c6d284c91d36300c5d18b7116222f8c7158b5f17763ac467081fb1c4e16bc1dd8a5917fe3dc46fc8b251c16415454b903b1b7633dc8268d1f061238cc5c48ff91f2236b441f900b1afe40a46868d8d157a3c345ab8ea51b8a13245b88aef000e3ca458a8e091d362c445e28f2f16fe2eec6708e2707762ffc5b38b6b1e4a2e8c6018be517a21fbc34290311aca30541c78d2d1cba37a27b8cd631ee2355c6e78b1b062e) (ReplayFast.packedGroup 6 0x29cc57a8a0514163eb46008eb51bb6356c6198a251f9a1bdc7be8f15193a3e8a7e6d03d17d63f3427c8efb15ea28145058fad180205b44fb8dab1d5a357c5b08b5d13ea28d45f78a251482331c004837f13ae30746138d5d1c8a32046598e77190e33642218e1d19463c4a77dcef11e7e054c25f8d57156a3d6464e86811df628946198f3f130e05b47dd8bbf17862d7c61d8a3517de3acc5438edf11aa062c67a854b1a9232f476987cd156e2f747a4832b1b8e34445ac8cf29dbf3ad47dd8bbf17662d845ae8bc316be28d45f78eb3144a2a1c7228cbd0e4229246a48d9509ca1f3476f8f49157a2afc64a8dc71aba205c70a4efb9c3a0fe467a8e4493df054c5684e0794e6289430f8e0718be27bc37b8efb1e2a355a703ce4519ea347a559cef102a533d66198a2503b2275c67a4c15982a3ac458d8e2a980b0cec2a78dd29bcf317c5554c1595ea28145058fad180e27c44fa89f7182a2c8c6d58ead1f6a377c5398af5140a282c7d68c0713ea27dc6d58a3b17de2f0c54c8fb51ab63ab46af8fd51f762efc5b08b2516ba29147598b3917c62ef45118c3b13e630046f38af5140a3eb460389f71b563ab46af89f51faa04a45398a3b17de2f0c7da8d5b177e2d845ae8b3917c62ef451189f31802328c6028af5140a3eb460389f513ee36ac7568d5f1faa2ce451d8c011a3e328c4fa8fb5177e2f0c5af8be317de3ab45de8ab302da3324651812914e627d47da8d5b177e2d745e18b6317c62fbc75689f3197a23ac7f486f71346381c78a8be7183a309c64082971cf635f45a88d49148633f2559cab302da33246518a7313ea3ed46ad8bbf17662d845ae8bc316be32ec51189f31efa40f472e8a4d1c1a3f346678d490f9a3b7c61c8ec31e2a355c7ac868117ba1ff40bf832b1b123ccc73b8fd90c1a01ac5754ab39afa2d447e84c059fbe148c5d186f7134601847038f151eb63bc479d8c1d187231145558d7d116a2d445a48c0517de328c0948cbd11d635245218e7f04a6335c72a8aa91ca530166f68c051a921e1c5214de79c3a319466c88711bce3ce46be869f0dee268c0308ca7116a3c5c5f38ab318a22b147bc8c1d1e9231147ac8e1919023cfc3408dc70a462d546138f8a9b6b110c73a8db5004a3afa532cda71bde2bfc0128b8c9f1739fc5a4cc850ffa05fc6d38ee71ed232cc4058aea9fa333cc791c00713ba369c6f78aff004a3c8a76fc7cd02da328c73987fd02fe0cac6c48edf1a12344473b8fd119e63dac3068b490d1a3e2a7beccc90dee268c78a8be7183a309c7e2cc81052e39ea67ece7f0ffa05fc67e8d8902e2389a67ecc850ffa05fc6c48f311176389a521ccb912f61a045ff8f5908ce1e8c5214d49952e352273dc16d1976355c7ac86811cfe1ff41958d891e663f6465f8b0d1f06337c73d4f2b8a46288c55f8f2a97cf288c0048c371de140f6539811320793a066f08e76a0972bfc0128d6e9e7311b47f44c5194e621c4817c46d1735379e62c8a7310e211b45cd8de71fd130564fb8dab1d5a30544fa89f71b56282c51d89f513ee36ac6e089f116462bd45028fad180230bc7568d5f177a288c81789f71b563ab46af89f518be3f547ee86f71e2a2c62817d02f1ab635f45928b5f1faa3f742a38c511346018470e8ef11e722d4465085231c0a3c1c7ef8f591a2e137c0c68f68a05f27d47da4c159bbe3052534cd1d144630ec4fa89f105563f6c37b89a314d22acc52f4dcf8a4630aa60ac9f51f6929462a38dfd1d42335c5288e27199e38ea7b8ce851d16171c58f4a3b9d5a357c51d8fd496231c145128b1094b31c146198a250c3e29cc7608b119d8e20b47224ba3943e094c5264f1d97762b2a808cc9d2021295e7498a5717353cbe6dc832a9817007c80c50118d023012565cbc317662a7c5658da0995b30bc511861f1d821e2c7634e5d94f23f6a54fc3c70d8e2a7c6c04bd599422bfa54fca9f17aa36b25fbcbd9107e30a427e8bf698ef1e1c3908fbc97ef266469c4c9198aa3242571ca6f02ae280a648c8e71c513dfe11e82a71fa5336623683f91fa52f465398bd0a0ab29cc66784f920a92b46289856b1f052b2e5658ad120312c6e59c8e0b17c53e1e7c38ee69e033c046eb8b1a96e32e045a18b7d000e37146d38f2d0992332c76a8b70a02f03d40418fbc9dc337a46168d2c9e4b37a448f8d2c9e4f2d0c6d38d511e4d37ee73189131d41401e62f8aaa95070e8c8038a8296770e647604f4d99ae38ac1e983370a9a3d345e4897b190239fa699cd770b5d3eb67d68a011a6533767728ba11dd1389e26f8ba91b6a2baa670ccd71246100c7cb90350612069c60f868d1b8a132473e4a0b83f616bc7578fa7141636aa783c87513ba39a263ccca116862fbc65e81a71b323e5c044903519ae248c07f8fdf183a0a5c267868520193f765398a1b0252151c7494fe994e6286c7f44e699cd233ca75aceb515a23f72793cb4315da369c7938c79150935466508d50945326e457f8d4b1af53bee6168a2d0d3e018477d8f39145135466a88a849a273da46a8c2df1995404e5cf8ee4a087133c6a1cca10d0a37da58dca0d140e029458d4fd187923f4269acb9f1c9528a67318ea1122628a271bc4371c6d2f1674288451d15381662b851f1d413146094887118a12e1662f8d570a3e3c5446d8ea09ce3216c28f8ff198b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d845ae8bc316c61c747568b151e2e35f46428ca71bfa1b746a5902d1dca196444a810717423e1a5f3cfdf082e2f9c6be8ca71cbe335c19b854d17fe30744bd8c811f153de67238e1d14e221c47bc89f51f6a356c5e18bbf17662d845ae8b63148a1c7459c8be31d5a336c4388a7117de3acc7a48f530e3a316477b8b4b16b6347c6e383091f1e3f7c3e68bd71956359c74e800d039a343c6118d851e6e13246ce89ee97af2af462c8a710e3a32ec5f787cd1e663a7436b800d1bae308c6c28ded13de30745848b0b00123f6473a8e7711ce337c5c98e2917ae357478d8f411dae31bc71f4ef798b221c45388bef14463cac64e8f5911ce3d5c7ef852317ce355c52588a302a63bdc7368ef099b735f46428b53194e336c7f8800d039a345c5b98e331a3e202c58a8c17171e2d3a7bccd491efe363c7bc8b4913ea3ab46af8b2517de35247bf887114e22f9a5a4cd7d16a6329c5a48b53177e37947828dfc96933f7c20b8e5f19ae0cdc2a68bff183a25ec6408b4917b9336e1848d1e9e0b345c0068ff09b3b36745858e7d063639da6b3c7cd06121c745818b0705822f743fe832b1192359c6c48f371e0a132473b8d9d0636336a7c7c4211eee3c6c2df8f8e9e672af438e8cbb16062c1c58282c117ba2fac3fe832b0dde21cc6c48f331cea3f6466f88e71c5238bc6aa4f5799561c7406987cd1fe200346118d8513de2c2c7ab8e7719be331c5c98e291aba3c6c55f8e3f18d631bc7a74f2b98b229c438e8bef14463cac38e8cbb01a61f347f886d7001a375c6118d851bda27bc60e8b09161600247ec8e751cee239c66f8b931c52357478d8abf18e638fa795cfdf0a463cac6ae8c8714ba054c7ad8ef1183a30e46f68cb31e5d391e75a8b6116ba2d7c38e8b3917c6328c5ab8cf3000e369c7238b57194633cc3688bef144629bc65a8b570e3a37ac68f4cb59fbe148c7958d5d190e144c2b58f8302a63d6c7788cb51839391e5b98d1f160a2c547ae4cb5987232cc7734efd957a175c0208e4c9b1f0cec2a78d92980b2af42eb8e4e9e2f2c544388a7113ea3ed46ad8b6116be291438e8c59173605341808f17180a3d0431b8d8f1dfa32d41608beb0ac60a8472388f30ca62fec0a38dd29b1f34ec36b8dd718b229c46c78f751eb232fc64e8fd697cf31645cd83011e822aaa6f2cccf10e229c422583df1a43371c5f58abd1a421e543778de49cdb31047364de59bca393a7e8cca11fa13c565df81991e2940b65a98d4b1a2e36d40068b071a75398628f8e609bfb2efc57f8def1e2b009460b4d4f96f235ba738c9f50cca0f4c6b889f71aee16bc7578d73138e3bbc59c8dab14762f8c5f78ead1abe2bd45028a0b1f5a30047be8bbd1ce232f45af8fd51f6a216c07a8d5b1c3a35245ab8d4f16be30bc5118a6f18be3c546fe8cd717ce40b26a7cd7d0472328467980071c123fc41848d1e97cf2d5c51185b901a63fc436b89e3001a07347818d091b0a344460f8c8d191e32647ac8d5702a62f9c7788c1d198e3a1c6a78e769fe3300c58a8d1e9a27063464d8d129ce330bc4fb8dab1d5a357c57a8a0514163eb460089f514762ce45de8a231efa2d7c5e18b61177e3f547da8d5b1ce227d47da8d5b17de2a645b08b5f185e3ab45de8a2316ae3fc45d98a991d6a2d845ae8b6316be30bc5118a6f18be2e147ac8dfb20593fc66be823919423fc46508bef17862a6475a89f51f6a356c5df8b6116be29146178be3177a288c532825d000e307c7b78d4919d233947ac8c571c0a1e8c28f841f0bba1cfc78c8ef718562f9c663837f183a357454b8cb3004a00cc57f8e6d17c21b7462185ed1ebe3b645368ef49fe33f7c2918ef10e7e38147ac818d150a0dc468b8dd713ba339460f8d489ce3387462d8a711a5e21c41808e711fe230ac7ac8d8b1972148c6be8fdf16a6326c0c68a6504ba281a672c18d140e283465c888119ca2ffc4d984671b32107c39f8ef91dfe2f9c5448cd4a05b3f7c2918ef11f9937ee68f85b919322d5c6178be317de2c542678dfb205a069c60f8d031dd937ee62f81530e7e3ddc7ba8ea11cc637ec66f8cbf1972335c5ff8a070f663eaa78ac8db1e2a379a7d5c25d1b1239d2816ca2317ce3bc460e8cc706fe35746438ba119663cc475c8f61000e0bb440b86b12059362e1808f41155530565ab85b91942347c77681cd1a222d7c6794f7d9efa30547588b1b1c55305660a8a2d13ea376c4fb8dab1d5a377c60a8a2d13ea27dc6d58ead1abe362c57a8a0514163eb46008a3517de2f0c54c8eb51f563eec5df8b5f1bb630cc61d8eb3177a28945208a8714e6381c6be8cfb04a6148c7788f3f1346261c25f8bd11c8a2ad465e861f19b229247758e1d09ca365465388b516a233cc55e8abf1e92001c6ae8dc71b4e0d0c7b24cfb93ee36ac7568c15145a27d46ed8a0b1f56381c6be8a73146a2ef47ef8cfb194e3e8c57a8a0514163eb460089f71b563ab46af8bbf17862d7c4fa8a3517de290466c87211c3a35245a88f23183d3e8e67a8d1e99f729cc5168cfb1dde187c67a8d1e9efb3df47588b1b1c553df657a8a05180e282c7d64fcd82a62aaa4f7c16d0f9a2f7267acc33144a33d472289a31de21e2c7794e0794e62a646198bbd144a381c2918ef113dd381e5de8a3516722f8c7ef8d1f145a27d44fb8dab1d5a357c6c58e071dd6) (q (ReplayFast.packedGroup 6 0x27c43828b2314e63df47158eb1141627c459189f71b563ab46af8b3516623eb460089f51f6a356c5df8b2517862d7c3828c15199229cc0ab8d571f3e3d6460e8c27193a3f1260acd7d1fd236ac7568d5f197a33647e88e1c9efb365c2918ba31d8230cc7ea4fd196a23f426bbcb1b1c563ac44fb8dab1d5a19941e98d711c162fbc4fa8fb51aee16bc7578d73138e2ef46c98f1d1dde408c7ef8ddf13ee38ac7588dab1d5a357c59a8b3114163eb460089f51f6a356c4f8896f1efa2c8c58a85b9099e30547158eb1141627c44fb8dab1d5a357c7be8b23099e2cd45988fad180216e461789f51f6a356c5df8bb316ba2f0c5b18b5f187625bc65e8ea31afa411c5a98cbd099e2cd45988a0b1f5a30042dc8b151b562efc5b08bc316be25bc1118d2f1c3a069c6508a6504ba001c1768f6f1a322c0c5828f69140e40b47ac8cd71cc134665a98c85099e2c545d98b5d16c634ec68c89e32026392a823cfd5150e409c81f9047183a0a5c78a8b53190a133c2dc8b15034e32848258a650dba40b400382ed1dca160c69a8f6e9e2b387462d8ac314e22f0c5628bc71eb234fc64d818d1e2a3f3c1e48d9e982b305450589f113ee36ac7568d5f1efa2c8c2678b3516623eb460085b9162a27d47da8d5b16be25bc0ab8d571d463d646818cb8982b35f45a98c15180638740068a711a5e345c7ea8d13123e2b147ac4cb99c3a34bc750c91f1fa9340e5ab8c991a06300a730cc571cc13a8e50589f113ee36ac7568d5f1efa2c8c2678b3516623eb460085b9185e27d47da8d5b16c22d7c511896f02ae088c5378c5f1aae3a8c7608f771d42398c7ac8cbf198e1e2c66f8cb919ae405473c8fd5088634bc7848e1d1932281a7bec9f50e0a32b47ee8fd49a0b2c545a98eed1a0a412a605d03518ba3dec5e38c0a9fa726e446f8ee8973729bc62c887117353fa653989f51fd233d47e94a3b84a6391271eca73022638f26c9ceb31b262a644fa8a3b145a376c4fb8f7d163638ac7588dab1d5a377a6c9cb3516622c6c6c98c009d672cd45988b1b1b26301a51acfad180d364e7158fad1d62282a7becf7d1b261c7451d8a3517de3acc4fa8a2d1bb630cc5de8a2313ee2d8c5e18b5d17662efc58d8fbb152e38ac7a48eb11ea636ac7568d5f1b1e391c70e8a331a92347c58a8309182e3df451d8a3517de2ef44fa8a2318662ecc54b8bbf17863acc7a48f5313ee2c6c7158eb11b563ab46af8a2d1bb6364c6c78e471c3a28cc6a484ff1f763ad468f8309162a29c45b08b5d0e3a356c62c8f2b16b6371c7c78fdf0f9a3a743e683091ace32ac7994e9d9d3a00340e68d0f1846361479b84c913de39d46ce4c179afa32145a98ca71bee2a944058c1713c53cae5388bef1e56316464e8f591566239c7ab8fde9467290451a8a3312aa311a6c7cbbf178628d45f78eb3152e3d247a98bb3146632f413585f11c3a35246c789551de5311e7bf8d8f1de73bcc2638c469567288c2918ab29b272c6c51d89f5145a376c33283d31ae227dc6bb85af1d5e35cc4e38f7d1c563ac46d58eef1d5a377c6c98bbf178628d45f78eb3152e3d247a989f71c563ac46d58ead1d6a3eec5d98b5d16c62d7c6198bbd144630ec4fa89f3165638ac75880831d9a347a595cd491a3e2c541848b2b17de3acc7a48bbd16ae35747ef8fcd1afa08e46508d031fe12cae70e8c5b14e2247c5954d039a0633ca6aecb57162a16e47e88eed1afa278c0e68a6f1a2235746798c8b1dc9364e4fb8e2b1d6236ac7568ddf197a2efc5e18a3517de3acc54b8f491ea627dc7158eb11b563ab47dd8bb318662ef45118c3b13ea27cc68f8b151d9a35240d383691c3a316c5388b2b9656371c5ad8b9f1b260c046c58dcf1afa3f7c11c8b5d16c6288c2638d8b1fea35f460e8c851e2a0a5c1e48b4f018239e26c9ca7118b62a1c5e38bc1158a364c2fa8adf1d9e30fc6264b2b94e228d45198abd1656053418084c71c323d0c77985f503b22f3c6c94ecd977e2f0c51a8bef1d662a5c7a48f531d6a3eec5d989f71b562ce46198bbd144625547678ecd1de638b46e784c71fbe39c426785b9162a3ab45d98b6116ba2d8c5af8d5b16ae37ec6be8c851e2a32846fe86dd1a96345c7728443001a1a246a74e719c3a363c5e04d4f9a762c1c7094b2b94e2316c5e38b2b178137ee5378d571bf63d6251dca3b1d622c6c7154ffb957a1cdc7fd4e758cb2351c5ee8ebf1616178473a4b2b83c6364a7c7ca7118b23e3a778caaf1c852ace5598d569f9b148c6178a2314de317c7788fcc9b9f30bc5118dce9abb288c5368ba1173e35746e3837f093a2caa51dca3b13ea27dc6d58ead1bbe3ed260bcc1717423b927e7ca971e8a353c7e74a3b93ea27dc6d58a3b17de3acc59c8be31d5a357c57a8a0514163eb460089f31efa13fc5de8e710e3a29145e18b5d164a2d845d98bbf1f763f547da8a9715323d2475a8f531ef22fbc5d98bc315322efc54b8eb31e923d4c4fa8fb51f7627dc6d58ead1efa2ef465e826b0be238746a48a711b1e407c1808f4317ce2d4c5ad8d7d1dfa371a5f3c9f704d6387465e901f10e229c45f78eb317863d244fa8fb5177e2d845ae8a4515ea28147d68c010e3a2ce45f18dab1d5a27cc5de8be716722f8c68f8ccf10e229c433986a51a412f9e5f389f704d638746d58d1f197a27d47da8bbf1766) (ReplayFast.packedGroup 6 0x33841af8d9898f3088c4918af91bd2346c696503f92de316c5388d2f1bd234b448f903f178e34fa6a1c4cf0d0a2eec5658bb316ba2d7c59c8b1b16a633045a38b4116862d145768ca11a8635440d38c790dba0dc46a58d171dca3c044ab89dd173e3d647b789db1c962ffc435869115e53f1e2ab8b9f1f8e3502803cb2d184a357c3d28eb31f1a2cdc5928beb2062401c6ef8a0f9f1a33fc5078f50966f30947598f8d181e35f47d08b37208a36aa64fcd75193e3c04101500782ae29bc8034fe398a63f8a7a8cf51145a2fd2579cf670dba2d748088d9f0d12260c7724f55965a30946af87a5138e3ebc5208f549f7b382c5968fbc9bcf29e46f34fbd984a357c3d28fbd1d662bcc5768c011f1a30446078af7177a2c945f58faf0e0a2fcc50f8a39185a2c846d58eb11c562f8c59b8f99171638ac5f18a9715ae2a648158b3716de287c8048df51bbd3e666f98a7d1f323a4c2b78dde964330b47598fbd184a357c3d28b2514722ef45798aed18022bdc7d78bf3143e2fac3828f8d181e2c6c7158eb116423acc58d8e2b1d622ef450f8beb0e0a30946af87a51f1a303c539856f1bea3a4c66788d504a6062c65e8fdf19763acc5f78bbd1d52347a65dcfc11c392c865908b8b17de2eec5658a99205234746af87a51f5e2ecc5ae8b5f197627ec5798aed18022bdc5f98f951f1a2d1c5a08b4516fa328c7df8a6b14f22a047d08d8d173e38ec5dd8acb17de333c46a82531a0138ee71d8cbd18ee33cc7cb80070da227746e287e11b4e3cc42648bed1c460f046de820b08fe2e947734e3b943e3e3467f8e3b03fa377c7a84fbf9a3a3e3467f8fbf143e2fbc0fe8a4d1d26333c46a8253031632f47548fde9f7f377c7a84b219c3a377c590500999462fbc7ca8ccf11aa094c0c58f971fbe40246c64d019fbe3e5c4758ea999462d947ca8b8b16822d145af8bbb15962a647cb90290f9a36345ac8d23173e33cc1e08ea8985b3acc7de8c251abe1e945928af315da300457b8faf17e62fac7c68c0f206230b45f58705177a287c7598c0f1a0236ac7588b1b1c5534065398d011f7e28bc7554c2d9a3a30b46d58eb11c562f8c6ef8b36985b3acc6078bbd185a28c47c68c2d14d629e47d08f27194204540038b5f1cd128c653e8e1d1d622c6c7154a399f1a28e46f48d2d145e28c437c4a39946e28e437c4c2d943e1c147df861f185a3b1c0ec8e44964329f467f8f511642295a612ceb3181e3ab46d58eb1163638aa755c61f1d561be27dfcead1abe1e946808f8d1a5a3efc6f48c250df12fae7598bef1f2a2e2c54c8fbb1b5930962a38a5783fa3a4a564ccb11d753ef67de8eb1163638aa7decb2d1f792c4653e8a2318660fe45884fbd9d66303c6d58fbd15da2b247598c0f1b56295c7598c0f1b563ab46af87a5138e3bbc6128d1e94af2c947568f8d19fe295c5168ddf1ea1295e7568a0f1bbe2fd2534c96f0e0a29f46328a2314d2413c53e846d14ad2c465888ec0984b29cc7598c0f1b563ab46af87a516722f8c5de8a2318762fbc7ca8f8d17162d1c5a08b5d164a2ecc5dd8c251596306454c8fbb20521c1441f8f9f207a30745f58c811d0230745398bbd14463acc7ca8c0f1e722e8c5268e0d1c3a309c667818b1f2e328c6bb4e819bd234b45438c331d0233d47608ff71c3a31dc66382ab13ae3f7c6138ca31f2e3b4467584f90a8612546918d3d1b1a32c46aa867f206935de6c685431a453ef668f8fbd1d622c6c7154fbd9d66303c6d58aed15923ef47598c0f1b563ab45de8a0f164a309460c8fbb195a377c5fa4fbd965a3acc6078dab15da2b247598c0f1b562ef47568d5f0f4a3e345928c2518323eec3828cad1fba3ef2759cbbb1d652a0e6298a829d030fe467a4eb3965a3aca713c9ef114a1f34713505582da288c3828f9f207a41545e48dbf112a0a5c6e681231d013c763f08d749c4f1ff40bf8d891c4d3ed66178ec09c93335c7244eb39d663ed468f4a3b944628ea6c9cabf1da13ed64fb8b1b1c563ac46d58ead1c1627d47da8d931e3a2ef46bb8f7d1bbd40465ae8b63117605c47724f7d966a2cc47158eb114163eb460089f71b563ab45f789f51f6a356c5df8b5d17862d8c5af896f1efa1c7458a901117de3df458a8b35166238ac7588a0b1f5a300438e8cbb13ee36ac75689f51f6a356c5df8bc316be25bc2678deb1c3a2b0c7158eb113ee2d7c5f78f7d166a2cc45058fad180227d46d58f0b1f6a356c0ab8de3193a355c7ac4de39c563ac44fb871d1bd6387462c8a6f099e378a561ca711afa2d4c6538a650ffa09745618c53158a2a0c65e8d051bee2c244f750119b2e40446be8c8516a6329c60a8ea319ba329c5a9871d19e63d740038b051bb1337670e8a7118a60e8c5418f7319ba2f0c18486731e8a2a647e74cdd9bee300c4058cdd13c53f3e7d48e211f9d3a8e65e826b1c3a3f165388ac4982b329c65d8f591586063412e8dd99b4e380a808cb351662282c7d68c010e3a32ec4fb8dab13ea3ed46ad8a2302ae29bc7fb8f0b187231146ab8f751eb232fc64e90111bb23f62561cf59031a3f626f1ccbb02ae3e7c7bb8c1d19be378a6f5cb571bd53c2e4fb8dab1d5a357c5e18a23187627d44b78cbd04d617c470e8c65173631647858fd518663b1c8138ac30bea34fc7e74f7d93ee38ac7588dab1d5a357c5058a2313ea))) (q (ReplayFast.packedGroup 6 0x35bc6f884fd13fe38bc7264adb9f222fbc53d856b17122a646d68ce916f62b6c56e8be31f222fbc2b58b89153236b46748b7b0d1a170c6b78bd917ee20fc57d4be397c6139c6b784fd1c5620fc04284ff1c5a27fc6f84e2b9ff634e41e78d0a95b73e445c48d3f1b592f8e5ec8bcb02ae2b966308ae497d72fac5f181571eea29ec5558c5f165a2b6a5f1cf9117122a647dd8daca0173e445c48a991b5a3eec0ab8e1118b2402a56dcb8717ca2c948184e0b9c162b6c5dd90349c172ecc5e54aef9f222e246278a991b5a3eec0ab900b9eea01048054beb97d62b2c6e14beb9eea2b2c5f58b2d164a40ea7bacd331ac62cb4592903a97d7347c7c88d3317122a646af90291b1a35fc7c88b89153236b45f58b9f16b63eec0ab8a6f1aae3ddc7ba8cdf147a32fc5968b251f222ce45c38b89153236b48268be515de382c8188be3202e38ac67b8eb103f616bc5948b5f16c22ecc5dd90350fee327a792cb87209a3c945f24beb970e2f9462f8b25165a40c2612ca7d14361c147da8e4513ae2ef260cc60d1ebd3fbe6598fee945332a46578a289b23286c1998e449e3b2e7c78e4a5398c622e45294d239946348a7c4cc6b05aa0dfc7c44a9f86fe2ef257dcffb1a15413e27c8d469633055c8278b18992329bc6484da19f062b445568dff1a1535166578b9d1a8937e63908df8971732cc5c54ab195623e12587cc2f1d8131ce2ed8e0f85c6383a6e4c37f186e12c46398dc8951b30dc0048c6d10ca2a32720ca7b00823902757c5b91a8d2bf62ed83cf1c813a6e74d8afd1805402e53d8f769ae729d43558fa4964733e45914d839baa170454b8d809f230f1c2e08a9117de3e4458d8d8316ee35626c1cbef1f222c6c6e88a971b052e1e54e8b871a6635ca5f7cbef20163abc0dd81e510813abe75780db09d62102757c5310cc206ea805d00b1d5e14c417c81ba9d5f036c3fc8840a01706ec2aa88409a6728041e98d711a66402c5658dc2a017382c8054d33953634cc7574a01959617047058b391ba92b2e5dd8aca93f727ec4f989a514022c3a5c3cb87152e368457d4b8795f62e1c54f4db195f62a5c5c38d8095f72bec6d88b1a946b2bd45028a349aa30b4c26f8d51033236427aacc8717423cc258dce0b16352e2e6408ee69d6728946198ff696372cb468f8b1b1d662e2c5928bef17762b2c54c90291eaa30646128bb316ba2fac0ab8a0f1dde3e547de8b4116862d1458a8fdf1f7a2c5458d8eb317162c945f78bbb153240a47aa8c1917662d745f5896f1dde3e546128b4116862d145de8317099e2cdc18b8b8b153240a44b78157141e3e5462c8a77181e3f1c5ad8ddf1b1a01042898e289f8f29dc62c8b1517162a648148b5d02ae3e545a08b451dda278c7728b9f1b1a01047c04b37966e2d4c6538e031f8e37dc36e8d8d197a3b9453f8c0b0d1240327efcfdf1c3e2cdc5a98e030fde1b7468b8ee5001a2e7c5528d8d1bbe3e5c4bc8bf698e32b046384e1f98b229dc555500d8cb24032607ca7718b22eec5658cbd0be23dec80d8f9696373acc58d8e2b1d623d5460c8b5f17d620fc0ab8eef1f7a32dc6078b43177a387470f826b194633cc00386d11b8a369c2648e03166e347c7048b8b17de2eec5658a9920522ecc5ae8f9516822d1458a90111e62300c5cf804d062e36347ef8a7b1ff627fc6748c29206a3e5c1788e7c9ddf2cb46128d5f0f4a271c7598f8d1dde3ef48038c251abe1e947598bef152e303c5de866507a62fac5928b471b563ac47158ad717c63f248158b151a3d40ae41f890912de088c68f8b8b1f2a2a646d6902b17722ec47588d5f0f4a3e346088c89099e1a145c58f95153236b45078b5316822d0c5a28b65194235448218fc70dba32f40d38d8d1dca3e5c3448cc11bbd32266f98f2518b6133c3428bb917622d4c5a190531b1a155c5cf8fc71a82322436e8d4b1a2e37dc68a82e510ea2dd47fe8e9f052e1fdc5e4903518622d327e4cfdf1a3e2e2c54c902b17722ec47c68c111f92408c51c8b8b1f2a2a646d6902b17722ec41b980d904462d4c7c68ca118f232f480b8f9706122dc456a8ce9131e1a346c690350e6e25e463184031cb23a3450b8c4b1d1d31e6650902314722e2c7ca8a991b5a40ac5dc8bb116a63e3463c8f97034e0c245b88ad519d2263c3468d8d1ad640d27e4cdf31e4a316c8118a3917163e5454c8dad12de088c5a98f8d20a631e46c68f97173e19cc7e484031b3e335c2018791206a33b45e44fc99f922be47704b479d662c945078c25168e377a777d0311dde2c9c8224d9f995240d2676c7f703ce32c46a2505394fe2f1c8298f7a998330a42eb8abd198229d458b8e4d19e2337c6768d9f0ca63922792c85b1e493fe653f8bc71ff23dea7e3cb4116862d147e34b479d662c945078d5b1f1a30946af87a5163638ac7588f5518322fac7de900717de303c5de903f1c3a2d1c6a18b151a3d350e1118d431a3d2d1e7ef8b47162a347a5a3cd1f204628e46508a0f1ab63e345dd8acb17662d745af822316a62d1c5a08b8116862d145768b7d1b3232f480b8cf31f2e001c1b08dc50612369c7968f311e0213246658b9f009a3d6476a8cef19c2315c1af8e7d1fda1ba460e4d99a04628e45078d5b1f1a2eec5658bb316ba2d7c1118b4716822d0c5a28aed18f23e5c60f800706c23cc4780804d1eb2) (q (ReplayFast.packedGroup 6 0x2ddc54c8a5f1b0637548198d86981b2a6454b8c0d1b522e0c7f98acd15a62ebc5db901899233ad40ab8fa119223d627e2ceb512de3f12629cc5303de40ba75aca991d6933266b88eb11ada2f244b58cc89caf325c4ee4e5b9cb62abc72b4e859966321c5b28b51183e001c3688da71a123b9c7428b1d17262e5457f8b129ba3144c7144d2796aa25ac26f8d271ae92e262f8895115d92ac65588e5695fb29d457e4fd397123f4a7e8cb891fa129965c48a6494172e245054db5971236d275aceb51ba128465c48a1096372ff458d4f0f97123c3a790cb891e4127e65c489f89e8f3d1c58d4ebf97123afa610cb8918413ba65c48ee8971b2e245c64eb797123ada6accd59163531d65c48c749dc72e247714fa99f5237426d5cb891b5538765c48e1c9a5332047f7807510fa3a125ecc6b11fe52ed658a8f549c1f02247074a2b94563aea60ccba1195e30625d6c9b91fe52f4e5d08ff295ef2e846598d7a9bcf356c5074a5b86863fca80fc2a7203d400e52d9002a04f30cc11e9026953b2a745768de7159d36b654c8dac981b30345488da895db2c8c67f8faf15da2bdc5f98bd2981b1b1c5668ad3181a2eb45da90189fe73fcc58d4bdb97b62f645c14a5b9ba2055c54c8eb49a8f05546a34b8396362a5c6d68b7917063fce6c08ff29c1b38345914d279a4e350252fcacd15a640627b8c87d05263dc261ac8170c1a3d8a579cc8516c62bca6a8c80b16a23542807cc6b0362403a50eca1d18692a0e5388a829c67329c5a98e32956f2adc52d8a5e9b0336042e04d7997122a6c5008d789d1305b47444e2793f6389a7eccaed1fb135162848d44982b2bb460a4b8b990e2e2a757c4cf1d5d29a65348d0a9ddb2c547764b1794ea2c5a7d2ca751f4938365398e0c999333246944c35986a37e2639c67f18e536465408d90984b16f46124ad194de2b4281eca1f207938f650f8e3c940729d45014c5f98be2aaa7cdcabb1f353f8e5388fe29f6b286c7da4a8596a22a12507ca0f1f5e27f47d85029977e40a281bc7211d8d33fe7d789fd206e33fa6eaca99152e37547f085c11fca2ddc5f84fa19d5a3e846be8f8d1f6535ce55d8d729ba3374458dcb1b17132e2468f4c5d98ba064c6984a27944e3b925c4cb8917562e7c67b8b33162a402c5a98c85209a32f45f28b6316ba2c945968acb1dca370c4f18e1118063c943f7903097132eac5cf8b33162a402c5a98c85209a32f45b28b2517121fbc596901716f6263c50a800716c63cc25c4cb6517562e7c5998b1520162d4c642904d197a2ba44f18b631dc92eae5d58b891f222a648144cf7966619cc67b4b33965a2cca5bdca99152e2dec6dd8d6e99ef2a645d58b8920523e425d5ca992016413465e8b7b1596370c5928bab19ee347c5de8b2d16662d4c58a83091766331439b8d6516da1a146d98eed079212d400681cd1c12320c5d38e4e998b2cb45998cc514ea2ef455e89991aa933166bf8cc49c9f402c6428be520622d745b08f251b7232847084d5595962eac67b8d1f06122c546e18b891b5a3eec41f8d551c9e25e419f8d651c1612d46d9503f9f762e1c81f4bab97562cb45994bab97562c945968d7f20752eae5928bab1a3e2e246d68fbb1596370c6e58d6509fa3ffc5658dc31b9635945c48dad1f7620fc6718f2917793ffe7ff86a51b8635947c9900b0fde2c5441f8a7516a6413465e8b6b16ce300c4f18d15133235546ff8a6c97572cb480b4dcb9596347c7c9900b0fde329c58a8b891b5a3eec1b98b531b86133c6e58db310d6335c44a8bab1c1640046368e8d18ba38445af8dea9f27402c3f78ca716a6370c66f89791f26359280bd04d17ca405c8184d93987a364a6d9d00b16a6413465e8db2a017402c5968b329eeb062c726500ba0163dd45bf8adb15322dfc5c48beb1d32333c5564e9997122a647dd8dac97d740a47c84adb95322e2402090291f212dfe3398d1ea017402c58a8d1ea017402c5bf8adb1eea29dc62c8beb1d32413465e8b5b180600346c28b6916ce384c66f8a7718b22e2454c8dad1f76055c7c04e999aca2e2454c8dad0ad63a647dd500b9712402c7c88a99205133165968b252075402e5bf8adb1eea33148054d2d9bd234b256dcacb1b852dfe5bf8adb16b62fac8268cbd16be2c945968acb1eda001c7048ae91a3d2b6e7088acb1b853e2655f8f889edb413465e8be516f633cc7b68ca3131e40c480b8d6e96ff2e245bf8adb1ee92dfe7c88a9920512b6e5658adb1b8638445ab8d1f17d6413465e8b6916fe2d9c5bd8b151dda341c0068d851e3e384c25d8e9695b72b2c6e18d651c222d5c5f5904d197a2b6c5778ad5000e38246018b151a3d2ab653d81571f062ab45718d0a955b20fc55e8aad1aa92fae7ba8beb1596370a5f5cbeb062e2e246b28b25165a40ec54c8dad1f7636bc6bf4b3994de144c7c14daf94de36ba6c1cb391b05405e5c390169f5f2e1c7d74d6f9ade2fba699cd331c01400659c9000a0632e1c8184da9967236a27c8cd8d1f2137a65c38de89ac734cc6b14dd5967237527e0cb871f813a9e6998ea69aff34cc6bf4dad9b5a3e426d7c15715a129b6536888a9fef288c7fb500398b229dc7bb4bcd9f2236b480e8d8d20062f3256dcce915b62b1c55d8daf107e3fec5de4daf9f222fbc53d856b17122a646d68ce916f613fc6d784050c4e) (ReplayFast.packedGroup 6 0x2d7c68f8f6906e2369c6eb80071fb233cc6128e1c9c1336c45928b2d1f5e28246d58af5140a282c7d68c0113fa2ef468f8e091bce298c54c8db11f7639545928b2d1f5e27f45048dab1c12379c7568d5f177a282c51a8a2318762bd45028fad18022f0c54b90291b0228041e98bbb13ee347c5378d311b622efc7dd8b25165a3ebc5048dab1c12379c57a8a0514163eb46008a3517862a5c8148d8117762ecc5b08b5d16c62d7c4fb8bbd1a3e2d5c6488cf3000e27747aa8b8d1b4a35640358a0d1f1240d2698ce1d18ca31647bf8f47178e3a846e0871d0d0232746988a99177e36c457a8a0514163eb4600871d1a3e0c245d98bc313ee33a471a8ac718ba20445748bca9a6334c45278f731a7e33c47ea8ac1192617d46388edb1be230cc7688c6f05e23fdc4b98d591d5e2f746cb8e290ffa35145e44a639f4232145a98239031a326c7b48df71737404436e4d4599be3fba71acbbf1b6233a438e830917762ecc5e18d3f19e2078c5238ae99f520bc45ad8b9f15d238d46a286d7084a30825e3ca991b623eec62c8a6f164a2cb47d789fd178e3dec5cd8d3f1faa2b845314f7f9b622a645928b2d1f5e27f480d8f7f1ef538266d88d871f762c945968faf141236ac57a8a0514163eb460089fd146a2f0c54b90291b022d745b18b5f13ee2ef468f8e09153236c45928b2d1f5e28246d58ead1abe2bd45028a0b1f5a30044fe8bc3152e40a46c08b5d16c627dc68f8a831f8a3d1c7508dc1180629e47d04e099c3a2d5c6488cf3000e1b447048f551d36356466786730612404455f8fa91e8e321458b8fa11a7e31545ef4c03977e36c438e8309190a2d4c6538c031bee1b5c4f1880b1dca2e8461049f79afe2c945968ad3141e27dc6ef8dab1d593f0e7dd8c6514fe3f0a7c8c0411f2129e672a8d569d4336c45928b2d1f5e27f442d8ea09aeb25e45fb4c91964a2cb47d789fd141e356c5dd8bb3194a328464c90351f4207e46484b1b96363e444c78d749a23355c6f34a25953229f42de8c0a99d723ac6518ceb1b623eec5de8a251a3e281457a80070da231d44d28d1113ee30cc6d58fa7164629e47608a93153e36c44d289f71b563ab44fa8bbd145a328c5b28bc3165a2d8450090291b02376c1e98d591bbe2e2c5108e2499d739546758b5914be2b947d44ceb96be33ca688c8eb19461c7458a8b57180607346888b5f19e5297e5af8bb31776297c7b54a219b623eec79e8e55134a28846198ec1173a29cc6758d1f177a0aac61d8a871da200fc4fa89f71b5632b46e08b111c3a23ac6638a41114a1f347c18db1177e23ac5af8bc31fa13e0e7d08d571f06379c66f8681160237844f75037a06e2ef2709cd41161a384a529cf3f185e294a81bcfbb1436255461990369d1732cc7454eb39d663eea5f4ccaf0d622fa27f3cd871fcd2a4e7dd8c3b150e28846d14ac99f7632a46428b2f1f3e30e45648bc8952b3eec6d88dd51952321454a8a9304ba1ff459a8b5d164a2cb45988b6114020f4c6b88f591b563ac46b68d1f177a37246d88bbb17662cc45ae8b3516c632a46428a95207a3e445aa8b9f19963eec54c8db1173e2d546bc85af16c22d7c6548c85134a202c7db8a0d0dba352c80882e51aea33a41908df3204e3f8c80f8b291abe3f52665cee31e421b742bc8eb9199605c45cb8d9a9b9335fc5698cff20463eb45678c01116a3d346e48bc91962320475d503d824a2fda7accdb1165a2c945078d5b16c22cc459a8b5f19523214549825d1d5a3e9c7d68c01101628347ac903d1b0e3eec7568b2d164a283c5dd8bb3157230a45de8ddf0bae29d4551503d9f222d5466586dd1a960b9454c8f3d14020f4c5968b25141e2d745b18d1f177a377c5cf9011150635d47728d9b06422c540618e1d164640f47584aa39c9a2c5c5518f9b1a7d28363d48a0c975f358c569cdb1166a2c945968b31180e33fc7d64fa1965a3e82771cdb1166a2cc47714acd9b623eec7d38dc11f6a2c8a6d4c3731f75361e41f8fbaa06724247dd4dd585163eea6c1c76f1f7530362288fba9ccb03647dd4a9992de3eea74ac6791f75390e3f28fba9cab055c7dd4f3f84463eea79ec7051f753cee79d8f3d1e7e39547218c37185e1ee474a4e7798b229dc5554b079a762c1c73b4a5f8d1a40d2629ca7d18a531fe61b8a1b18fd3dd655e8f7498db0ebc1b980d911f231b423b8e5a96ef0ebc63086c11f092e264478b889cb3058472c4b1b9e8e2c6c5bb8d809c6b38d47f8503da07a36fa6d8d0291b613e6e3298f9a9707297c5c1503f97062cb481f4ff99ff22e0a523ca4717052f3654c8bcc9c17382c5c15053a0a62e0a605cc0b17052fde5fb8b82a06b40d45c14d3f9a7e2e0a80dd01b170530a66148b82a03b40745c15029953240a25e5cbcb17053eee7dd8b829be337c45c14d1b8106346a718c6191c621fd47324c938bea31a46494d2d964a2cb46964ad99532007c0c98ad8961f16e45ab8eec97072a643638b8297b7288c5ed8f9f161e2f2454f8c0d07a52f6e54c8bda9807300c1848d1e973b347c4eb8bbc9a5f05fc5ee4e8b80ea3a2a527cf7b149e3dca75aceb512de34ba6f3cf59165a379a5cccb99173a3fca763ceb512de29c462d891f1d8e2b847bd4dad9d6a055c5378c5e96f3205c6ba4da194f615ac41f81571b4134e627e85031a7130366068b791b5a)))) (q (q (ReplayFast.packedGroup 6 0x2d744bd8a451712329c5c5817f1cfd2e265928b2d1f5e27f46bc8fa11ac637cc5c48d2f1d2a31146208c811af216bc5928b2d141e2d845ae8d0917162bc46538c9d1a3a35f45948033074638da564c9f918023af47d68ca71ac633fa6f6d035195605046588ded1caa2aaa6f6cded190a2b2475e8db91b4e31d4781832b091a04745228e7f1a3e39cc584897b1c062c7c73385431d0537b66d88cab164a2cb47d789fd17862a5c8148d811af22d845988b5d166a3e846b18df319fe3dfc7d68f4718022e245228ded02fe2e2c7f94a45965a2c9438e88b51ac62bb25c1c9f71f7636a47328a0107a635c45d98bbb170635e454b8b31166a291450d8df314fa2ef47228db1153229f45d98bbb19b2302c7f48d1d17862a5c8148b31166a27ec54c8a7d17662eec66c8c0b0cb23fa468e8a1f170629144d2816d13e227cc61d8b111f862adc7628fbb14d226927e1cfbb17862a5c8148d811f86364c7d48d471ab127ee75b8be91fe539166b682531c8a3f041fc84e308da27ec67c8fad147e3b146038523165e312c6228ad91d623eec50f825314020f4c63f8bc90a462f0c54b90291b023d1c6738f3b19be32c41789029152e2f0c68f85431a523fca56cd03515b20ebc7788e6e9c8b3cf41298a1f1c892c465888fba99b336c47f48b25165a3ebc4fe8d7f19b13fa672a8fbb1d622f0c54b90291b0235e42d78a0107a62ecc5dd8b8316622cd45228fe91abe38f465e8fc107f2138c23689fb19f23eb47a38ec51802301c68f8d57177e36c454c88a5166a2cc47d68c0102da1f346bc85af17662eec5c18a97178629146538e2716121a045858b291b6a3f8c6a58ad91ece21ac7054d579ac6355c82a8c9d165138f654c8f3d1d6229f450083d317762ecc6058e3d1b7e36c48148a9716622f0c59a8d1f209e3adc5f48ff2a09f19648148a97178605b48278ff29fd336c479e8b25165a3ebc4fe8ad319b23fa468f4a1b93ee28041e98d711d5a357c50d8e4314e640947dd8eb11b623ab459a8b311f4e3eb46008b25165a3ebc4fe8ba31f42390c6538d5f15a628041e98d1f20aa2ef2812cd6d177a3ace79e8db115a62c945968faf13fa3aca721cb25165a377c5074ba39d5a2c945968a0f177a377c6d88e5513ee3eec7588a0107a63ab46af8ad31f4e2cd45988fad180235c45928d5715a2379c6b68c9d20aa347a759ceb317463f52568ce5515a1286e79e8db11f763ab46af8ad314362c945968faf13fa32f47218a73204a39147ea8c33173a3b02721cead164a2cb46ef8a0e9d633ac44fbcdb11e7a347c5de89f71c8632f454d8dab1d5a357c5058fa713ea2c8c5928b2d1fd127d66d88e5513ee2a6c6d58a0b13ea40cc7d08a6f177a288c7568d5f1c8632f45e38e1d04d6317c6e050339b623eec8198d1f162a2a6c6d58a0b13ea3ab46af8e43197a2ef45a98d1b153236c45de8a0b144627d454d8dab1d5a357c7218cbd13ee29c47e285f11b8230bc59f8eb5021a3f547638d3e9f8b36c47dd8e43197a27dc7e28a7118ca2ef45028af51d5a3e9c6af8fad146a300461d8a231b462f0c5928b2d2052283c6c08d5b1e8e30547bf8c5b1f71346e70e81a704d637045e18bb317762a5c8148d811e8e346c7ea8e311b6240a454b8bc315ea281454d8dab1f4e3eb46008a091b622efc5e18a97205236045b18b65190a2bd45028a9b1b563e9c7d68c01177a347c8088ee51fa62e843448bd51dd235646d38d511529282636e8bad17a938c681a9057011234fc46c8e3094172a6c6d58ead1abe2b4a721cdb11532390c4fb8bbd1a3e281457a8b5f17862c945968a972052282c7d78fad141227f46008dab1d5a357c7048b4b162a05c41e08aed14e63f746e08dd71caa3eec6d88f3d164a2cb47d789fd141236ac7568d5f15da3f746e089f714e62ef45058a3514462f0c54b90291b0228041e98d1f1aae298c7f48f9f1bce3ea466c8c9d1c3a40dc7ea8ba31c1a3d1c7e58d229baf3e8465388b5206e375c7ea8de70252314c3d18e1d19e6001c6d38f65150a296c65f8fa913320ce2704cdb11caa2c945968faf141236ac7568d5f13fa27dc7048aed1fba37046618ca7193a34447d04cc39caa2c945968faf141236ac4fe89f719862a645df8db1164a2cb47d789fd141236ac7568d5f1c122bb481b8fd51fba370457a8a0514163eb46008b5d17862d8c5af8d1f116a375c6f38c531c3a2d44679800706c2369c7aa8a8510163082661cfa11aae379c79e8db1177e3eec66189f7164a2cb47d78a091b563ab46af8e0915da2bd45028a0b1f5a30044fe8a0f1ab628d45e18a97205236045ae8b6316be2ef468f8fe919b238745318fa916b233cc00389dd1eaa2e346d28d5900d63f641bf8fb4a06f36c47dd8b25165a3ebc4fe8a091b563f746e08bbd141628d45118af5140a3eb46008bc3152e40a46c08a0107a62d7c4fb8d1f186640dc5888eb31d823e7c7a38e1d1f960dfc5108ceb1ab238947d08c810a863a127eecfbb1e7a36c45928b2d1f5e28246d58ead1abe27f45058a3513ee2ef452cca591fba3f52531ce55140627da6ebcf3d1b62330c4fb8a73164a2cb47d78a091b563ab46af8bbd141628d45118af5140a3eb460089fd031a375c5a88b551c3a3ea466c818b1c89375e6d88fbb164a2cb47d78a091b562bd45028a0b1f5a30045078d5b146a) (q (ReplayFast.packedGroup 6 0x40a46c08b6116ba35646598db91d7635b468f8d7f1fde3f9c52d8fa89c8336c475889f714020f4c52a8bc9165a2c947378cff1abe3e9c6b88bc3152e40a46c08d790b5e2eec5d98e41196235b464e9029152e2f0c5508ff2993b35646598db9189e328c64e8cab1be62ca481a8a77086e3dca658cbc3152e40a46588aa11fe532c67dd8cb11b623ac47328e5514020f4c52a8bc917862a5c8148d811ab232cc6438e41190239bc7d38d7917762ecc5b08b5d1732400c6598c8719022d845ae8cab0a123aec7f78ad11a39400e81a8a3d18c2347403a8e6b0a46400c5588df319ae18946518d3d0a863d1a658cda11f5139064fb8a0107a635c47208eb114020f4c52a8bc917662eec0fc9035196232ac5e18a97205236e47f94e418ad635b252acfbb17862a5c8148d81152235646438d1f174229547cf8e6b9b622c945968faf16622d7459a8b63134a301c7908bf316b63a2658a8eb898db3eec6308c6c999f26d469f4a559b622cb45928e6f19fe2eec5d98fa914aa36c47d48d1f199e2cb45928e6f19fe35fc6d889f717862a5c8148d81152235646578abd17422cb45928e6f19fe28041e98d711cae3f9c4cc8f471ada0bc430686b11ebe3a2252ad03514aa35fa744cd8717862a5c8148d81152235643588caf19562c945968faf16622cd40bf86dd08560bdc404852d1d1239ac6008ce917e639047194a559f76361c55e8a550cfe3c4e57e8d3e999f36c44fb8eb11cca2cb45928e6f19fe28041e98d711f5e2f0c54b90291b022cc459a8ccf1e2627dc7dd8bc3152e40a46c08e6f14020f4c6b88a23186e00246c18db1186e27cc5968b251cde33fc7d78b31166a304c6068fbb13ee361c5d98bbb0962002461b8a23199e28041e98d71185227dc7dd8a0107a635c42258ff71ad930a67d48abd18520ffc63884cf1a7e35b419389791a71304e6098c011e1a37546068fbb1b0e2ecc5dd8a8d206a12c40048a23199e2f0c54b90291b022a446ac8abd18520ffc6388ba107f634fc1938c051c8229ac5148d629e1b3ea468f89f71f7628041e98d7102aa3fdc6b64d839e8e360c4fb8fbb14020f4c6b8896b1fee35b26c1cfa91b0622947fb8d6c9b0730344fb8d871d62360c55e8ccf14020f4c6b88d1d1e1a3e747f38a75133234fc6968d6d1e6a26b45548e511b7d3c4e4d28c0717e63c4c5838d7e9e2734747898f471cae3ea4225859d1ada36fc47c854d0b52394a72bcd8717762ecc53a899918523012513cb2516ba2d8c5134e339c66358a737ceb114020f4c5988b351f5a301c7378e57179135f66f98fa09e2727dc50083d31ae21d9c0698f129d131ac47444b0793ee28041e98d71099e19cc789cd6d1fce3ea272bcf9f1f7539be4fb8bc3152e40a46c08e6f1ab2321c5918b3516623eb4600871d180e28041e98d71164a2cb45078d7917762ecc6408cb31cae3c4c6278ca7193a32ac81a8b071caa2c946bc83af1afa400c7c28df306a2379a6becb25165a3ebc4fe8d790b5e283c6be8fa1165237cc21b8f7314e23a9a583cd6d112a24545838e55164a2cb47d789fd1af228f47d08df318ca29c475e4b079a3a2c1c5358ebd1d4e31946f98dd09e272c8c5e18a97205236047378d59190e32046598e57166a2cc47d68c0718023c4c5358dec9e2727dc7588c8116c22d746598c871e26012424b891114020f4c6b88db91ada2e2c0bf89e31d761c745e18a97205236045d98b2516c63fc42f88f47082e3d346698eb11cca28045dd8bb31aa5334e6698bb5151d3fc67588e6519021c745008bbb17663fc47398ccf19ae354a583cc8716ba2d8c5d084cf162a3c44772844313c62c1a6a9c14102f640d46a983af1cb1395e5b08b5d16be2d5c1358ca31cae33ca737cbc3152e40a45508ff29ba339547568b25165a283c0fc8c611ba2377a75ecb831bd936e66d88c8116c22cc45ae8b35190e36e44fc8ebc9ee73dcc00f81931a7d3dce54c8da91ee639bc2b08c691a7d37b67588e5513ee36a46c38fbb144628041e98d71164a2cb47d789fd17862a5c8148d811af216bc5078bbb17663e7c5e48ded1ada22548078c5902da3c0c6278c9d195640d46648fbb1b622a6474a8bb3177640d45118b25165a3ebc4fe8d790b5e283c1bf8f8918d63b047d08d7d1ac634346208c331be62ca47ea8c0b03de293c525848b1ac133266ac8aab1f4235f46b18df316523dfc21b8f4719923ea455e867f02023e9471c8c091c993c0e7588fbb14020f4c7cf8bc917862a5c8148f0319663fca781ceb113ee3eec50083d31ae237b46b68f9f1792403c62c8bc3152e40a47f98db982da22546408b6116ba321c48a8b8b1d7a36e40bf8f03023a39fc6688e8698b336c472a8b25165a35e45988b3518023eb467f8fa71ac637cc62c8aaaa01f36c46409029152e2d845988b5d17862cd46428ca7201e2f0c54b90291b4e32cc7f94da79b622efc4bf8ca7190a22546408b61165a2c945ae8bc31d7636e47898da71b122994195848d1bde2d4c6e68d1f1d7e399c4528ba8a01f27e475e8cb31fe537b67dd8eb11b6228041e98f9f179232045dd8bb316c22cc45968b2516ba2cd42918b2f188a37b47dd8e551cca36a47588db1188a312c6408bc3152e40a46c08a0116c22cc45968b2516ba2cd480789ff1ab20ebc6438cb31cb6335c312801d1e8e354c5648c8116c2) (ReplayFast.packedGroup 6 0x40a454b8bc31fe600947f38d6c957b361c5a98a911f522c945968a0f1af22eec5d98b5917aa3edc5de8df3206a2af47568ddf0cfe35cc7894ee39dc63c8460086dd0da212cc7d68fa71be632847b78c1f1e8e392c5d68f650d0a35b46ba8d1d1d123fca533ca6716753f9e7dd8db11cde2c945968faf13fa2ef47f390231afe2b3a5accb53190a2f0c54b90291a2e3fcc68f8e8996ba2d8c5d08e8895232a445558b25165a3ebc4fe8d7916b22d546be4ad38c3e3f527a5c9f71f763cf46d88a0107a635c47a58d1d164a2cb47d789fd1cde2b3c52c8ad29523347c5de8db117862a5c8148d81152235646438b99155639bc5928b2d1f5e27f46bc8b3116ba2cd45b18b5f1f3e36c454b902917322f0c6c08a911ab22aac7378b25165a35e45988b3516be32dc5a7898313f227dc6d88eb11f762d3c4c18171196e2f0c54b90291b022a446ac8a0107a635c45988b35204635b440b8f0f1f7627dc5e18a97205236045488d5914020f4c6b890231ada205c5cc8aab1cde2c945968faf13fa35e45af8ce308860bdc6c28d4b1ebe323c7838e6a99c73eec4fb8bc3152e40a46c08a911ab228041e98d71204635b440b8b9919c62aac5928b2d1f5e27f46bc8cb31ec235ec4468d4b16f2384c6b18fa115da37cc80e8a5316353c3e7878af7200a2f224fcc9a5180e2ebc79089f91f5a296c70d8fa7191e3c1c6f94f9f9b822b3c8188df31ac63eb46508a5b18022bfc36e8d171dca2c547834e1389be384a659ceb11f7628041e98bc3152e40a46c08a911ab232cc7cf8bc8969f36c47dd89f7196e2f0c54b90291b022a446ac8c8717322aac7378a0107a635c45928b2d1f5e27f46bc8b3116ba2cd45b18b5f169e3b9475c848d1d6e1b7436889a5204635b430688171ec2323c7348e6b95fe35f265bcfbb1b6227dc5e18a97205236045488d59190e2e6450083d31ae22cc45ae8b3516c632dc58a86731cd62d3c81181cd01823adc6b6860d102e16e46a74aab964a2cb45078d79155636b452e8e551ced29766f98ead1bbd36b66d88e551af22aac7378dad1b8229746f94aab97862a5c8148ff31caa3ac46d88bb317762aac65290351cde2c945968faf13fa28f46858c8d199e2f6c6bf8ace999f35fc5694c8d93ee39546d88bb317762aac652903517862a5c8148a3d1a3a323c6468a0107a635c46c08075199e3d1c2a18b771caa36c45d98bbb1556329481a8bc3152e40a451e8d1d1b0201d46678f470a862e8464c8c8f191a39bc5928b2d1f5e27f46bc85af1ee230d47d48a7b18be385c7f18ace96ef35b45bb8c4f1422244424b8bc5163e3a2a627cfbb1b6239545d98bbb1556329481a8a3d1a1607e464c8c4f1cde2c945968faf13fa35e42d79023159e3e147f1c3511fc5333e7dd8db11b5239545d98bbb1556329481a8a3d1a1607e464c8c4f1cde2c945968faf13fa35e42d78ccf20ae34fc7078acf1abe2ca41a88f84955727dc72a8a0107a635c45e18a97205236045558d0b1a3a2a446ac8ba11d4a2a746578db11f763ac45988b351e4226945e18a97205236045488d59190e28041e98b6116ba3fdc6368c39179232cc64b4caf9ada18346578cb31ec2205c5728fa8995f3ac46d88b31166a2a7479089a51556342c7378b25165a3ebc4fe8bbb17662f6c6bf8ace953b2aac68e8bc3152e40a46c08a911ab22e846438b5d16c62a745ab8e889d4b27dc72a8e6f14020f4c6b88bbb17662cc45968b25166a40d47528db117862a5c8148d81152235646578aab1a3a2e846438b31166a2f643068be91ec628ac2c18a9d1d5e3ada752cd6d1d4a3eec5e18a97205236045488d5917662eec81a8caf190e2aac6858b6116ba3fdc61c8da11dce1b4462e4ea5934a301c7718fad0da240c47528c5c953b39546d88aab1cde2cb45928d7f15392aae4fb8e5517662eec5558c61206a28041e98d7115a235b45e18a97205236045488d59190e32bc59c8a031f2231745e68b591732001c3688c35144d395e72b8f46945739bc5b08b2516ba28aa5e6cbbf16ae2ecc5dd903517b240a454b8fa9179a31745cc8ddc955739545378aaa9bbb112c6ee4fe39652357a62ecbbf16be3ea45e68b591edd39be7378bbc975b40a454b8bc31759339e54c8ce717762ecc62e8fe319e2291a667c8d9199d2f668148a9717862f62737ceb11f7628041e98e6f194e32045e48b831f3e26925c1ceb11b62361c5c18a0107a639bc6538c8117922f0c54b90291b022cc45968b25166a2d7c7718c010da23eb467f8a5f1b623eec79e8b2d164a2cc459a8c011f5a33fc46a8a1d1ed62e1c63b4f6b9a6634b252fcf4711d6307c52f8f6b14d62d445ac8ce91ac63ea40fc8f7497073eec7588a0107a639bc6538c81179235e45c18c651be63ab46af8f9f15a5329e72a8b25165a3ebc4fe8d7917762ecc6278ca7194632ac5c1903514c231946f98fa103f23dda640c9f71b623eec6408e6f143e28041e98d7116c22cc45ae8b351542321c6598b8b1b723aec3688d6d18ea26942918b2f1632312c6248c45170633cc5358b511ac63aca679cf3d177e36a45e18a97205236045af8c1f19e63dbc7a38cbd19d236445e68625154d2a865e18a9720523fca737d029152e2f0c7378aa11fe539be75889f71b622cb45928e6f19fe39046b18ca7190a28041e98a55179232046b88bc3152e))) (q (ReplayFast.packedGroup 5 0x2eec5d98b31166a2b3c8188d5f1ac63eb46428b53180208e481a8db1166a2cc45968e6f164a40c47d68c011e7a2aac7d789fd159e358c5a98bad16b23eda81ad035180e29c46738c0b165232f464d818d1bee3da45cd8bbc980f36c45968e6f164a3ebc4fe8d7f159d3cf65de8db11e7a27dc5df8e6f14020f4c6b88b25165a3ebc8148a9717762ecc5988bc3166a301c6d889f715323cf45df8aab1cde28041e98d71164a2cb47d789fd1af216bc5dd8bb316622cd453e8fbb164a2cb45df8c2515da2c8c81f8d7e94fb2b3c8188d5f1ac63eb45918c0114fa2ebc51d8c0b1ada2c445fc8de918a62ca40c68d4116aa3ea40c58d329a8336c45558b25165a3ebc4fe8e6f159e358c59a8b3120623eb460084df175a40a454b8bc31a823fcc60c86dc980f26946038eb71f5a2fcc8188a7d1f82289481c8d6d17d23fca5d7cbbf1cde2cb459283f908da37a45fc4bbf9f763cf46d88aab1cde2c945968faf13fa35e45df8baf1ac63e845678df3152229ac5ab8aed1a3e2ef46568fb49523347c7dd8f3d1b622c945968faf13fa39bc5558bbf1ac62b3c5d78a911f522a046d889f71f762f0c54b90291fe62e846438b3516622cb45928aab177e358c67f8fad180235e47d789fd1f4237cc7378acf175e2a447d48a0107a635c46c08bb317762d745b18b151dca278c5fb8db116c62f0c54b90291fe62e846438b5d162a3b944f18b3516622cb45928aab177e358c67f8fad180235e47d789fd1f4237cc5488fa91b02283c5878bbd1d4e069c72b4bf79ada25e48118d0b17ee3a6c7a34a8195da2a047da8bbd195b32b47ed8fd49d370c240d38e9a977f2efc79e8fbb1b622af44d28ee31cde2c945968faf13fa283c6bc8b51177a37cc7568fa71b82357c6ef8a5916452efe4fb8f3d177e36c479f8bc3152e40a47f98abd134a3b8c5488fa91cde28041e98d71164a2cb47d789fd1b0235e45dd8bb3159a27dc6c38da91f762f0c54b90291fe626946428e6f14020f4c6b88bbb17662d845968b2516ba2d7c6508f071a2e2f5466f8bad1722009481a8c971ada30e45978d0b1ae634fc57e8db714ce31ca566cdf31d5a3e9c6e08acd1abe2c8c6178cc714263d2c5d08a29206a318c5298f471a6e35b401288a51c261b746a584431602335c51b8a5099af335c7ea861f1cc5384e0128e1315fe0bdc6478f5e9a6f3cf46d88b25165a3ebc4fe8d3715a6364255ecdb11dc639bc6bc8b31165a2c9459a8b5f1e4230047d68fa71be632845a88f069dc736c44fb8c8515223ea450083d31ae22f0c54b90291b022ecc5dd8d7916622cd45af8b531dc62a447d48abd13ee269450083d31ae2) (q (ReplayFast.packedGroup 3 0x2eec5d989a5047235fc4fb8fbb134a39bc50083d31ae235b454c8f3d04722d4c5df8e6f18b62c545e18a97205236045dd8bb3099e2f4c7768d3b197a2c145e08c0b1ff233a480d8bad1f52349c7a34d6d9ada408c5de4d7f9a16408c6bf8d6d1efe3a842678bd31e8e302c69d84b5175a32a45828af29e433c846008eb91f5a2e7c7d4905310b6247c6964d639ac63dfc7508f4718163fe47bd8fa919d22e7c5ad8ee51e3a0b947888c871fe53b968148a97178614247f94d27973e349a5e9cf3d16a6321458a9029152e2d745e18b6313c62f4c7724e6f9b622a6479e8b15177e2aac7378b25165a3ebc4fe8d790b5e) (ReplayFast.packedGroup 2 0x1a3e2efc79e8e6f153229ac5388a7f1a1632dc7d44a9995322efc7378c5b1e7a2c545558bc3152e40a46c08bbb17662d745b18d631b622a645df8e6f18b63cf458a8bbb17662cc45ae8b3516c632145a98f211f7627dc54c8f3d16a62efc7378c5b162a2aac50083d31ae22f0c54b90291b02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80040000000000000000080000000000000000000000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80040000000000000000080000000000000000000000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3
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
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j3.mpr trivial)
  exact peel_all [8,103,174,187] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b4,b51,b87,b93]) rfl
