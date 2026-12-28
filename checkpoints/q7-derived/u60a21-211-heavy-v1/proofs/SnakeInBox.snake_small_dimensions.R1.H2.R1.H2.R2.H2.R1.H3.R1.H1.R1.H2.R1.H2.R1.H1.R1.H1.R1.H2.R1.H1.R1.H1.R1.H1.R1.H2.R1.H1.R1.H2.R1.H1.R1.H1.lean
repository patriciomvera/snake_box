import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 817101480593356630685620125706)) (leaf 48856629288)) (.fork (.fork (leaf 49796268086) (leaf 46574649350)) (leaf 4555235))) (.fork (.fork (.fork (leaf 4407763) (leaf 123709622395033)) (leaf 48934106603603)) (.fork (.fork (leaf 44) (leaf 141304224768237)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 17044242358287)) (leaf 80814775779332)) (.fork (.fork (leaf 51407077454) (leaf 55040553)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4260137) (leaf 1109252612881106658073752371264)) (leaf 58384685)) (.fork (.fork (leaf 129207986053219) (leaf 140204577906811)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 16512123694669062235)) (leaf 16079778123998781467)) (.fork (.fork (leaf 53017886822) (leaf 53331750395921)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 4538837) (leaf 16223858129850556443)) (leaf 107211175518211)) (.fork (.fork (leaf 136905775308983) (leaf 53332287348761)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1208304440340565946931072008296)) (leaf 135805189939383)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 124806046703747)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 4473335) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4440549)) (leaf 4506001)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 53221707)) (leaf 56138415))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 95118829920301)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4374789) (leaf 99517815234611)) (leaf 54172095)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 116008879808643)) (leaf 434515632827)) (.fork (.fork (leaf 4210971) (leaf 4260209)) (leaf 5218911))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 85222151577731)) (leaf 469282267927)) (.fork (leaf 68727597867061) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4456855)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 107211712913411) (leaf 131405666967751)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 84122774184073)) (leaf 123705863954577)) (.fork (.fork (leaf 123709890896077) (leaf 1030033818471898054197563752480)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 945862961526514563876414799934)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 99509896388629) (leaf 53332555702301)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 55630449)) (leaf 52231030431771)) (.fork (leaf 112711552868493) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 132506252353743)) (leaf 130)) (.fork (.fork (leaf 138003407790235) (leaf 4358445)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4211043)) (leaf 55253571)) (.fork (.fork (leaf 55269957) (leaf 437468783299)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4211027)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 53205321) (leaf 125908377215173)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58384753)) (leaf 629)) (.fork (leaf 4424133) (leaf 16512158879041675419))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 125906229502117)) (leaf 141302345244833)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 15971647750865510403)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53331750363153)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53823291506) (leaf 657)) (leaf 16223910910703919227)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 62127843434569)) (leaf 457066963705)) (.fork (.fork (leaf 55528894341157) (leaf 43433863536647)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1257824460501553204927940493436)) (leaf 88520954929301)) (.fork (leaf 16079734143533146123) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(monoC true 14 7 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53188935)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 35738356211743) (leaf 128107668906181)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 54139323) (leaf 53385567)) (leaf 4260193)) (.fork (.fork (leaf 56187573) (leaf 1105924)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 467671458581)) (leaf 35737416605737)) (.fork (.fork (leaf 141302345474209) (leaf 1208304440598833875863278780520)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 4456857) (leaf 4243717)) (leaf 4473241)) (.fork (leaf 18143888236565) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66528440148023)) (leaf 123709622493385)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4563499)) (leaf 4309293))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 762606125262424593148619816980)) (leaf 120407194820635)) (.fork (.fork (leaf 4374813) (leaf 56924943)) (leaf 47834057990151)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 43433863553039)) (leaf 464718308107)) (.fork (.fork (leaf 48051224604) (leaf 29139004465157)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 122) (leaf 1267728283084220674327277469824)) (leaf 55056939)) (.fork (leaf 583) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 792339658304644129070137147424)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 55220799) (leaf 123709085556937)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4489709)) (leaf 95111849811981)) (.fork (.fork (leaf 70926889607261) (leaf 135805726941411)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 54430590853123)) (leaf 114912858284177)) (.fork (.fork (leaf 42334217707533) (leaf 58384737)) (leaf 4391281))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 451026428647)) (leaf 51944013910)) (.fork (.fork (leaf 58384693) (leaf 58384767)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 5014111)) (leaf 101716973658265)) (.fork (.fork (leaf 17043571204103) (leaf 53332287348821)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1188499817268455151218130681952)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 96214716899371) (leaf 101715631349911)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 34638307647519)) (leaf 62129453998121)) (.fork (.fork (leaf 4522423) (leaf 693292363247137775041065943048)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4374809) (leaf 4489633)) (leaf 96214716899343)) (.fork (leaf 53332287348809) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 69825364353055)) (leaf 4276533)) (.fork (.fork (leaf 136905372803241) (leaf 469148033815)) (leaf 4505997))) (.fork (.fork (.fork (leaf 460020114175) (leaf 135805324288227)) (leaf 123710025179351)) (.fork (.fork (leaf 4407767) (leaf 1129071441495734758279226654792)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 432904823479)) (leaf 132507192074449)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 141304358904033)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 52642485)) (leaf 123709622509769)) (.fork (leaf 4227417) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1183547452611514839356069363806)) (leaf 4342093)) (.fork (.fork (leaf 130307497500845) (leaf 861672762837914890463374573596)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 441898509007)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4522497) (leaf 138003542139035)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 53689057392)) (leaf 4497955)) (.fork (.fork (leaf 140203907735727) (leaf 4506057)) (leaf 172))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 438945358537)) (leaf 30238650343447)) (.fork (leaf 1030033819615609698666218127392) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4243757)) (leaf 4555201)) (.fork (.fork (leaf 57056031) (leaf 454113813233)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4506095) (leaf 4309289)) (leaf 139103322218701)) (.fork (.fork (leaf 53008689) (leaf 1228113899115955198962762645616)) (leaf 138001260044443)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140204578791547)) (leaf 24740152582149)) (.fork (.fork (leaf 469013799703) (leaf 5021876)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4358523)) (leaf 53330676293649)) (.fork (leaf 4489693) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1124119076801887445271303995462)) (leaf 455456154355)) (.fork (.fork (leaf 88521357598865) (leaf 4571575)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 53598585) (leaf 70927023743041)) (leaf 439079592649)) (.fork (.fork (leaf 641) (leaf 53975463)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4571565)) (leaf 4505993)) (.fork (.fork (leaf 106113677861009) (leaf 53762445)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 57793401) (leaf 66528037642341)) (leaf 53942691)) (.fork (leaf 136901614297269) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57252663)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 4588021) (leaf 4424089)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 475054334761) (leaf 648721082183211673325238550535)) (leaf 70926621139049)) (.fork (.fork (leaf 113809185431687) (leaf 123709085573321)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 26941189365801)) (leaf 139100905971885)) (.fork (.fork (leaf 100617059377319) (leaf 46173003905)) (leaf 55827081))) (.fork (.fork (.fork (leaf 54352341) (leaf 70926621089889)) (leaf 445254361817)) (.fork (leaf 1188499817268455153417153937504) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 51132995575837)) (leaf 132507057627309)) (.fork (.fork (leaf 58384665) (leaf 1109271653573455062323789299776)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4227393) (leaf 4506059)) (leaf 4588001)) (.fork (.fork (leaf 464449839883) (leaf 55531042086981)) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1138976170883411369896697168012)) (leaf 114909770817677)) (.fork (.fork (leaf 137997233119323) (leaf 132506252353737)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4292987) (leaf 4211019)) (leaf 139105067163771)) (.fork (leaf 59928820162629) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4342033)) (leaf 123709085196433)) (.fork (.fork (leaf 4506083) (leaf 79724190736521)) (leaf 599))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4342045)) (leaf 58384717)) (.fork (.fork (leaf 95115071037453) (leaf 70927023824991)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 59930430972003)) (leaf 4424161)) (.fork (.fork (leaf 4473237) (leaf 1247920940039705221737177874552)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4358521) (leaf 55531042054213)) (leaf 4358525)) (.fork (.fork (leaf 123709085556881) (leaf 4555257)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1010224359954776731096469012504)) (leaf 136905372803273)) (.fork (.fork (leaf 135805190037703) (leaf 127005338443943)) (leaf 4260129))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4522393)) (leaf 4440573)) (.fork (.fork (leaf 58022805) (leaf 85218258296859)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 138001528610971)) (leaf 58186665)) (.fork (.fork (leaf 4473239) (leaf 4268551)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1143928535577249675704961974350)) (leaf 4399639)) (.fork (leaf 58399683) (leaf 131406606491851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 24740957921293)) (leaf 4325725)) (.fork (.fork (leaf 15940131898786537499) (leaf 67627817787491)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4391293)) (leaf 4309253)) (.fork (.fork (leaf 141304358969569) (leaf 89619258433539)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 69825498701903)) (leaf 4309361)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 88521357615247)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4407727) (leaf 40266702889)) (leaf 851768033450251791294591041608)) (.fork (leaf 1228113899115946189564484649072) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4473271)) (leaf 121509793341517)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 827006209981051255601953849414)) (leaf 54680061))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 101717107974297)) (leaf 4456961)) (.fork (.fork (leaf 57613155) (leaf 4243805)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 118210990497927)) (leaf 68725718556749)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 99509896421429)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 48453926946) (leaf 66524279136309)) (leaf 131407143362735)) (.fork (leaf 131405532717255) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 58384657)) (leaf 140204713140347)) (.fork (.fork (leaf 112706183635021) (leaf 43435608825863)) (leaf 4210991))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 127008962797667)) (leaf 53332690001951)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 66528305913909)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 58384719)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4358513) (leaf 134705544192197)) (leaf 4243821))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 139105067032699)) (leaf 110512261111943)) (.fork (leaf 95117218521101) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 96210421866511)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4227361) (leaf 136904835915945)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 478275953455)) (leaf 35737953542169)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4587999)) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4571553)) (leaf 645)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 66524279119897)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4522453)) (leaf 101717107974313)) (.fork (leaf 119307280507029) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4334095)) (leaf 48934106505241)) (.fork (.fork (leaf 442301211343) (leaf 16084304263614980227)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 67627683438643)) (leaf 443509318355)) (.fork (.fork (leaf 45636067449) (leaf 54499815)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 131404458745903)) (leaf 16516627844052246619)) (.fork (.fork (leaf 4489679) (leaf 106115557138605)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 66526963769429)) (leaf 140200686117039)) (.fork (leaf 4538777) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 139104933028021)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 112706183602251)) (leaf 4325655))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 78624276406403)) (leaf 46843117578)) (.fork (.fork (leaf 16228415060087103611) (leaf 4489665)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 42951385169)) (leaf 54430456635395)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 47380054034)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 107212249784323)) (leaf 1049843277800734667185996464168)) (.fork (leaf 83022322917507) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54548973)) (leaf 4424105)) (.fork (.fork (leaf 40132468775) (leaf 58384671)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 56695539)) (leaf 70926889607285)) (.fork (.fork (leaf 50601672770) (leaf 633)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 54893079)) (leaf 72019286728707)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 68727732084829)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4473337)) (leaf 131407277777123)) (.fork (leaf 1158785629363652716749034520660) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 62127843418185)) (leaf 35738356211759)) (.fork (.fork (leaf 42682916941) (leaf 70927023808609)) (leaf 4358451))) (.fork (.fork (.fork (leaf 455724622579) (leaf 123709085573325)) (leaf 62129454227497)) (.fork (.fork (leaf 127007083520135) (leaf 106115288703129)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 54155709)) (leaf 136905372803303)) (.fork (.fork (leaf 4571529) (leaf 66528037642313)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 76424849481731)) (leaf 85214231765019)) (.fork (leaf 85214097530891) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1178595087880760525202285363292)) (leaf 91818818592899)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 62126769446957)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4440541)) (leaf 56171187)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 56515293)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 911196409186092210184164016176)) (leaf 66526426767385)) (.fork (.fork (leaf 124802288099427) (leaf 128107668906183)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4309357) (leaf 911196409186092210183895384112)) (leaf 16228362279233740827)) (.fork (leaf 123709622509721) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 29140078338053)) (leaf 57449295)) (.fork (.fork (leaf 4374801) (leaf 99509359386645)) (leaf 58384669))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 57809787)) (leaf 4292939)) (.fork (.fork (leaf 136904298930329) (leaf 4292895)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1005271996146404661023355322390)) (leaf 4587977)) (.fork (.fork (leaf 99515801968661) (leaf 120406926254107)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4489713)) (leaf 42336097181701)) (.fork (leaf 99517816021045) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1119166712108022117865006071876)) (leaf 55530505150469)) (.fork (.fork (leaf 66526426882073) (leaf 625)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4276485) (leaf 137997233135739)) (leaf 52822711)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4276569)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 50467438656)) (leaf 615)) (.fork (.fork (leaf 141304224751841) (leaf 53025075)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 124807791796355)) (leaf 822024830477183337389646970892)) (.fork (leaf 437334549187) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54628696190)) (leaf 35737953558581)) (.fork (.fork (leaf 67626206978075) (leaf 85221748859011)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 16084238292916330507)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 128106594902153) (leaf 926053502972490749277473914966)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 96210421899279)) (leaf 29140078370853)) (.fork (.fork (leaf 68725718556701) (leaf 69827109511223)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 127008828350631)) (leaf 99513654485013)) (.fork (leaf 655) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4587991)) (leaf 85214231748619)) (.fork (.fork (leaf 96210421899303) (leaf 673482905652448238364382052364)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 70926620958809)) (leaf 136905775440087)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 127005338427527)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 119311039013063)) (leaf 4407759)) (.fork (.fork (leaf 96214716899367) (leaf 443777786579)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 136904835670185)) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867408065628105368862776) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 99513654517813)) (leaf 4309265)) (.fork (.fork (leaf 4292909) (leaf 46734412161093)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 466060649233)) (leaf 4276521)) (.fork (.fork (leaf 4243811) (leaf 4456849)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 123708011454623)) (leaf 132505178546321)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 836910939368709853920291733522)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4571585) (leaf 87421577420827)) (leaf 1153833264669796396540917596242)) (.fork (leaf 30238247673863) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 463107498759)) (leaf 46734143692805)) (.fork (.fork (leaf 55531042021381) (leaf 4538849)) (leaf 4571537))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4407683)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 140204578660475) (leaf 1158785629363652716749034913876)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1134023806189564056888371396682)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 47834058006599) (leaf 137996964618331)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 881482221023039860632889884708)) (leaf 72022507970563)) (.fork (.fork (leaf 4358441) (leaf 841863304062557166928214392852)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 812149115899473287231209766920)) (leaf 48933703852101)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1242968575382764907675556167798)) (leaf 53582199))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 138004750229731)) (leaf 4555181)) (.fork (.fork (leaf 124805644050563) (leaf 70926889590881)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 460154348287)) (leaf 99517413531813)) (.fork (.fork (leaf 132506789404841) (leaf 58039191)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 476933612333) (leaf 35738356146207)) (leaf 58383297)) (.fork (leaf 100617059360903) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 55417431)) (leaf 101716973494325)) (.fork (.fork (leaf 70926889525313) (leaf 130306155323469)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1158785629216065251710269030484)) (leaf 57088803)) (.fork (.fork (leaf 131403384741935) (leaf 119311441666201)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 134702322327605)) (leaf 35736342732817)) (.fork (.fork (leaf 4473321) (leaf 132507192107217)) (leaf 54335955))) (.fork (.fork (.fork (leaf 57285435) (leaf 55237185)) (leaf 4456879)) (.fork (leaf 4227405) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 55810695)) (leaf 437603017411)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 69826975031351)) (leaf 4522465))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55974555)) (leaf 53332555767885)) (.fork (.fork (leaf 4588017) (leaf 473711993635)) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 693292364427837482149534138376)) (leaf 57645927)) (.fork (.fork (leaf 4530727) (leaf 4588033)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 43431850270727)) (leaf 4489675)) (.fork (leaf 53959077) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136905775554793)) (leaf 4555177)) (.fork (.fork (leaf 109411004637315) (leaf 114912724066501)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 52828443) (leaf 4292929)) (leaf 134702322458677)) (.fork (.fork (leaf 14844279480323) (leaf 112713163448397)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1247918824308831417896466317432)) (leaf 4210967)) (.fork (.fork (leaf 53330676293661) (leaf 4243781)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 42145980485) (leaf 26)) (leaf 4210999)) (.fork (leaf 52212482138) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 476665144109)) (leaf 473846227747)) (.fork (.fork (leaf 53565813) (leaf 48933166964805)) (leaf 4227357))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 127004935774343)) (leaf 639)) (.fork (.fork (leaf 4473319) (leaf 33538661785629)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 136905775440055)) (leaf 4456887)) (.fork (.fork (leaf 4587981) (leaf 643)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4407775) (leaf 61027123585067)) (leaf 55958169)) (.fork (leaf 132506789388457) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53328528777233)) (leaf 105015105871919)) (.fork (.fork (leaf 141302345490653) (leaf 4292973)) (leaf 4440493))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 713101823203226734181090525200)) (leaf 45501833335)) (.fork (.fork (leaf 138001260109979) (leaf 1188490447982663666200514658400)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4342021)) (leaf 68726792233005)) (.fork (.fork (leaf 113811198697607) (leaf 1010224360840251973481320742936)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 56367819) (leaf 131403384938543)) (leaf 461765157637)) (.fork (leaf 16516663028424859803) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 827006209981051255601953849358)) (leaf 80823433846787)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4407755)) (leaf 4268551))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4473305)) (leaf 45631544647683)) (.fork (.fork (leaf 4456905) (leaf 47832447000599)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1084492905179650891422031331382)) (leaf 46732801122309)) (.fork (.fork (leaf 127008828317795) (leaf 4309347)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 4571561) (leaf 119311307448473)) (leaf 4456953)) (.fork (leaf 101716972740661) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4456929)) (leaf 4497955)) (.fork (.fork (leaf 134702591025205) (leaf 141303956299993)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 102814740275227)) (leaf 4440531)) (.fork (.fork (leaf 117111747322053) (leaf 118207768879239)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 114909770817673)) (leaf 58384647)) (.fork (.fork (leaf 4571573) (leaf 72018481422339)) (leaf 57269049))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 51133264076869)) (leaf 47833655336967)) (.fork (leaf 130303739076653) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 54319569)) (leaf 665)) (.fork (.fork (leaf 53332690051161) (leaf 96211495673871)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 54368727)) (leaf 127008023060679)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 458677773053)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 96216999387271)) (leaf 54494462076)) (.fork (.fork (leaf 647) (leaf 118211393151111)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 57990033)) (leaf 70927023743073)) (.fork (leaf 70927023611969) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 767577834835439091427274178582)) (leaf 138003407855771)) (.fork (.fork (leaf 136901614280873) (leaf 851768033450251791294591041560)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 673) (leaf 42280214599)) (leaf 57730333810761)) (.fork (.fork (leaf 68727060930605) (leaf 132507057823917)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53328528793617)) (leaf 122606352326811)) (.fork (.fork (leaf 106115691372719) (leaf 62125695688749)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 35736342749209)) (leaf 4342043)) (.fork (leaf 141303956250817) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 440556167885)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 56548065) (leaf 577)) (leaf 4301323))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1238016210762704572061983604852)) (leaf 4325661)) (.fork (.fork (leaf 99509359501333) (leaf 109410601984131)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 48934106505287)) (leaf 52229017165851)) (.fork (.fork (leaf 464852542219) (leaf 51132458688581)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1138976170440675999679115264076)) (leaf 1109271653573455062324326301760)) (.fork (leaf 473577759523) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4260119)) (leaf 4358501)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 42334217674757)) (leaf 15935627749403353115))) (.fork (.fork (.fork (leaf 467537224469) (leaf 132506252353741)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 53330676293663) (leaf 4571567)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 124808731320451)) (leaf 4522421)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4505991)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 688339999733990172990103502854)) (leaf 67627683438675)) (.fork (leaf 110511187435657) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 66527500509225)) (leaf 635)) (.fork (.fork (leaf 57465681) (leaf 649)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4325665) (leaf 85214097530899)) (leaf 4342049)) (.fork (.fork (leaf 31339638497305) (leaf 30239724199943)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4465183)) (leaf 53778831)) (.fork (.fork (leaf 57662313) (leaf 4440525)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4571523) (leaf 53286355050)) (leaf 134705544077493)) (.fork (leaf 70925010214945) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 26941055115281)) (leaf 70926889525345)) (.fork (.fork (leaf 4424097) (leaf 461630923525)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4506029) (leaf 4489647)) (leaf 53331750412361)) (.fork (.fork (leaf 443643552467) (leaf 931005867666333557036501762104)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70926084087873)) (leaf 5014110)) (.fork (.fork (leaf 58203051) (leaf 141302345474265)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4587983) (leaf 57730333745221)) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 38521659407)) (leaf 56531679)) (.fork (.fork (leaf 72022507954179) (leaf 64328745918563)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4563499) (leaf 51132727140421)) (leaf 114908697059469)) (.fork (.fork (leaf 29138736029701) (leaf 4407779)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4555249)) (leaf 54876693)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 137997098901595)) (leaf 5021748))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 1218209169838954549289179250796)) (leaf 95115071070253)) (.fork (leaf 56908557) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 734096635537178628)) (leaf 55073325)) (.fork (.fork (leaf 4538769) (leaf 4227369)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4424137)) (leaf 98)) (.fork (.fork (leaf 4522451) (leaf 4473285)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 47782756376)) (leaf 54532587)) (.fork (.fork (leaf 453979579121) (leaf 1049843277800703140339202981928)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 58384681) (leaf 990405230067978467210733617168)) (leaf 121510330736837)) (.fork (.fork (leaf 137997098901619) (leaf 4473257)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 56335047)) (leaf 44531361898509)) (.fork (.fork (leaf 55614063) (leaf 58219437)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 673482904471784551806394269704)) (leaf 4587989)) (.fork (.fork (leaf 4235779) (leaf 136904835899561)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 679)) (leaf 4227353)) (.fork (.fork (leaf 457201197817) (leaf 4211031)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 62127843434573)) (leaf 66526426882133)) (.fork (leaf 96218744217647) (leaf 4260175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4555189)) (leaf 593)) (.fork (.fork (leaf 57729796874309) (leaf 141303419347177)) (leaf 671))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 48930482233367)) (leaf 105015105675311)) (.fork (.fork (leaf 35737416622125) (leaf 51129505521691)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4407687)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 461496689413) (leaf 53332287234073)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 109411541508227)) (leaf 141304224555201)) (.fork (leaf 4506031) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 43354087511)) (leaf 68727329169461)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 123708011454617)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4424193) (leaf 43891023967)) (leaf 136904298930377)) (.fork (.fork (leaf 53332555767837) (leaf 585)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66527500738633)) (leaf 99509627953173)) (.fork (.fork (leaf 59929625469003) (leaf 18144022454287)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 970595771292620742025836265480)) (leaf 56892171)) (.fork (leaf 4211023) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 138004481400955)) (leaf 95111849844781)) (.fork (.fork (leaf 4407791) (leaf 4555237)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 54712833)) (leaf 40669405231)) (.fork (.fork (leaf 53332689936415) (leaf 4292941)) (leaf 44532435656717)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 226)) (leaf 55401045)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4440501)) (leaf 4506089))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 119311441764563)) (leaf 436126442177)) (.fork (leaf 631) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4260121)) (leaf 52883652708)) (.fork (.fork (leaf 4424177) (leaf 44535522664463)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 48934106603545)) (leaf 114912455172233)) (.fork (.fork (leaf 25840603750407) (leaf 980510172086854270676569718796)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 475188568873)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 136905641205941) (leaf 4456841)) (leaf 51132458688525))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 127007486189767)) (leaf 653)) (.fork (leaf 458543538941) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 822053845287203942044074016780)) (leaf 4432411)) (.fork (.fork (leaf 44535523156041) (leaf 53332287299657)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4522401) (leaf 53332555735117)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 69823216672815) (leaf 732911281978543932467369508872)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 48933972287513)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 44535388905489) (leaf 4366867)) (leaf 4522391))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 1163730740281207899548793618518)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53331750035473) (leaf 88520954929289))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 472235418401)) (leaf 69826572574767)) (.fork (.fork (leaf 123709085573265) (leaf 56875785)) (leaf 4506085))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 708149458509379421723259224078)) (leaf 4260161)) (.fork (.fork (leaf 120406926319643) (leaf 4276581)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 66524816023605)) (leaf 129208120270947)) (.fork (.fork (leaf 54909465) (leaf 125909316690019)) (leaf 4424117))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4243741)) (leaf 250)) (.fork (leaf 4210975) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 732911281978507899821858521096)) (leaf 58384761)) (.fork (.fork (leaf 4325685) (leaf 72019286745091)) (leaf 4227333))) (.fork (.fork (.fork (leaf 601) (leaf 29139004497941)) (leaf 124808194449539)) (.fork (.fork (leaf 134706081079523) (leaf 110512261243017)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 132506252353681)) (leaf 138004481663099)) (.fork (.fork (leaf 92918464454791) (leaf 48934106112023)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 55450203) (leaf 1049828770395719859609753681960)) (leaf 663578176264681548157429039108)) (.fork (leaf 70927023825015) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1242968575345848894931856703606)) (leaf 4440461)) (.fork (.fork (leaf 31339772813353) (leaf 4342041)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 931005867666333557035696324664)) (leaf 4407783)) (.fork (.fork (leaf 66527500738601) (leaf 871577492225609516479219892256)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1143923699357457876775989264462)) (leaf 4407703)) (.fork (.fork (leaf 53795217) (leaf 119311441272983)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4489645)) (leaf 136905372803301)) (.fork (leaf 70926621089897) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 84122371432583)) (leaf 4342047)) (.fork (.fork (leaf 44964896879) (leaf 4292891)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 92919001391241)) (leaf 138001394393243)) (.fork (.fork (leaf 119309428072601) (leaf 4260113)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 112706183602245)) (leaf 141304358772929)) (.fork (.fork (leaf 70927023349823) (leaf 812149115899509319876720754696)) (leaf 4325657))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 57072417)) (leaf 138004616012003)) (.fork (leaf 76425118900227) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4538829)) (leaf 4243763)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 141303956119769)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4292893) (leaf 39058595863)) (leaf 4440557)) (.fork (.fork (leaf 4432411) (leaf 112705378295877)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 455858856691)) (leaf 132507192058031)) (.fork (.fork (leaf 64328477483107) (leaf 464584073995)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 58384741) (leaf 123705863954585)) (leaf 129207851311203)) (.fork (leaf 861672762837928402911926845516) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 51272843340)) (leaf 4473315)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 92919001325703)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 72019286777859)) (leaf 35736342749201)) (.fork (.fork (leaf 57105189) (leaf 141303419248833)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 128108474425541)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 62125695672361) (leaf 35736342732825)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4588003)) (leaf 141303419347153)) (.fork (leaf 713101823203226734181224742928) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 132506789404873)) (leaf 123710025162959)) (.fork (.fork (leaf 123709622493337) (leaf 30239724216359)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4506097) (leaf 132506789388489)) (leaf 4530727)) (.fork (.fork (leaf 439213826761) (leaf 4473333)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 122610110881991)) (leaf 4506061)) (.fork (.fork (leaf 575) (leaf 57629541)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4440523) (leaf 118209782145159)) (leaf 4596271)) (.fork (leaf 4522463) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 901291679798411096616602468428)) (leaf 4506055)) (.fork (.fork (leaf 4440533) (leaf 445120127705)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 141303956250849)) (leaf 58006419)) (.fork (.fork (leaf 44535523123217) (leaf 7129)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 62129722662957)) (leaf 53331750395977)) (.fork (.fork (leaf 4276505) (leaf 53331750412305)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 56154801)) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4505987)) (leaf 124802288083011)) (.fork (.fork (leaf 134704738771141) (leaf 990414902064898750246649167888)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 54696447) (leaf 47830836387863)) (leaf 114912724066449)) (.fork (.fork (leaf 4325697) (leaf 55089711)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 68725987057749)) (leaf 137997233119347)) (.fork (.fork (leaf 58384725) (leaf 58384705)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4391269) (leaf 14844950634499)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x337c15d81c31a661eb41c98d3509e20d441fd862f0a460b6c0b18d7c9aff0d14020845305b60d440b18c191aa7115c6a982409afb16841204d71935e337c6b84d7b8596219c6638ccb136d35e610c8ce11aef0a641204d7599c235ce4d78d71945209026b7cb91172e2e6c5ce88069a6734ac59f8c4718860aec0e187ad1a6535b656c8d6b8c862c426b4ca21094132566ac83e301a621ac3e186430dbe2c4464a8d67852235826b2c68b0c96138c60c845306a1358e53586cd05e9358654e8d6117162e345008575012e14726b0cd291352044c454809714022e4c2ba4d5f8e7e35661298d5d92620a4454e8d5b1aba2e345c98d589abb357418c883112620e741488af5012e319c2ba4d5d822614744d48d291716280462f8c610aea2bd4380839d1061356e5c78b951ab32cc46948a011aaf22a44d44d55868a114c2714d538b4222c26a8cd2f09e20fec6a1816305b618bc1a84d4f97222e5c40381e49a9b325c6a44d4b89b6268c2f884fb192e05fc03a86a3119a352a6a0c9af0d1628a44588d409a972d6401c86c11a931b7c5de82f09a8f2e445cb8b311a52280403789a91152351625085749a87068c29187070b42350622b8cd5048134fe14980709a772a6469d4d3d8df634ee42484ba9a7334e45de82f09a731b7c64982f1177e2bd269bc4cb187e217269acc41188a34ce2658d1310b934c61a88c4113b634542654d2f958634b65238d2b967e0f12694c79d0cbd349e31a85f69a4b2c042fb4d238bee205c0f84d218bee123c0f84d1f8bee1bac0f84d1d8bee0c0c0f84d1b8bee22640f84d198bee03fc0f84d178bee26540f84d158bee17e40f84d138bee10540f84d118cb21ba2687c2690dd1343623c86e89a1701a43744d0996561ba2683c8970f2a17da682c897128617da681c8970b5e17da680c9dd112d33fe31c889699fb091444b4cfb809e225a67ccb09112d33de3b9889699eb24a444b4cf38b1a225a678ca95112d33be379889699db0c3c44b4ceb913e225a674c107112d339e3ee889699cb225c2f7850699c7225c0f4850699c3225c371850699bf225c179850699bb225c27b850699b7225c076850699b3225c57b850699af225c1c0850699ab225c48a850699a717dc10880fa99a317dc21580fa999f17dc00d80fa999b17dc5b480fa9997225c44d84109993225c2878410998f225c0818410998b225c4ce841099872ad43744cc181f61c642fb4cbf81f60ccc2fb4cbd81f623142fb4cbb81f614bc2fb4cb988aa1ba265bc6e9008a0c0265ac6e907160c02659c6e912420c02658c4110176225a657c4111582225a656c4110e4a225a655c4110686225a654c4ab01f5329e55280fa994b1c1407d4ca381f6038c4c94ca181f62bb44c94c9f81f61d544c94c9d81f60ddc4c94c9b81f6242c4c94c9981f615c44c94c9781f605cc4c94c9581f627f44c94c9381f6196c4c94c9181f622842084c8f81f604242084c8d81f626842084c8b87c21ba2644c41114ba03ea643c4110d7e03ea642c1110821320e4d38410990318242084c7f8426104263ec42d082131ee00e841098f32dac2084c778fa2104263ac3f5082131ce4ba841098e310440b6800098df10444fa800098db1044328800098d71044130800098d310443fd800098cf1044239800098cb1044031800098c71044592800098c310443c5800098bf10441d7800098bb01240f84c5b960a07c262cc38f03e1315e04181f098ab2a340f84c53861207c2628c50d03e1313e0f88b810bed31360f887e50bed312e20481f0989307c454185f6988f07c417c85f6988b07c427f85f6988707c457d85f6988307c41c385f6987f07c448e85f6987b07c449a8506987707c42cd8506987307c40cf8506986f07c45128506986b12cc1804c3381520c02618c711060130be1958300985b22fc1804c2b83c6141a614ca7b0a0d309e36e8506984b0bbc2834c23910a141a610c5070cba225a60fc26f0a0d3076283847f112d306e283869f112d306628382ad112d305e0f88165132530560f8825d1325304e28386e10001304628388890001303e28384f5000130365a98300981706a41804c09945a0c02603c6910601301614f8300980720ec1804c0189620c025ffcaab06012ff6386830097f70c9c1804bf991720c025fbc30101021ba25fac6ed06012fce18083050dd12fc618085090dd12fbe18085fb0dd12fb618081f50dd12fae18084170dd12fa618087e30dd12f9e26e830097cb17844c94be383ba264a5f0c6d513252f7e440899297bb13ac4c94bdb81be264a5eccae713252f5e3a6899297ab2c9c4c94bd38f1a264a5e8c3b113252f3e4c980a701f52f3638789929797264c09280fa9793264c30c80fa978f264c21e80fa978b264c01380fa9787264c5a280fa9783264c1e680fa977f264c4ad80fa977b264c2e680fa9777264c2b980009773264c0ba8000976f264c4ff8000976b0c041ca86e8976706441804bb194360c025d7c67b06012eb61448300975720941804ba989320c025d3c0010626264a5d2c02100012e8e000854108212e8600089cd08212e7e000863108212e76000804308212e6e000876b08212e66000891f08212e5e000858308212e560008a0f08212e4e000866f08212e46000827b08212e3e000848d08212e36000807f08212e2e0008a8b0821) (ReplayFast.packedGroup 6 0x2ef451f8131192a1f0c6a64f0d89e23bea709ce1313a13a8e6a28ea3080135166f58d449e1710dc1944f0982fe01d451f4d3d9c5e34f2783ce43027934ee5778b2c9a7b127c4158d3d02d234ea782cb71063e3c0e0d18d319a6234bc16d4efd8a22101c4468917090e06e455e8b591df93bb606389631dda26fa780c69b029a14b477fc7b910c53bf626d86c10072353277dc7b908f63be634d852c9def017c77acec50e9d3bce6b9897d00993bc616380869a5b114c69680c29ddf29c447d4eed8d3628ec296818d0f723ba4163830b010d3bae2ef87969dd32c0c6fd876c9dcf223448b4ee595b21444203888d122e121c2dc833b07c61f0c4358d4c9dc713ec0bf80749dc310dc0d24edf9a2e34842658d5593b634ac6aa864a9dbb05fc03a8ea2992332446658cd103ed3b6e08d8a769db3212c078866516693b5e45885e69a63096c0b18d3109c53b5621b83fe9d8f022c5948ec710413b4e68284309da32ef41048a8101e2325c33286df166a357c42585349d9f39442904ecd96622802765c9bf12c53b262ef81f29d8f236c1b94ec5881627b2761c55f02bd3b0602f8cb703d53a4e6458e929d7f37ac0f64ebd9a32347c265885d1cb21ab275dc82702f60502737ceaf171e3aac3218c9b193e39ba75ccc4d09213ade4d68bef0639324e28887e1040132566ac8c950f862bd464986de9d6b17d463b82fc9d672ea471183bf1d6306d45ec82a89d5f3aac3218d4b02b2268c2f884fb02fe01d4351833b1a7228845988c9b193e356c7374ead9cda2bd2755c9a30be213ec0bf80750d460cec1f18ad910d61f0c6a64ea998be15d2753c64310d60bc2752c5d91abe35646a64ea3947e14d42ec8d5f1ab2353273cce79170d3a86720830b13e6379c0c44e8f88263a3c0f54e9f9d1627b274ecc071c46128c1544e9b819610dc2064e99883205ec5014d459c1a263a6adcb991a8a356a74bcdcd063622ec2414d3987c61df4231864315b221ac3e18d389d2b1aac4c74e938ece07aa748cc6518d63582747ca71040d3a366458d110a320e1447c4e8b88162e1a741cc8b1992331453f8e8313d53a2646d8ada9d0f10dc25e4e8594e21062741cadb11b62df2740c5df0c0539fe3b388f89cfb236c11f4e7b8e9e39e620580129cef10842af800c9ceb2e1c2058b749ad331bc6358af517322f146ad85751ad2128469c8a210f8639cc3be4d6d977a2efc36f8af50f8635b2739cad90c8539c609883e31ab221ac2ec87c30c8614d436f81e5178a318c737caf51ac239b658882909cd7318c6348d609cd3115c1208a29023534c64ed8d151a3634c472c885d187e31147334d318f9614fc15d86ad068a114c6984e6789960d446958e65868a114a731ce5910b9398666c8cdf1aa5397e15d834508a6138c236864b15be276c5b18d151cbb14fc35684ca9cb7091c0638963137e211c5968aef0bce1a2c6b8852307f613c423d869b0a5a1ee4431814d061a306c6a04e59967e1eb2695cd2b038534b669680bc9abf25a46af4d5981a635626aec9e91ab9395e0598ab89cab1c7419a4e53918e14ca728c12b1381393e313822e9c9b112c01a4e4b96a21efa724c3dd12cd391e2eb81d09c8b296c35e4e438596219a720c4d5019d38fe569873a9c7b0d6447a4e3b8aa6054271cc45b00ad38de58687769c6b0e5c4954e338b22064a718ca1d0cf938be24e80929c5b043c4d24e2b8c0a0832714c427002d389e5b387cc9c4b0fc44b74e2394d61b32710c2df10f5387e2ed8d3a9c3b1b1469d4e1b85ae34ea70cc8751a75385e3ce881c9c2b1e7424a4e139a7612e43744cc3998634ea708c6231a75383e1158d3a9c1b112469d4e0b806234ea704cb4d1a75381e3dd8d3a9c0b0f6469d4e0392ca34ea700c5d51a7537fe0e68d3a9bfb0c5469d4dfb9a76228c69e4df99a76144c69e4df79a76042c69e4df59a76082c69e4df39a76108c69e4df19a76005469e4def9a760fb469e4ded9a7621443744deb9a76130c3744de98f3a02326f3c6f51a7537963ce8b569bc71e744f34de18f3a19026efc79d08c137763ce85690821376e3f88d3c9bb3119c69e4dd780ba34f26eacb151a79374e3c08d3c9ba30e8469e4dcf9a7a00dc1804c0d981a34f26e6cd3d0f820c026e5cad51a79372639e8d3c9b8f0d6c69e4dc591ee34f26e1c5551a7937060a98d3c9b7f279469e4dbd8c7e34f26ddc24f1a7936e622e8d3c9b6f34ec3e78d3c9b6b34ec1f98d3c9b6725c469e4db19a7a177469d4daf9a7a29b469d4dad9a7a1b3c69d4dab9a7a0b8469d4da99a7a21f469d4da79a76139c69e4da59a7a036c69d4da39a7a2b9469d4da19a7a1d1c69d4d9f9a7a0dac69d4d9d9a7a2c8469d4d9b9a7a0b441804d999a7a21b41804be797ce34f26cbcd3d05da34ea6cac4f31a79364e0738d3c9b232bc469e4d8f8eb234f26c6c37b1a79362e4878d3c9b131e7410d4d8795a61cec07a4d858e72174c3108847054e26fc0c6896313e613440434d839a9605626a8c9e111de218c18687b9183614b46a8847b0d35360669d892f0892261c38a80131afb102c2d84d2f9a5e34ac59f80410c5e0d141a882bb03861eb469a4d3f917634f46068c091a7d35a61f18c6f18d6319464a886b15ea190c5cc8d5b0efa35a42ba4d7f99c6276c3ab85e71ae2337c66c864b09c635fc6958b3f1a5e)) (q (ReplayFast.packedGroup 6 0x2bbc5968847137e258c063863b061a337c6718f351aed3dee43b8f7a9fbf268c2f884fb02fe01d43518bc1178e325c1788fcd0dbd3f762318af49ae31a2c29183fb01ca09ac0d98331005e1ae44f088ef10c60c343dc8d711fb714b42f3869b0eae11ea7eccd9b030e2fe459b4c95822614744d48a01171634a269acc191aab397c6aa8e629ae72ffc4c881871b36153413a82bd0a413de66388ce11ade3de418683fb029a218c3dc852d0d3611ec3ab84f10bce0e4c6908d729ea334d47a84d4d906a11f269cc9a30be213ec0bf80751a9605646348a3f026234e45108d5b134617c427d817f00ea318c6348d61052231b457a8b110c862b646a68a3f192a0bc27ebc63b050d3f566108e2d1b322cdc0c08ac513621f646c48db113053b8e77186a29fa738dc5948c790ca93c7e265885d12aa3c7a7e8c3e310d60bc27e7cded0de2022a7e6cd590f86233419d803910d6190c58882911ac2318c0f24f379892311c6218d1f1cc63cda69bcc2f0876045a732ccc31c622602699cc491a6639941a84d6b98ca39bc0f24d7998e235bc6bc830d14ee11641bc87390f32174c05786209e7f3cfc7e44d6d9942327464c83e31a7235b451082f11ab621ac6b58af49cb301e46d4894e9a57347468b82bb1a56396469b4fcb9c46053c45589469f93082454080f10cca0bc459a884b19293f1e2af8420992b35642ec81310a6a34e40f28a2118c631a46368d5b1ce22f3c64a4fc597561c0c4a34fc39cf2263a7e0c92f1a893efe2818df515093ede7188dcd1f6d3ef647186ef02853eee00682e302be394468682e901462c627dcce511a1a0ba45548b189f6f26ac6e186609f6b37ac4c78e791ac53b5676a84bc9f673e8c73d8d629f63389c0a14faf9c462ff431e81b49f5b286444e4fab85761c9a7d4c1cb12a62a1a7d3c5231e9e33741204fa599861b6c0bb89809f47331466382649ecb28247b24fa186de2dec6734f9f9c4a23b26bfc1b9157935461c98f0504d606cc198802f0d72354277dce311986260422885ea9cc3102c4c64d5191de3544730830c9aa30e4c782826b03660cc401786b913c235444318d7f1df535566898d1b099635541a84c8797222e346434f9d88fa3e6e41a837e9d8b3b144c64f9986163e2c5948f1512893a665338e3119862c7c74c8f669f2f38c466185b501460ba42f58b191f2b3b0c0064f938a6a357c36f4ebb9d7637f27c8cd7d16e93c4e01586f116513cee60c8d309acb359479d4f659c62330c2d385191ec93d567aa8c3f1cbd3d660e58f589a4334844ed864b1e26138a784c4fb1e1210027c7ca391f1b10dc0654f139a3a3c4a7c5cde713e61c52789cf13187e310442e83511cb23b7e22982bb06893c4e7898ede9e6f34646918f369aef35dc10c4f898a7e131435689551a6d3e1e71c82669a0f1fcc14c4f479a3e341c7a34f85908e04a27c1c3470012312a7c0c9af0bcd3dfe47982009d7b3af429f4d07868a217472c82ba9ebf34647af8f469d4338747504d059a0a341c3464f7d998a331c3fe4f5b8db20eec7ad4f7b9a1a23a27a6c0771e993d567a884e308da192c56f89db1eaa0d42763c6f11d8d3de667085231e9e09027bbce4117053dd64d78d731072337479a4f7396c6035a7b8cc1f18961d6c33581f89edf177c0fe4f5b998a331c6648d431eb614da7a6cdeb0db218747a6805e9edb35c42f34f019e020c327b5ce53109d3da634d88c305013c3e78789da9ecf2c7c53385b69ecb16dc74cce990db53bde2f28ef69ec7030c2658d2b0e4d3d86039845116653d7e2658d2b06893b1e70d87b51d8d3d764138dfc9def275c42f8ef700c93d6e74387409ddb1a6c29687b9058e021c0638b4b103e258c4df8a3b1dda063431b830b09d203546a14f59869a01927abcd750bcd3d565b18d1b1ea714fc42e895509893d462e182bb068a114c1a84f3b8a463c0c345845719ae3cea6a1c55d196e057261dce41187534be69786c89a6334c46a14f059e0a0baa781cf030e0d3d3e69885a09e9b3a7c17e4e6999b633847344f319e62272a730cd31183239826b4cadf16c60d42772ccd919c6115c4ed835102362d8c41c8adf0fe53b7612386790a22101c4468917090e16e476e8ee50676208c321863b061a3a447368d689e733ce45944f4b861a3d2631d88229e8f348c79d4f45881618da7a1c9451e83157c0014f3f98d2318c6b0829118da082454080f1192e19946b68b35109604c279ece4b0f7a316c1164f3b86a2276c2298f0e9e7313b47648a869e6f132c1a889db0d5a1fcc29f8b6315bd3c0623d8f009e6b1fcc4ed4d539a62336c6708d529e67258c2684f3190ba3cbe4aa8852987730dc61d80049e5b0384795c17b08253ca61bc86210f3202ba793ccbb198232e2792cb0b192338fc6484edd934617c427d8edc9e47145c350824c9e43102c3a74f13988a345c68e8d210996217478989da9e3f214c56f89cb12d934d62e184c50d5a255469a4ec79bda3b1a643ce3910013a8e5488ea29bcb321c6f24e5f9cbe0d4278ec87711d13c6e19d87c29e33063404385b3058e14b43dc4edf9dbe0d4278bc5b30a593a8e6f68e1f12be3b1a778c7b91de13aae4d185f109f605fc03a8eab1aba3a8c4434f1585c62ba2789ce590c961ab4271853f0f953c463f988389e1f138c3254d4d934617c427d817f00ea) (ReplayFast.packedGroup 6 0x1892818ce55077940be72a87a4a05b38dc055502b9c6e2aba814cdb712d5409e71d84e0a04b394408b50239ca21832810ce5713e1407e72b87f4a03b392c3de501b9c9600ca80cce230551405e71b8842a02b394445650139842260a808ce231479403e5cf8938979f2f3c4bb500d9c461a72805ce230369402662788e0a00f38ec36150059c762992801ce3b05a9400671d88729fff37b40454d539c6e1ff26b3ce5100bd352671181ea9a8f37346a34d65998635926bccccf1c9221a2755ce311d5537a660682629fcb38b47f24f7d9c6e3df27d1ce371f453e967188fa49a8b38b46a24d3f9c6234fa774ce411dd13efe72a8fbe9a83389c6a04c8d991a37a26c4cd991b113ae66e78eb89cb3395472c4f359c4e3cd275bce511d6d3ace6058eb29fbb35e47ee4f5f9e8e3d7a7bacf750901357e6af8d4901f60ecc2fb4d499a9207c425a85f69a93264c22080fa9abf357c6a48993005203ea6a4c1f1108217da6afc0fb0f2217da738ccc31c123592734ce5107493f365f38dc7166d3cde0c68a3b137d2f2e2af86a49a8f38c403882af0cc13b4672688c09f4f379c7d34fd19ab6190c6388fd1067607925d0ce2f11e52e6e3b38c8b1ac5317e71785509aa3388c25483230dc93a566f58e2d051e3a527bfc5110fc232fc7bf4f3f9a1a27aa7a4c40b10c934ae4e18bfb1f6d3cee2c489bf1006211a754c115023e050a766cddd086e240a5c9ce3b02653c9e6f682d30bfe23647934c958e020c6428e8c9517262e347664c959d5232526bfc88d122e121c6bf4f0584d63c1407283fb1e760d1469585231e921a2a752cea504122a040788665166a212c09883e309b63cfa752c1e504122a040788665166a212c29a8ea49ae30fec2784fdf9fbe02dc39081b9090e245c44684070a2219e47bc81e49e1b1e64698c0af1cdf18846a5c5d3172f1ce46abcd57092e2e5c02988231a963cfe0ac8f3e9fbf252c406876305ee2dfc188818f1fbe39bc69883fb1e1a2782737ce6f1ae231244f088630f7214b434d847b0eae35442f34fdf9cde35c47a4cc49072539be6908d70972f07946ab849704122a040788665166a212c29a8ea49aaf014c41184591aad353e6a788230c7631bc5cb830c9a9f353c6308e6e9a9f31b40f24d579aae353c5c88b311cdd355e6b5830c9ea31f2c7a8853e98d731ac7a48d5698d731ac7ef830c9aaf355c62f8e6e9aaf31a40f24d299aae34a25cecb9d172f2e445cb8b9b09013f7e5c88b9700dd34c660d8d309d5f3abc5d08fde9cdb3abc7368ba1171a3bf2757cb991eea2bd277ecb311ac13f766b78c71061935ae6388d6a9eeb3dd47ee80fb146a10427eecfdd1326257407d4fdd800229442084f759eea3f7400086b308213f764c983d101f53dd607d81af08213f265fc8e2d17ce297c6dd86669aef276c1a88b6315be1fcc3e584e30c96328c64b8d7714ee24345968847137e258c06382470cf21444203888d122e121c0dc8fc9174631c46b58d5b1046190c7ba839317862f240f282f10dbe2af47ee4fc9921a2cb442389bf12c6031c6518c9f19363f2412386791a963bf4411863b1a9e0c327e4c159173a0c3431d8d791046339c3008a710da637747e4849703ca116439c85d30c4202bc3cc837907262f0c5e48eae9f93318c0f28ed11f913f7601c886a973b2e6c5ce8fdd1a8d353e5cd8b9d1a9d35e63e584e31a46328c6bc8c9718e235bc1868ce118da31a45e18bc917963cdc17886df15ea35dc7e68a770d46243403a8b2d02fe211c27d89bf0be2258c4d180c71e9135e679f89db0726125c32584591af21ce43f985d315be18845b180af06a21e6460c8e68993b395417d4d5b9d220a446378c6b0efa2c445108d5b15e93fee7268ab09acb38c436d4e7f9992331473f4fa79c82332c662816b1c3a248a7e1c8cb0d563f0a79dc5231e763e9c6b289da9f8738b46f58e231f86261a69ccc6318d235841488c6d15ea2c446568d4b1a7215642008d45110d3556711801313da1b94191805e989331246238c431aa935666ac82f09d5f3abc7fd82f09aa30e4c782826b03660cc401786b91aa223bc4ed8ce3061935b671382a49fdf30846cc8da91fdd3aae6e6812d17f609ca76ecc6516622e44186863b1046389c63181e51dba3aac50f8400994304c41f184db02b232846b68c6303ca328464e8c990a6a39c46af8d489adb35b46b34d75846a1b7a7edc4770a413e6e7cd84a49ef331c46b7830d1ef205346218c4710c63f6c6ba8d351aa53f6e7ed87b89ffb32b465582291c1e17d2786cf0d10c53fee5c789a30be213ec0bf80750d46325c64d8c9f0dbe3f3457a4ff9991634343b381eb074a3fde77782069cb7310c6518f471cb60e4a7a3cc41187e3d1a6a0c8451be62aca6b8c9e11ae2218c60d87b91a823f6a7facdc11e113fce60b8c15186217b42ce4ff196221a127e7ca091f9e208446d86f106e63f4a7f7c9831b4e07fc6c485c506413fb6562881917e93fae04d8fe98cd615f2794c57d0cd6244a772ce2f0cfd3f767ee8a209eeb014c31d8f750e720c342e98ee514ee3ca2734c3791cd229da7f3c847137d3f965f382749a5b34b41a84fe38f3a0942765c0c7108e3b2a7f0ce3b198e332419e4f358a92369c3984fc19c5a3f0273fcd0d1cfd3dd602987390ba61884057879906f229dc60d8f750bce))) (q (q (ReplayFast.packedGroup 6 0x3b4e7278ed2a397392466784d6a39337ac716898e9d7f38b475f51c79bd638b45434eb59c5a37ac75a51c59c5a37ac17e51c39c5a37ac2fa4e939c463a4a8e0ce47199a0a32669cccd1c8e20b271cccc91c72334c4414bbb999238e466982e49827304c71f8bbb15f937965da855f0c523792646cd9708160a1464651bf80de15d4500877d1eb546f65da88db089e37927fece2d1ff9361e6098bbb1b0d385e7198cc51c2d38567198cc51c29321e60b8c86a3772fdc41a81ad107d46e65fb86730d2a20fa8dbcbf7146620fa7ffcc2102f6285c7ff51b59842157c33b8ffea367308446d88211ffd3b9e2008ee7090e16e278dc1e51e361b7a7c9cf9303c935fe6bf81e4a363079419d83e2a35f079429a85d8a35b08044d18988a3570bc444386c10ab13576178888710d635728d4c2f10d8205627b9c3511ee623a276fcedf06a1469e1a883eb06c93c0e22b804d116225f26b8c45707263c0c6b84ed79dae115a76dcedb08ad34c61c985891a622bbc0354ea58726148c6b84d3b9a760e4a786cf0d06f20e4a737ce6f054e063278bc18d1e0a3c5a7c2c2811f0a352a7ebc30d113a3f5c7524eff861a3bfc0a651a58dbe04c43e14fdf80721b7a6bacfdf1ae93cbe26580c310ba3cbc1b251a38996030c35688d69e633cc42654fab9f56030a8d0c8030b11467e40f80871aae2d2c268519d903e2d2c0634b97972e0f5c40f4f33810e3ccc6ab4d0793b6341c1204d2f93b623a4697864a9e233c444ed519b93b6018404f5199945209027a7cf4f0481465e02685230fa9465602689af12f9307e41a8af3183d2fd641a867117e9362641a85251b11464e41a84a4a32320d448c518f8cd61d6c60f4db38cd610a46d9518d8cd604746c4518b8cd62c728c4c66b0f25461e3358088a30b19ac15f4ce782f618046734f5d82f63d7265cc17b0a8632e28c1c17b0e8946060bd8b84a2ff05ec35d517d8abe1cdc0a4517b8abe081467351798abe04ec65c4b9f8abe2a6c5cf4ddd8abe21fc6ee51778abe04628bac55f0d2d45ce2af8978a2e3157c21f516f8abe012a8b6c55f074d45ae2af84d8a2d3157c26f516788160d4c0a451658816107c6734dfd8816023c6fe516388161bfc5cf5161881603746ee515f88160f028aec40b0545456e2058972a2b3102c583515788160b126f4c0eb06e237a28aac0eb0ec9454e07581c8a2a303ac1364c4b956e2664625514f956e03a460f514d956e28445fa4eb9956e161475c514b956e0a528a4cab70309451e55b875ea28b2adc1c151438bfe0a2c6fe51418bfe236465c513f8bfe076c6ee513d8bfe235289dc5ff059944e62ff8a58a26f17fc58d5135886e153c0a45133886e229c5cf5131886e1702897c437042d44b621b81d2a25710dc0805129886e29ca893c4370f61449621b84cea2471cbc4888c1e979f1cbc1fb8bce979b1cbc1508bcca2431cbc01d511f8e5e2b1a88ec72f07cd446e39789f8a2331cbc39a51178e5e124a88ac72f1121444e3978592a2231cbc30a510f8ce60df460f510d8ce600646d9510b8ce627dc6f451098ce626c46c451078ce62d92882c6731525440e44382cf06bd440644384db0ab143fe4438ad91ab9325657a875d08c606627f8caf50eba3fc464a50fd91b6004467350fb91b62a5c6fe50f991b618cc65c50f791b61d2c6ee50f591b624b2879c8db0a1543c646d81dea1df236c3b7500997124022876c9251d7143ae3f58eb8a1d3083c6d950e7871236ca872c27d17e9438e2c08bf4a1c32db45e750df803e2f3a86ec42f179d436e5068bcea1b305bc6f450d78ad637a286ac9051bd1434e3298de8a1a319b46f450cf945e2f32866c5ab1799403e245900ea19722cc6c450c98c1e3622863c07d1b1143164cf8ce6a1871bdc6fe50c1893637f285fc9cf197142f604a8b9ea1771b4c6ee50b992da2b7a85bc21914ed42d64b180c6a167144420350b1934617c2857c13107c542b626d81589e5f3cbc09c81d89a53165c6944f5b944234a62508d289aab39446aa4fef9c823aec0c44fb39c6e3eca7eacfef1fa93d367168f4c9ecb392c7b24fcd9c5a3f32760c6691c46394436c80b51d813d9e7258f669e2738dc7894e839c463a0a763ce371842343c7634fbd9c4e3ef27e2ce231f893ac67118eb09fb338b42a68fd89a6f394469b4f619c963d827c5ce271f1538ee71d8f5aa157390400250a99ca22c62853ce510f054296728846aa147392c03950a19c960ee284fce3b0679427671d8536a13738ec46750999c76271284bce271591425671487c8a127388c53f50919c461b92847ce23130d42365fb89faa11739343895089976a163a843ce4d06594216714839ea10738a449950819c8a169283fce45145541f6722829aa0f7388c4a350799c5200fa83bce43004541d671388e2a0e739542de50719caa224a837ce41124541b67208188a0d739041c650699c961e7a833ce4b1291419671384b6a0c7389c05650619c9616da82fce4b1665417672189b6a0b7390c21c50599c86048282bce430441415671b8474a0a738dc59450519c6e0992827ce3700c941367138714a09738dc32a4b9f973e146a824ce551675411e7178194a08b395437350439caa03da820ce2916c140fe71483e8a07b3914368503b9c962d3a81cce27028540de713834aa06b392c11650339c96) (ReplayFast.packedGroup 6 0x34d47a78f02a57f38141a08e1d19394aa666f8cd925514af66648cc51a1a23e295dccc7198a41542ab904aa573331c662877b137a415295bc14f20194ad679691c4a56726f479c52b19a1a3d32957cd3b1d973b2c12352ad98de3a4463292ab992a2e3c5ca8b991a514aa660c92a79e9e3b5a952cf1522d6331c6628c651f46378e825835d1bc54a8e73792a19abe34ea8e8cbfd029e4042915d21719be33649155059a42e337c8cc9194a07b30142649022a42f357c7864b938bda431a71ad0b719be338c6834d81a12e461448951278572470a8dacd0f010a46d2685ccd51dad34966c790749a4f383c8e151fb96b6411a8adca452385340e22691d699d338344978cb71ac6004c74591c519d23a042bc915d16fa43d47e18fb505721f7c4d98a450c2232b46818cc922b647ec6748d271a4a342c830836d12023fea8fdd1fb144e18748938e2319a6379c0238d80a24f347c8968e87224e325c71a515b9a3e33247438cc7199633147068e8b238a33a48ad8f211afa44c48968f0b224e44945c98c97242e35b468c91fb0452474c6658cc90452187481e4b939d0e4274898912d1e16449c8928d4120a2325c67491cb23ee2e4c8e982291a324232681ce0d1d1647146748d031f412e4e5c991d120b140f66f383d5207a4a8446f909d23954a865c991d120ed38d683090a1075a47ac71a909c9d8b410c7628e68a53f1b646b3529d8db242a294dc28f143e44047f852999e663f9c6518d3a9827348c92e928ca0fb3ddc855907d0a020ea488a8c12a52f46b465e8cbf24a64a563ba8ba0a0fb3ddc855850120f94a4e64b92919e3635626c2c60714120c2c8288ee91e3323946484d4b9a96188442382a70252063414089b50ac622943124f059e0a080c3ed8f189aaf36146ab4f438d56383450f91c91e8635b2947cdc123b1487e7128775243e46b2946cd691e214a2e7f38f85028a3cca944ce4520c54a1e79b8f32a50b38e46a152839b8640e2940d133081949fe31e8f5aa4fb41ec93dc85524f337048ec527783aa476293acbc520f6425c5d481e11eb537866568c6315ae1fa48e491c306ba3782939ce8b217d49c68d88ea6a4df30c4871526d9d363ff2935cbfd15fe2054934d07b14964772933cc97244f147c251925e9e8f347c68c8f47244e3d7a932cef9216a467493292391e6d499677c90b5233a003c79b526383aa403a930cc97177e2f1492fcfdf1d4d497668f8d191f11496e64b8c63248f46c492352599c1e3ad292bcc9724ab3e4c8d78bbd1ab1494e8588ee32362325c923cd5d248e43fa7b5cd1f197e32f47088749209e0d3464288e51906418c5d08dfb1ed641c2928cc97173a35fc927d0ad16b23f7c5de91a8a49b2e3c5ca8b31237d492e9218ff1171e2cc2924d0b11dc646c464b8e731d4e491e5de8f1aa487327c6b08c9b1b06490c5c78c94a487327c6b08c9b1d5e360c6948b951929491668f8d191a46491468f8d23187e31047318f111dbe3c72922d2451cba398c6228e672485491669187cb1e3a3c42921cf1d1e213c366518f0ca4832764902523f992e3f7a75cc6cb1d7148f68588e731e1242bc64b8ea7177a469291dcddb240948e65d88d95218d48de43c8bb3094d48d67f38f85172e08dc7995233816a424a918c43b21d548be2df90229f13170c7c4522d99c2336c915cc192453466476d52279cba3114731521b98c639b490d8b8f172a46fa912d19519c24662911d0b719c2339468352219abe3c3290fcdb9211211340bc9113208d4176472905ca43b387c042860720d9319e6ad921b21f9344e78e8edf1a26399a630cfab1ec6344e6898e62a43731b490d4ff19fe231843ae877d033131866308c671ac1486e7568e6aa433381c8e45217959e47da90ace0705720aac909d1c91cea39927e8cbc31fa1484664587a31ac53e6671b89f31f313ce671b8deb1e713bde7288e371ded36067138d809f6f1a1c7118c071f6e3e744a34fb59c5a3ed27e7cd0f18423f3a7a6ce511e993a667258e989d4730846848ea29eb701bc2ba8a0115ea118c7ad4d2980de15d4500875d00b234a2844cdcd1c6211343304f979ca23e5a7acc5951c6e3d6274ecbab1d392e9e5d3883500aa4222809cd9b0cd62ddc8094d9d9b3a19ac3fb8786a053102c5af9028a41f366c55b841b202548366ce8ab70c9a1e1a905cd9b0ce61f6480952099b3a19cc23787869c27313446d85451c25423668188db0ade4232903cd9b03fe404a902cd9b03de404a901cc4d0e52384a900c239205147fe01e9028a3fb340c484908ca3f7340c3a9908c9aef348c6bb4fb992363ee27f9c84d17623fca747ce2d1c1e322c6f58e230ef615fc4de8e8f05f93ea66f58e2d0b2a3ea28fccc8f1c4a0d527cfcc8f1f3d47de6478e25029547d672986a8a3e7394c0df4e359c6a331c16051f19c6a331c42c51ef97ce38b440751ed97ce38b459b4e97981238c474b51eb9c92333c0684c0f981e38cc0824f87982e3e1a8f4cc151c8e29a28f3cc151c8e0fba8f2cc391ca62d72608ce351822090a8f1ce47199a1a025dbce25176e266a8f0cdcd1c6220228efcdcd1c6201c28eecdcd1c62120a8edcbe71c5a2cda8eccbe71c5a199a8ebcdcd1c6209ca8eacdcd1c6219828e9ce531485334671f8cd10bf947466638e350d61473e7188cc30bd547367188cc314f1)) (q (ReplayFast.packedGroup 6 0x363c737531ba0b2254455f87a725323e1464b92ed1fbe3c748e992a5026e41027a2d22b1e1e3d1c3e551d39a1a347c68c8cbf192e32f45fe8ccb199233148e98fcb176a4c444f58df71bf203548b48f450ef241bc8f151d39c121b646638cdf199633246628d431c760b4c3a080d50c223dbc89c8e871e1644b48988f21239e3f8482883ab1af21edc82b8ba123a54c6690b8e35198e33246668ccf25aa4ae478e87410db23a1c84f513b85a644ec06a531799c64c5c9158f0f1e8e1f2a98bd30516b246a46ad8c7124e23a9c7af8f6d262e3d7c7b690b525c23f9a98bc2471946357c33c8d3b1fce325c85992171c6a35a49569305260638f47ef92ed262b347c68c925d15fe205460392171c6a4c345cb814f13862fbc83d91d5176a37047738deb2622343478e89592627088c9615311997633046648cc513d632e44374de393de426c0dd82b5227744ec7908de320a14c3e6648cc51a862e5a986c815180e2eb40a7907aa573332466292b8a61720545d6814f20f54c2690b8e3525ee35a49568c0725ea205492e4d21a28e2f0c6c58dc32216477c6a38c5318954b9e90b8e351ad24bec30e89bd25ce371496e4c499892348469d53079e2a0292982cc711abe35fc859867919463d7c1238f6d201b42d495fcd3b1fcd4c0e6ad9303048e19e495f92f718e242cc6bf923f255a485c71a8d6924ba20545fe8c97203240345d5814f24bd48fe5ac90ad23522ef491f5303a16a3f9c97092f71ebe3db2980c61d25f54bfe36c909ca5fb172c21d89b918c14bee6638cc5256a415297cc7ff20494bde671922b1e1e3d1c3e552f59756406295fcce3257e3c3c7a387caa5e703549518f451dd14bc636592eaa5771b1c2b092d8a573350c8ce52cd9ab631c48d892e304b2440295fcf6d24564afc7b692171c6a48ac6b48e451ad6356c6388e4b259a33347238c971abe4b8c69d8ee31fce42d41238679216635fc65e8d191a3e498492e8a8917ca3eb416c92d9154e028494c8bed1d4e3f7c95c8bc7242e38d49158d69216a091c33c925d030e09e46ad8c71216635fc93091e11efd4ae67738e070ef64ae46638cc5001a1f5c78a90f520a215fc8e052b9a39e395c80d86f91cc63eac95c89bd25694afe82c86c703ae158497492ee9bb313946ec90eaa5df4b8c7718d5f242e38d46b48d6b1ab631c46518d191a3e497469d8aff1fce42d412386791f5a42cc6bf92d91b864bb49778dc31a763f9c85a82470cf2485c71a8d691c8a332c66284ad116e10d49518d311dd205048c08bfb23be395c5fd8d472112398c64992bf1f554bbe94c92ef1dc62fec6e18d3b1fce42d412386791c8a332c66291df1a8e395c7318e5d004a3eac22292bb06e6038473e91811dd23efc95189571a6242241a08c92a5df4b9c6048f1ca5db347c68c92d0a5cf485c71a92e71ad14ba62b092e31abe075c3638405242e38d46b48e451ad6356c6388ccd1c8e0ac469d8fe7216a091c33c8fad216635fc96c8dc31a32347c92e8aff25d24a6445b92a30c0e2e5c6958fdf1d4e4bae6c58bb321a14ba685992e925d642cc90b8e351ad24bb47318c3f1a8e071c6008f631c1e3b9a976d0b31dc6485c71a8d691cba00947d58e051c1e324c7738c0121114bae5fd91dea5d3485c71a8d6925d2485c71a8d690ef63e8c2768ec9238a26f430e8bfb23be351c7318edf1f56048c78e52e99dce30048ef8d471cc63b7c72e8223004a3c747d5844525760dcc07090f51dde460473490431a1a387466952e7a3be351c7318edf1cba088c78e52e59996331400687d722f239f46fb8df920dd47866e38187242e337c66c8bf923b207548cc82711db636345d8841d218d3dfe6ad8c71216a091c33c90b31afe49846e38cc7198a2e5c5fc92d30afe393482584ed227247647bf81d523c13dfe5fc8dc7197a476484b8fc91c5638946498dff1efd47866c6827097db061c63890b5048e19e48598d7f18de31945de8bc11b163f7c86892cf215a2fb45da8baf172e3d6c2bf91e121663b8c6e38dbd1dce324c3bd82b91f463cb490c51e1a59649dc77352cb8ef63e8c2768e811d923524308921897cb2bfc9628be51fbe3a9c96591dd23c22fb4733cda721a14b369668247216a3f9c7b68d5f194634ea96acd1d1a2e4b4696d8edea59b19e490b8e35245635a47b68ca31abe4b340b082d91a32347c92e8c71216635fc5ac8e4b1c8a356c6658cc5030e4b448d88fdf177a46ac65e811f154e4a8c94c8ee913aa151c0a08f151ede460c95d8e4d25a63b9c70392b90c3a4b52966cc710cf242cc6bf92171c6a48ac6b48d6b1ab63eb464b8d191a3e497457f92c5259a485c71a922b1ad24b1457f8beea59b3f7c9668ea6a5b74b6c73352e39ab639cc63892dea5c3357c6518d3aa5bf3c6c5de9270a5bb3d8c7d592db987e398a96ccb592356440496bcbbd1fbd4b5681091cea5a72fe47e652d19a763f9c7228d5b1996332466291011d4e047c5538d8b25464a6477489d522d24b3c5cb857f1a854b3e5d98ae121a14b369658bfb23b94b2e9628aff17f604b48ef8e631b52369c964ce5d258f03648688bf321d52fbe5fd89c323b92f969628a8915fe406c37c8be51cc647748f08e5d17de36a487552c58c2e0f2c961ce631cb94b0678a904a9a6b338c82c8f0f1ea22bfc90b8cdf19b230246a391df0446) (ReplayFast.packedGroup 6 0x31c46ad8e731e36485c71a8f451ad2497413c93051fbe42b49568d17262e4c2495c8bc3056e4a647a28f5f148241640de92171c6a35a492e86991efe4b2c9768f1ca5734b646c592829ddb4b847768a4120b2299c96c8d8b25d625ec863827117fa4ae2776d2171c6a3d146b4925d102a2ff497a52b98c7a3f127bfcbc30eae11ec85a8fe71a76333466792d51efd4b9e64b8d171a3a4ab45d69317260a485c71a8d5b25ce290495c8d1d255a4c1490b8e351ab63d146b4925d1d4e4c347ef52b9a5c23a9c7ef8f451ad23d7c92e9059102a09e453392d91e6a2f7c5fe907aa13f1d5c23d8cc719923f9c7b48d3b199e426c3d0909ea5cf34749568bad260a485c71a8d5b25ce48ac6b4925d102a3a9c7ef91d125594b9e6718f0f1e8e1f2a970cd6b1f5a091c85a92e11fcd34769828b592351345e7b692a91ebd44ee7b4853b1de14a966e390389b1f362c9674ecb9ede473a73ac3ab0452473c73a912697db187495ad2b51ef94ba66e491da9e5b3cb46a952ef9b1a4c0e5d88b92a4eb078479a4d7b9e6a2ea491fc1e104e14c5e6b59317178648fc6bd927519323d1498192751af61b1c0eb856125d24bba981d2171c6a35a493a8d7b247e4c5c5df8bc3260639149828d6b1ab64b8c92e8bed24ea42d49708fe697db091c6518fad1a763d7c16c8fe720b24b6451b80cd17da4a6264ccc9902c23b2a93acf6d25523d7a6bdcf45262e4c0c6bd8c97242e38d46b4925d102a2f045de8bbf260a31bc7488fdf215a32545d58f5f20b203348688d9117fa09c431e907aa6331d5c23d8ef91c7a42d47f38d3b189241645208abf0f4e4c647b44d7b9af6485c71a8d69247e4c5c5de8bbf17864c0c71e8e45260a35ac6ad8c6f1996331474892751fbe42b492e8c951756363c85a92e11fcd363e1238ca31f5a34ec5338fe725b2362c8688e471b1e4a64952913b13aa4c3c77488791cdd363e5fe8d8ea4eb326447e8ecb9a763b2c7d64d7b9ebe3db291fcf45262e2f0c9818e45260a485c71a8d5b1ad248fc6bd92751ebe416451b81cf2532345c123867921662fec68e925d15fe325c68c8d1f23be36d46e08dc31dce4b6449792e69a3b325c9714d17a62e2f0c6bd930324ea3d7c82c8a372532073c3ab847b1df248fc90b8e351ad238f472293051ab6331c6658cc9198a42d47f38d3b1932333468b8d1d1f122bfc95c8da717f6477a95cd2cf25723bb406a811f1e424b640ab9050a4eb35ec91f8e310d8e158497492ee9af73d7c7b652bba60a4aec6ad523fa42e38d46b49317177e4c0c6378e911ebe48fc64a8d7b262e2f0c93a92171c6a35a47af93032146328c69d82470cf248fc9859299177e3a446378c95216638f47228c71194a4c5c5e19275242e38d46b48f5f2606428c6518d3b247e4c2c94c8bbf1d2231bc64a8e311c7a39140de81351f0a378c97192ed1e3a4b2c952813720f1329693d91b1194a4b8a6bdd059039e0334733925ca4f73f9c5cb8bab198e331492e8815030e32a498780d522763c8493d90509953391c30390d11b2639ba93dcc07161e41ec93d8ee6994b34ec7f38b971c8a356c6528ca913de4404952913b014a4c3c6bd86071a62255c73752cba4ba061c40a8bc3194634ec09a8f851c7a091c33c8cc1197a301c8598cc71992331436c8ca7213a06ec15a91371e421a348288e2b161e49e47734ca79756388483d4de3998e33246628c651952329c6f1530ba62e2efc9818c6f1d2232546038d8f24b948fe982923ea4d73bbc85450a38eae11ec90b8e351ad22ef45df8bc31c8a4c146378e91216a3f9c69d8c99199a333c68b8d1d25aa3f7c7c490ad192a3dfc82c81cf019a399a7bfcbab180e2bfc40a8ef91c7a3dfc5d590b51c7a485c71a81bd026a3c747b486d91fc23a1c24290a31cae49aa7bfd2b91d12202c8518e5724d1363e5d5881517822efc6378c65088641ec31e8f5b1b22431a93acf5f1ed9399e57f8c071756399c8ef513b998e3314632913aa62f357c981930516b246a498b8d5b18e249c47718f4524ea363c7bf930516b246a498b8f451b1e3db40eb930a9eff416451b8f6d242e38d46b4925d030e09e47538e3d1c8a35ac94c8f7f1b1e3db49704f7f9fce42d412386791f5a42cc0b082d91fbe46ac5e28bc725da3dfc7f390b5048e19e485992171c6a3d146b4925d0d4e3c749658e070ef64c02965d1e11dcd3dfe5cb8f7f19164b2c7734d8f9ebe3d166718f44a4eb3d7c7b68d5b242e38d46b4925d15fe38c49828b5926064c2c82c81cf24ea4c0c0e7930516b246a498b8d5b1d4e09645f78fdea4eb46ac6e18bfb23bd4c2e9828b5923524c5c363856125d24bba98dce8910154c16671930524563d1c3e58f0ea62f338c7a28d5b18e24c0c98b92ad24e23a9c71e8e45242e38d46b58d69260a497440a8f5f1eda4c6c7af8f6d216a4b847f3531b848e328c6af86791f5a34ec7f3931b21663db490b8e351ad2497498292ad260638f472282b714824a6482c88fd14ce11447ef92a5001a32f48e78e071dce300c985531b972e4c6c9568bfd1fce2e5c85992171c6a35a492e818704f2205498293031c7a39146ad8c6f1996331463288fd14ce11447ef92d9178e053c65e92ed20f62ed493a8e3d242e38d429583bf25a63c747738d0d1bd64c4293ad299254a00344ea91cf1be637d46da906f24ea)))) (q (q (q (ReplayFast.packedGroup 6 0x22d4854513b9df244ec85a4ef5998e33146868ef4a65f3f1c847526b9a1a1d9c79f8e8310de0c8c935532d97f247b2995cdd324094ca64789010a64f3f7c85653258e8630d45a18dd121d54c6e6648cc52636350a991d2ad056e4c82776cbb31dd94c869568bfd25e936be5d98bfb181a2bfc3658c3521a236bc6d390e3027e475297ad2f525594c7e773892f05723ed298ecbfb125e3b9c6e08ca5a4f202fc8ea530194fa40aa7d8c991030e3b3c15e91eea3a72404689c39b1f6534d697f909f816a06ec74090929c7738ec76f4ef5888a39a477a904aa54b30b40a38ece9c7712bc2d392daa1b74754525907a98bb47546d290e298b7316c62e90daa6374c6c8304d6b9c0e359293dcfc91e114aee5fe92c9829e41ea68bc61d12024bea965cd5b18e249c298bd2171c6a4c5c9658d1725923d146b4925d04f24aec970927b1b1640e468b8bc3259235ac90b8e351e8a35a471d92ed1e3a3d7c96592bb25c2075c82c8c99255e4c5c92e827924f6362c9528ee71c0e37ac9678bff132236a49668ca31d7a34ec23b8fe7172e322c84f8d1725964b2495d92e124f6362c90b8e351e8a35a492e8f5f03ae41649678bc3194634ec7f38b971c764bb478e8c991b524b3475e8a89262e38f43d1903b114a4a8284fd31117ee409480a85bf1c9a427c94c4c998b9610ec75e52bba42e38d468b8f451ad2497413c93172576362c94152bb9c76485c71a8d171e8a4bb478e8c091ad2497457f8f5f25964aec82c8f7f1a7e47746d4812d1d7a4b3606c8c2f21d535ae9648e3b1a2e2f0c96593171ad64b8c96685611932362c6e18d351a264b9c48991852505344e67188bb1a2634bc915530b91763c7269acce320b234d469752c99eda4aa47af4e3b9a2e2f0c9659317242e38d471d92c91b163d146b4925d04f24c2c8e992171c6a3d146b4925d04f2345c9648d8b262e370c7d851d3a5c2474c8518dcb2071474e8e98fe7194634ea985d3171a2e4b246c592171c6a3d146b4925d04f238ec7af92cb259e41640eb928325c14b2668b8e3b2596485c71a92bb24f64b847a28d691ebe497482c8aff1efe2fec8ef91dd1b52369c0968d191a3e398c964523f99464a8271dcf6d25523d7a93dd3051ab6058416c92d89a2f4b2c98b930516b2485c71a8d5b18e2345c9388ea71e8a35a47af925d04f22a244c8840f24f6416471d92e102c20b646af8fdf235648fc9578ee71bd6381c9858ca31a763f9c68c8d1f25da3c746f1930125321dec6528b9717fe322c2bf9311256a2fdc72689bd202a11dc7318e5d1f56372c6e89072994b378c3538ca4a60316fc81d8be11e69378e2e5843b2585329681d901d0df21d0c961530ba62e356c6389271242e38d47a28d6924ba09e49828ea72596345c71d92e102c23f7c5ac82d9235648fc6af92af1dce2f1c5e28bed253249d498782711b1a40e46e590a319464afc8e950a38146069c1d592dca55f42cc33c8ca3255d48fe5e38bc5254a3cd46c6923e97db13f47038beca3a732f45cb8c8b0ece343479f931105a637c4765530f978e2f1413c927525de09c271dcd5b1e8a3d7c93d90591d4e325c90b8e351e8a35a492e8aff260a3f7c7bf8bee9a27485c71a83cb1176185c6894bed8ef62fb293dcd5b242e38d47a28d6924ba2bfc96592bb1a2e075c97093051d4e15846958fdea62b0d245fa52a1a5423e1284fc77b256944f60bc91470e3640ec80e86f90e863e0a68bcf6d25523d7a97fccc7199202d497f52e797f6370c8ef4f3f9916332466287671e7d4b2e64b92cb177a2f0c9738d17262e4c1490b8e351ab63f7c85692ad1e8a2eac5fe8d6924ba205413c92f51c7a44f4973930525962ef47ef90ad255a2ff490b8e351e8a35a492e881525ea345c7af8bab1786427c5339059157e1e9c6518d3b1fce3e149768b971e3a4c5483d509fa5ce4c149658bbd1fbe42b49568bfd242e38d47a28d6924ba205497a8e3d1a2e3d7c5e192e1213e4b9c98292cb177a3f7c85692ad17fa31c46ad8e731e36485c71a8f451ad2497440a92f51c7a2eac5e18d170d3249ec5e18fe7194634ea93dd0b5172e091c65186791a7642cc654927b25da4a641df833f20f63c747c28e211c75427e81f9059026e2afc8b48bcb213e346468f930f258a391c733513da5b2362c81c90d1250636d472392e1227a3f9c6518d3aa27b4c3c1698f6f227a32f4820cefb20814c565d58bc1177e388431e8e3b04e2391c97bcd9121a14b2e64b8d1d255a2ff498b9305242e38d46ad8ea71fbe3d140a78d6924ba4b2c6ad92171c6a3d146b4925d102a345c7af93051d4e3f7c6af92f725ce34749568bfd199233145339059262a38f44a88abf0f4e328c94c8d3b1fce3e1468f92ed172e3c7468686d923a62c8c7e58bb513d61d04743912d1af23f82965cd7b25b14c5690b8e351e8a35a492e881517fa4ada6bdcbc7178a205413c8d7b20f54bde64b92f71a2e4b8468e93051ab631c49388ea71abe3f7c95692171c6a3d146b48e3d1a2e328c69d8fe7216a091c33c90b325da4c527bfcd191a3e4b1295ccd0d25394c265918d78a5ef325c68e92ad17fa4c1490b8e351ab63a9c97b8fdf1ad2497440a92b6a5cf325c9734eed9b2621e486852e7a5ce2ecc5e08bbd177e345c98292171c6a356c7ef90ad255a3d146b48f5f24ba205477692e7177a) (ReplayFast.packedGroup 6 0x4abc98f93171a763f9c65e90b51cca091c33c8e3aa117331c66f8cc519b23c548ba904b1f460d748454e3b9dc6381c6ff8ee726a73f24649531d9c7a4b8c6af8d5b260a4c7c5fe9317198e33145d584471d4e3f7c98e8d7b1c9a412c2768f6f197a4732998cfb925ea4c7c58f93309f734bd47dc92db25ae4ab495f81bd263e485c71a8e3b26a53ee67af90589c7738ec58f8f1ca5eb325c90b8e351ad2497496b92ad17fa4c146ad881526423a9c95b8fdea63732a46a1931b05a639144808f6f25b235946c58db520714c7640a92bb029e2f1c5e2931f25b64abc0c38e3d262e331c6628ba904e235ec65e91cd001a3c548258fa306ba3b9c963c1d523dd35ee5de930516b2356c72289011af646aa998ce3d25b64b5c956931f260a356c9988d0d102a38f496b92ad258e38f496b92ad026a328c96d931f262e4a8465e91cd001a3b0c36c90a8a58f34745fe814f176a41ea998cfdf1ebe41646af8ea7175632a49988215056e4bac9a191011c12329e4808e98a663343498f9317199233149988d429a3b4c7c98b9332a6a74b5c95692171c6a35a49a9925d1c7a205496d92bf260a34745de8fdf215a4ab409a8ca317fa4c7c96d9317198e332495086d9197a47340068bcb194e427268ecd1d255a4b6c95f8bad260a356c75392bb1fbd4d4e96d92bf242e38d40de92ed1e394c9e0fd809121bd4b5e98290ad25ae347260bcc15182e0a5a990d305177a4c9c990531f99c64c7c6208c4524563c3c75e87caa63f4c7c9a992171c6a35a496d92e117f649747bf8aff23be47746d48da7025a4b1c75e531f992e4c7a733c3631cd14c7e9a98bbd242e38d46b492db25c22fec6e6930525c63f7c8568f5f24ba416457f931f255a2eac73392db263a4afc9709353242e38d46b492e324ba20549828bbd1fbe42b498f92f51c7a33246628bc3255a2eac6548d431d12202c4378eef0e8244b497693171cae4d7c98d90a11e3a14a46868fb9253a47aa733d1df23ba399c6d2812d027e438c62b8ebca63f485c71a8d6924ba2bfc96d935317864abc98e92bf25c22fec98b8d5b19160e1498f92db25da485c71a8d69263a4afc97093171cae4d7c9358f1ca63f4b9c8ef91dd22024c7c09686791cb63af29a9d2171c6a35a47af925d25da2bfc9a99059192e4c329a9cc9726a638f46ad8c7124e2497457f8815260a2d648d48ea725b64c7495f92e117f64c5c90b8e351abe3f7c9a892af13862fbc78e91d51cae34346e0926b1dce4ab46f592bb176a4c429abcccd199e428295fcca3257d4d4e6ad8c7124e24c145ac91a91d4e325c92e8aff102a4c7496d92e1262e4c1490b8e351abe3f7c9a892af17de3c7472b935324d64d5c956531d99c64c746208c4524563c3c75e87caa63b4c7490b8e3524ba35a26f4cbb317f6477c8ee8da91b4e04b46f490d31f0630d48764e7f99164b6c6658cc525420c5c80d903b1c8e158c72292f31cfd4c7657f931d242e38d46b492db25c22fec99192cf1b4e3dfc8ef532395fe4c7490b8e351ad2325c98650d59fee39a2986cd5b1d4e4b6c97093051fbe3dfc5f7531da42e38d46b4925d25b64c749708c0918622bfc90b8e351ad24c349af91df23ba43540968ebca61b2bfc6ad8ea7192e4d4696d92e1260a3f7c9af8beea63b4c7471e92171c6a35a49a88f5f25da416478e930d192e4c8c79192db1786325c95792e117f62bfc98b93051ab636bc75e812d2682351c8ee8ee71b6a370c72b934f25b14c8e90b8e351ad24b6c9868bbd25c22fec40a93051fbe42b4991934325b62f0c9578aff25c24c146ad8daf1d7a4d046a38ee71b6a370c68b92d8a6a3325c971530d9c7a4c145ac8d5b1d4e46a498692ad192e4b6c9708bfb15fe4c5c9828d5b1abe3f7c95789c31a562fbc8ea92d91cae36d46e08ee71e464d3e4978ce9269e4d448e4530d992e4c146ad8ea725b64b849868fdea63b485c71a8d69263a497286ac6cb176636a46d38eb921a94d866e191d4a63b4c7490b8e351ad2325c9b053638a9a48a29b0c99115fe4b6c9708c09186237349828d5b26be2fbc8ee91df204a3f7c6d289d31d4e2ecc871535f8446256475e531da42e38d46b4925d192e4c729aec8791b26442a9a4ccc7198a4d229adce7923914c7690b8e351ad23d7c9769059263a3c729acc52923d54bd69568c0725e94c7e7718db51b72370498f8c92a6af4b6c9708c07256d4d567068d16a63b3c8c96d92e117f64b8c6af92af1ab64c1457f8187102a4c5c9a98fdf215a3a9c9908daf111e3af409693411a8e47747738db51b8a370c72b92d9263a33a49a791c5045234647b14ca9999a34ec6545353a5b64b845fd8aff030e205498b930516b2356c5de89c31a562fbc8d491d52356395c6e08ee7256e4ab4447931d19d24d3c7e09351936618448548ff721214d3e7648e8b06c6004c6aa8d5121514afe5cb8d5f257d344e6899342a69b15fc95a4fb38ef63eca9a5c22312b23e0a9a4c90120a14d1e8c29036a68b1ffc952922898bb373440a8aff2022292c46e8c5ca687357c94c4d17961e345a9a0cc011b82351a96dcf6d25523d7a65ccdf119713b7e76f81a701464b6a99fc2ab1cc94cf676f870b0d1e4b6a99dcbf925d14ce618b901aa66f229481d5335a3524ab276ad09d1daa3592999ccc9198a34344f5933185a621bc7b78eef239a)) (q (ReplayFast.packedGroup 6 0x478c6f592e51c8a3cf480e8ebd1cae4c9473492dd0f1e3e9c6ef4d139f7242846458d7b21da2a2498f92171c6a35a496d9317260a356c68990a11f72322c6bd90ed15124c7c98b8d3525ea3ee472b8ca31cfd4bd665e91cc9a273f7c7538ae125d64b647388e572146407472287091a2542866bd92db1abe4abc9718d5b260a43b454481871f724c7c98b90a11af64b6c9718f5f1abe4abc6ad930521da2a247dc931f16b22f145de8bc725ea00347e38ec31e2a2f2c97f923f062e3df496d8fb91af643b46af92e325ea00345e592ff247e2dd46be8f411f8e1f5c845930c9efb4d0c5f68ee71efa47841cd91aa9efb4c5c7d18d632122391465b83232076395c85450a19fbe3a9c5df8bc115c24b3c9758da71b224b641388e09214200343eb8f151efa4c7c70492db1abe4abc97193172116407472b934f1dce2fe40ea91d89efb4d0c5f6839b1dce3df4726932ca14332f473252f5977a4b6c544931f1f72485c71a8d69262e4c145ac8d5b26a2395c85193251d7a1be481d92f51c8a02849a191ab1c120e6c7328fa30a4e13b474090909af74b6c9768d5b260a43b44c88a89112a3ee490b8e351ad235ec3b387a30afe3c7491f9343193242847538fdf062e40ec80d874314ea3af403390051d6d35ee96d92e325da3d7c6af8d5b260a43b44c88a890a0a3ee490b8e351ad2337c66c8d7b186232647b34d7b9e3a19a427e923f268635ec00687d716ea3f1c7a08d7d21164c347ef8ea715c22ecc79e8ebd186a129c0f391991db535ee96d8fb909fa4d0c8768a89263e485c71a8d69262e4c146ad8d7b177a2a2498f8fb9242e38d46b492db262e4c145ac8d5b0cd213f491f9343062e4c3c8d58e711cae4c748514d7b9fbe3a9c57092eb25b235ec73850058f664012850cc9918622a2457092cf203636c445292311d794c3696d8f5f255e2a2444a931f1f72485c71a8d69262e4c145ac8d5b19be33645e28bbd178e0c5c064930f2356382481d90351cae391c3a18ebd25ea4c3462d8171142a3894800919904e21b5c1738aeb1db642847739319125e32dc6b691c51bf608a47098f62a1432fe47eac7331fa9422e7258e450c26328c87a8e7d199633149518ee91a3247027edcdc7180a13248ed533f9bfe4cfa7b3cbff242e337c66c902520461ffc8cc923f1db612240a39342a61f2a9c98750ed9e464b6c9718f5f20b24bb46af92af1ab64c144c8931f1f72485c71a8d6925e63c746188bff21da345c7b3800d1ede3c545e585791a32347c9308fdb263e3ee497192db1abe4abc7af92ed242e38d478e8d691322345c7b387d7262e3dbc2bc8d1f1a320ffc8968b751afa43d473e800d17962ffc0c38cc71992422c6699061214224041d6836d268647ac96e8acd016a42747278ece9fb74b647ed8ea71fbe2f1c75c8ecf1c9a4d948f0934326ce3b9a9b5cdc723b14d66830935921414da660280c123b54d9e3bd8f7ca6cb485c66f8cd9028e48a275cccc71992393c3ff923f016a42727edd31726ae2ffc618899125b63bb497592f12546391c75e906108ee3f6c3fc9025079e4b72845d31f1c123ee490b8e351ad24b6c98b825f1f4e379c826908b25ba24bc9a193211dcd345e5ff921719be336472b8785095e169c81192dd264727649144f67a63e4c5c90b8cdf19b235946da8e071dce35cc8cc8edaa1db2ffc90b8cdf19b203cc13b9343247e1ffc9529228a5e74b6c9718f5f1abe4abc0c38fb9242e38d46b4931f262e4c146ad888f163e4d4400687d716ea0ffc7b78bcb1afa3984896857925fe4bcc98f8b1f1f72223c6ad9305030e485c71a8d69262e3bb487692d925d64bc47238ebd20c242846279358a5e73a9c7ef8bc5178e4d5c68c8d1f25e64c5c447931f163e347c68c90f521da39046698f6721420eb48f552f3a5b247847738bed1c0e4d0c9878e45116e12b495192dd0452387482150ed9cfa4c7c58f888f25c63b8c96d8d5f255e4c5c704934f1dce43b485a8247194619e49518d1f04be379c832906723d63f240288c92a1db1d5c23d8ccb198a3f9c79b8d3b04be33347745351997a4732986c0c9105205c48135319925e3f04308908ea643372442d91da9f73325c90b8e351ad2497440a931f1f724c8496d92d7255a29045fe8abf247e4afc3d38e3d1c964c5c90b8e35198e332466281871abe4abc98c824725da19e478e8d0d0db232f49868e3b25c54c36732800d22d22f2c4f5909d176a388483d52d7992e4b5a990cc972641396e55390389b4b36442f68ca99b12435a7b0c6d9247d333e1418d30a643485c71a8d69260a356c96b92ad17fa4c845d5925d1d4e205495b8fdea53b172c21d8f829af7395c851870920394c6e0c1861d1cd14c76384903aa6434b5c95693051ab6497440a932123a2497a998c5cb08ee409297ac709149a40ea7dccc971f723d7c82c4fb9a42e38d46b4925d1f724b6c96b92ad25ea38f498f92171c6a33246628815030e4cc498e933125ae4ab497a92171c6a06f49768f1ca63b357c97192ed1e3a0efc9a1931d0f0a4c6c9718d5f17fa061c71e931f260a356c5d584471d4e3f7c6bd908b0cc64a746668ccf1ec14c6e98d8ca91a8645a4651929ca6374c146ad8ea725763f7a98ed2db1c7a357c98f8279262e4c146ad8cc9198a4c7498d931d1ab64c1440a8ea725763f7a94ec00d25b6) (ReplayFast.packedGroup 6 0x38844808e09242e38d47a28d6924ba26440c38fb91c52331c6628d65001a45b478a8fa320962c3c7268ee71d9e32f466091ef1c9e38ac34650a1a1423ee467188ab20b23c3c7a387caa1433f7c7a28f5f20b220cc7535239801e48e2965c7d70fd2382490b8e351e8a35a492e89911ebe3ee47148e711cae408c7268d13263e4d0c7738b0f23893b5690b8e351e8a35a492e8991102a06f46058c311ebe2eb47dc8e29198e3324689900b17263b3c8118e2104e2393c72b89e3247e253476a4c179f7238a498292171c6a356c7398c711a1a246c60b891b1f7238a498292171c6a356c5e48bbd0a3e4abc96592e119862c7c7a28d6925b249747388815001a0ffc7b7912d0af2330468f90a1200a3df49a14c179fbe3c6c8808f451ad249740c38d5f1d4e4abc5df8bc117a2128c9708cc3163e39c400683ff1ede3b0c89685791cd242a47268cc11a32347c8508c17242e38d47a28d6924ba20545d682b720162e4c13889e31ec1305e9a19355088a4ba677392e925b9428648d8d0d1d8642a46018ee70db237ac9ac846522f132667b692a91ebd4c367dc93051ab64c3496b92ad0e06182c7ef8ea69bbf225450a900f057a409a986d3051ab64b6498692d7255a2eb46ef92171c6a356c7398c7119324d0c850930d19324d0c96b92ad17fa377c7dc93051ab63d147af90051fbe305c6388d5b1ce62ff48028f1b242e38d47a28d6924ba061c7dc8e29198e33149aa8901261e4b847048b1f1aca003478a904b1c9a11146af92af1a32347c9968ee6982f41644198ea6a1433d149768d691ebe3c7492e81bd102a42845fe8eb0a1433c6c8508bad037a485c71a8f451ad249742828c31182e4abc4c88f5f17fa3ee47148cc7198a240498792e11a2e39c40068f152692412c5878e4d1f754c3e7dc930524ce356a7b3cc331db5401690b8e351e8a35a492e81871ebe3ee47148cc7198a2f24455851f255e416497092e326aa2c7c4808ee71ce2003478a904b1a32347c7268445265b4ba496e4c99a5ae4ab45fe8bad242e38d415b8c99261a4b5c95682b717fa2eb46ef8fb91c524c1490b8e351ab6331c6648f451ad23d7c92e88151efa3f7c8058e2111e248fc36c909d03763dbc9968fb91ab6128c753532da5c239c458f905910663a9a986cf6d25523d7a7becbad056e3ac273fcf6925eb23c48054d359b9234b268ec61d161e4ad26efcddf25523d7c7b64ddfa5ae4ab45d68e3d242e38d46ef93431e8a4bb46b48f5f24ba347490b8e351e8a35a492e881517fa38f403b923f11e2402a68ecf1d2142485c71a8f451ad2497440a8bfd1c7a2ce491f88f12015428685090589bbf2ff45d68e3d242e38d464c8bfd175a38f47dc9305242e38d46ad8ddf17fa2eb471e92171c6a338c75888151ea23c3c915925d1ad1377e7ef8f451ebe35a492e8815201623c491f881120b220cc7534c999e8a3d7c9768d691e3a49746188d13102a264476785c9201532e647392e59866481279eca7d186a13942534fb999c63ee46208c4524563c3c75e87caa62f0d9c868531fa42e337c66c9362a5a72f9c0c390e3047a47627ddcfb11dcd478611e91ee9f73325c7dc4f3f925e4712979cc33247543b690b8cdf19b24b6e39992289f733ee490b8e351ad24b6c9828d5b19be336487692f31abe4b8c9578f5f24ba4bb40c389911e7e3c748f093431f763b9c96992db257e322c98f93171e794b4e96992d89e7b38241cd8f3c9e7f4b6c95f8c8b263e330c98b8f3f1a1a21bc8b48e8325ca0f1c65c52d3a6c64b4a979d2f325b643b495f8fb9242e38d46b48e3d0ece1e8c2bf923f26863d7c92e92ed13223c743ff8d1319323ada979cfb925b643b495f8c8b242e38d46b49317260a356c66f8cd925e6357c97192af1ebe49749769059030e26446ef92db257e4c7c58f8d1c9bbf3c748f0934323a64b647dd8ee726c64b4a7ddd2db257e322c98f93171c0e1dec79ecd631f8e4b928f0d2db1abe4abc971931f260a356c68991e125ca381c7048ee71fb64b62972c00d263e4c5c65e8e64a3c32ffc96d92bf19164c5c6648cc51f8e45a45e5909313d63ae405a8bf7247e234476752f3a42e337c6718cd91c7a0e143b387a30afe416491f93431e1e34bc3ff8f5117fe26449528f4f1e0543b67dc92171c6a35a498f92db260a356c8768d5f25c64abc7af925d25da4bcc82c86a7126e12fc78e934317da3b9c8f092db21da3d7c97990590c5648fc97692171c6a1a9c78e8e3d263e3ee498b8e0925ca2f2c97f52e5801a32f473251e1a5b24bac7538fdf178a2f1c8f052f3a42e38d46b492e324ba061c96d92ed1ebe357c95790ed1c7a3ee498b93051ab64bcc78e884d138e4d0c91f92bd25b24b9496d90ed25da485c71a92f31e3a271c91f884d268638f47dc93170ef63cf40068fc71f753cf698f8e07262e32f473252e59dce485c66f8cd9180a4d8c7e652bd873624047d184ed1d023eee05a9090a5e7485c71a8d6924ba3c8c979514ba53a452c8124d13a42e337c66c8d7b828e48a2876d2171c6a35a492e92171c6a35a48768f5f25da35ec78e90a19862264490b8cdf19b22ffc9988ebd0e8648c48cc8dd71db535ee6bd90ed1c962a2498f8fb9242e38d46b48cc3262e31948508c8b1a1a344c00687d71f763f1c8b48ec322d639f487a8b9b257a391c6608d1922f2))) (q (q (ReplayFast.packedGroup 6 0x350a63cc14505662e7a709cc6b1a9e3d2c7579249260a3bf45d48d5f1e1a42dc6b08ca31a76053c76c8d1f1a3232fc6918cc1197a42c47048bfd1c262ea469d8ed921623abc7048cc321421e6c4028b2f228a345c7378de7249a3c247e491ad0eea0f0c9ab82c909a63e3489c916d22ee0ffc51c8167107a2d5477d91cf18f234ec0d5816b1a6240848038f8505663bd263cd06318f231cc34691b50db21794810917b1c3a37b487d51b59f0a472c8038d3120b613048bd8ed31c3e02748da4e13a0f63ac47598e2917b62f5c19f8e651f0a00345ba82b31e8245b47a48c5b235a47447e48a5f1b76061c503818124ba444c68b90471cde30f46f38e13233631dc77a8f729c2732f47048e6516ea35f4006916d1e820cfc7c282b3175233048268d6d19023b743468fc91c5e060412f8d171cdd474678486ab1db9316e3ba93569c5f254419f83bf232a3e1436c9244a00f447488d814f067e0a0c0488f87200d49366f38eaf249a38246618deb0d56287c99687e9081a3b247458f411dc23e348988ae316ea251494b8efb239e38bc87d8e1f1c3a319c81082c309de1a3463d8c7f20c644d40d591f49a2f365476a531d97fa42845ce8f4b1fae42c477188cd263a32f465f8d5f1ab23c3494c8ed91a2e32b490d92231fba499c753925d1e8e3f7c57f922d029e270c5f78f9723aa4bb472b91ad1b6a37047848b0f1a8a10347648f8d06c62e8498d8e251e3a316c9b24d179ab23b648588ee31d5e2ff47118d4f18d64924949924d260a147c4e18efd1ac2345c5d481971e123834355932d0fd2103476490f31cfa3e3427692971c5e3e5c1bf8d4d23a238f470989011b0a3c4c98c4e138d564cb47a089451d16272476484ed0fd243d474490f11c1a065c68c8d23207e3e2c8f18e12a6cb088c75e4e13a6321bc40158d431aa6051471c53198d564cb47a089451d92001c276840d22623e343f48e0d1bd6065c68f8d19197e32ec6918c67069a072c7ac8f6b164647fc8fa90c1226a0f541919132a6174c2c912531b9a1a4c6a74dc145056644ca98ecb9d1e9642c477188cd1d5e3f5c5fe8ca31a9e31ac850931d173a3f5c7a58b311752318c8588ee317fa495c9498ed9029e147c83d9355100a3c248a38e0d0d563e5c76e8e9b252d4c766b08d5f260a3c3469d8cc1197649249338ea71956488c7ee8fdf24ba3d1c0a7881515fe48b483d92b717de4bb45da8e3d067e0efc72b8f851e3a343495c90f90c913eee50f86ab1a894cb650f8d44a61f100c8635323961e48627becb311eb53d966f3825f20993b5620191089deb1b64346533591e24cd2974d07b2032388452b83bf0d1a3e1436c8f1ca6ab2ff468b8a4b017e41ec9478fe900d949fe31e907aa3772eac5df8bfd102a46ec93f907a9f2f36e484451bb9b2236645d58c0d17fa205486890c720f6406462984030fb623744a883bf23ce438c8dd8424a6af0f0c5d04c99902a32c46558ce1195a318c66d8e371c12330c8588eaf1e12470c7f08c991eb63ebc71e833f077e3e1495c8f1c993338dc7b08c9921f636549ab4c999c6e3d8486390fb08064d5a7f0cb1f0f0a3fea9abce6f0c0e097c70e906112363fea68bcba91b822ff48ea837f2322353493e4f619b2e379c86384031cdd4cce833836120d13c0e8ca868b2332335478151af869a44ca857cc37187a439a6accd59215e46bc753921aa00b4754825c7ed23ad305e4178e0d1f854ab67e491aca42f36d46e08e951e114c169268eac9fe349347f850a1972e3f9c6518d5f1a7542b685690a11f7238a498292171c6a356c9568f6d25523d7a956d2d7257e4ab46af92e325b24abc7a28f5f25da305c90b8e351e8a35a492e92ed1ebe4abc95f8fb91c52147c45592e120b238248258fb90a3e4b847a28f5f1156416490b8e351ad2497440a8bfd257e38a4686891b163e40149998e7126862ed40068eb11d860cfc7b090a8a0973c748258fb90a3e4b84455905917ae2f645e38bc5132220545fe92bf1c52344c1df8eb31d6209c45f98d171d9e39c472787ff057a00347b7923f201e2f2c2bc894d0b164d5c64c8fe0982f3f7c7538bd31066128c82c92e11c12305c70492171c6a3d146b4925d030e2ff495f8fb91c5233246628d0d12362c7c7cb8e71001a45a47618d431cd242a428c8e4d0db248fc4789355242e38d47a28d6924ba205499a5355a68624049aa8ef525d1305e78e904b242e38d47a28d6924ba264440a8f5f17fa337c66c83bf2016172495291991db54cd619f900aa0974d0c504904b09da3dbc65e8e64a097240490b8e351e8a35a492e818717fa3ee46638cdf198a33649a4904b161e39347738be723b647bc99a8da3047a1c5c8cc90e3261b30b476d4c9988be34c299ac187102a2ff47d891ef17e6215480550a1a14242b67dc93051ab642b47dc930516b22ef43059334a15b3f7c8568ea70e064ab2980c8b7260142867dc93051ab64b5c95690a119324b5c9568bad261a3ee498292171c6a356c7398c71182e3b549868c9925ae4ab460b8bad242e38d47a292ed1ad23c7492e8c0b037a20547584ed59fbe3c6c8808f4525da3d7c78e8c31037a357c75392af177e2f045e884a325c2382476a93431202282470492171c6a3d146b4925d132220546058fb91c52337c66c900b1eca3df472b84af0f0a408c99192dc9efb) (ReplayFast.packedGroup 6 0x38f47108a570c7a23747c28f5b1b32364486390e321a238cc7239187244a24045338efb001a3dbc8b4916d0af2350c34687c520bd384e6518bc31a762eac5e08bbd181a2ff412386792166353c63590a1197a33046918cbf1a32347c9288f4b24924c147c98efd1ac236646c88e131b22366476c90b119462f0c69d8bab181a2ff425193551e1238343558a1f23a21fa42068f2b1d123b847c69297089a3e5c0bc837f0aee444c6a68d89221641ec80c8e331c8e388452b885511ba38f46a1868d1f0a3fb41f28c57217a3894585921f1a7a34c461e8a631f05384e7eb8e091c2638246358d4f178249249828efd1b223b646b090b11a3e346465f8d23198232f45e18f0d216e328c69d8bab177e2ff47178815100a2cbc8a8914522123b540588e330fb6466c7378de7249a3c247e49321235a1dd41e18c5b0592134c7c6916d1cfa0ffc51c81671cca3bec8e78e2926f6395c885895101b2391c9be8d1f1a3239140d5816b207634c40868f2ea6fb418c8368c731c3e38743468c6709de4082717ce091b223b648588cbf197a2f0c7868bab1c5e00345ba8f411afa3d248e88c5b235a3f240c3818122123b543ed8e6f1bce4de4714883326f63d9412f937c9c5f382476c90b1197e330465e8bc31e1a2eac5fe8e651df638a483d90191c42295c42a88dd1c7a25441df8e2f1f0a46549228d0d26e24dd40c08fc923de46b47268c5b26ee4a7a709d299032e384c0cb8e091b223b648588cbf197a2f0c7868bab1c5220cc732800d16ea3d0478a8d7d1e9247447c58c5b1cde46b47e4818703024424719820326f6282448093829c27384c40a8805165e4514884910b1c6647848dc8a091202299c77d800d16ea3c546be9382a3732f0c786836704064dea8f0d1051db242c46078e6f184e30ac9268fed23c23c22709cc6b1a9e2f041238679216649447a59249260a35840cb8e091dfa36446cc8ed9216232fc65e8bc31e1a2eac6068bfd20f640647108a5711ba38f47c2928b270246b4709800d1e823c548e88fc9030e0604884910b1fda38cc62b8c2b237241443d3890126f5384e71e8e0918d6353c5e082470cf242cc9288f4b24924c1477e8d911b3235848588d1f1a32348c6608cbd17863c345d58c0d17fa399477d91cf1c263f240c381812212442c7f68c57185646e43d3937a9c27065c78491d126e21aac3f4840d1d92179436c8e9b15c643f4810802d1d8d4c7664b8ca3214246a45ce931d1e9642c477188cd1c26486c9108d5f197a347c7ee92611ab23a9c92e8f471db23f7c91692ed22e6053c0c388151db2328c6318d5f1a7648849118cab19c232b46578cdb21623abc7048cc317fa353c71b8eb3236a4c640a788151946318c6af8d3b244232c46558ce1195a42c47578e0919862ff46a78eb31eb646d400687d716ea3d047a4915f18be2e840628e251a6247cc2c592631e1234e48e18961102643ea98ccf5b001a3dbc8d68b5b00163d048ba85791f92403c7848a150b16470c7c28d31263238a445592251fc225341d6845f20cd45ce94c814f030e20546518c631abe34ec9109223243632c46708cad19b63abc7048bfd1a9e45cc0068b751ede3d047618f4922be15e4991923d1f9246b462f8ba1018a389469891f31caa1d24668881519c2336c5fe8ba91d623f2c95d8e3d244a38a43c290610c0e39bc6ca90c70406466476d4cd19eb6075493191ef0ee23e148cc85bb1db6153478e90a3257145ce911921b195632b46578c631d5e38246618bfd1cca3bec8e78e29244a4aec95b87a7176a2ea478e8f5b1a1a428c85f8e8b264648f46e492769c272e747a590b11dc64c749498d5f24ae384c94c8c6b1a9e3d2c7579249260a3bf45d48d61194634ec76c8d1f1a3232fc6918cc1197a42c48509173235a33444648197175232f47048e2917ae39940068b751e8235f48e88f8b1f92297c6dd8e6f140e06046ca91132212411c1018c3d221d334695d8cd1100a1aac8a2927a99a33b648508c6b194634ec6a78eaf260a3bf46b0929922e646b40cb8ba9029e42c47048cc3257620145978d4d228a3f247848edd1bd649343f4840d1d923a2c7a08e6f21e23a2487990f509da2b8c5ba8d9519a2399477d91cf221238cc8038c83005a174482a90fb005626f48ff5007a25a3c2c4649299032e328c69d8c6b1d363e1471c91cb200e41749938d30a36f08f487151879856315c1b387a7181e461c8db52e9a44632b4657901925d22544770922507fe3bea98dd31b1e3946ee2518aff102a2eac5e08bfd237649a29c1cd41190641429c0c7750786316c9bfd17f21794df663a9064a6f73d446918f0f1e054de65d58bfd20f6406446e895126e94dde76182c8a6eb36446cc8c0d220e442c76a8fed26e7315c8f353719e124744355936f881a4db6770868ca6cf1e9c55f8f1d25623e1298ccbfd25764adc5da83bf1ef73dec8bc51b59cca3bec714922512a24ada759d22317fa2ea47598eb11f963c7471e833f244a3e1477d8b1f001a3b0c95c4ef59da61a328b9c197175238243ba83c318b60b242698f8d22d23c548b990f507fe28e40b38e651df6473c71492bb165e31e471c900720c6365c6f3910923c638cc6a1818320422e7c63f90550d6a1ed48bd4b9f98f245dc8b6868d173e0d3476950079aae27cc3a48d9523c6408488481831c66)) (q (ReplayFast.packedGroup 6 0x3a2c79091d1242e49f462d91ad089a297c8b48e290d8e475457f837f0aee46448858fe51c9a3f4c737836720bd45a665e8cc11a4632ec790927d1afa43d4744912d1d0e44a47708d1f1a3232fc7c5916922c624045918aad146235e48f18d430fde38e468790990bca3e82667d299243e46b47f18fd717f636e4667921f235a400c7148f28a0073704465882f175e36446cc8c8b1b062e74606908f0fbe004c7c68d7d2006380c8d68fc9140e06048c891090fb6448c61b8c3d21d1400e5fc8baf1b2232fc65e8bc31e1a316c8d68fc9030e06047f48ed52212244c73787db1f2e3d94149937a999f474478493710fd210347458deb0d56305c727801321f238a46a48bf71a1e422471e87a31f4205e41bf8f8519f6446c88e8bf522663e1c46e8b0b199e400a86ecc9722064c746518d4f18d642848d48b9d1e963abc8588ee3119a437466d8c63195e32b46708cab1962486c91092231ac2357c69d8d29191632f465d8d191a3e3f749308d591d4e49747a38ed91fbe061c91692ed265e055c1cd892f253248f45fc93211f924ae496e91ad1fae384491d532f994648847ee8f47245a4bb492e8991030e486c5ce8f4b21623b8c46692611a3e346465d8cbd2142322c6af9223195633846578cdb265e328c9108f47245a4bb492e8aff24363d2c8588ee3119a498465d8cbd1916488c6558cad195e15fc9998fd717f6270c69c8bf924ba2bfc65d8c8b138637048ea91d71c524c6c5be90f91a1a326478e4d399a7248f43f48e0d1f6a43e471486c71a1a4c2c8ee532fa532421c69c87e91d1643e40098bf71a1a3c745ff91b7244a378c2df8d7b204543765ce8f4b1d5e353c63590a121ba382465e924924964c1464582d91ac2399441788cb265d43765ce8f4b21623b8c7578ca31a9e31ac8508fd717f632f46608d2319764a4c92b92491abe2f144e18ed924964c147868d3b19163bf46b0882f119643746358d4f1d5e4c146b088cb105e322c7868ed913862f1465f8cbb1a46330465e8bfb216215fc6a487df16fa004c7708f8d1afa3a2c790921723a249f462d91ad14be3f240c38a071fd2444c4898f971c520c6c5eb9169208e240461e8c132329437694c90dd119620bc64589c3197633045fd8dc1222237c470191ad14be3f240c38a0703023fa488989131f2e38a45eb908f208e2df46d08c3d21f2304c5fb8d0f1db61f6c399920aa2233704465882f1916270c68f8cbf198232f45fd91111c5247541bf919124f23f2471591ad26ce4a5a888cdc1119620bc85b89c3197e348c6608cbd17f6423c3ef80131dc23e346be8c5b235a297c7e48187140e06047f4925d2222444c4898f9706362f645eb90471b3e30f46b48c13232a3d947378ed517d2087c727868d167a341a86ecf0926e247446f58e0d0d56305c3f4840d1d163cac71490f91f1a004c68792971a92319c6dc90890f4633ec8a38f85217a03247128b0b21ba024469852c5a58a477a7f1c2d91fc6423a90fce030786232c4178c8b1a3e32fc6608cbd26ce316a794cdc117f23f247949088a0bf46549bd8c19182548ee732800d0fae2dd48bc8f4917ee34345d08f1d12c2132487d91ef233238740ea8edb1cde3d6c3ed923aa36f322c1c286c71ac5421e6458ca32442488c6558caf173a2fe499092dd1c224ae47eb82d91cca00347e391791ac62e6c5fb8e3d070a3c749128de320794ae65fc8ce119b6370496d91daa667322c16c931b1fc73f1c704800d1cc9326611189591d7945ae72e80251f5534a664a8b8f172a34a298dc57f1ac54cbe997800ca6cf4e041648fc722da45dc6a48e930d1a1e8c74eccfb1da549f67708df121f2343c6338b3d069a1a348998cf31c253f4e4f9830b1fa5458e7908d7d21ea3e2c8b491631202478a8b1cd7d1e4245a47c591630e923a246408c8307aa1a346a986f123fe319c86085e5196a49f28b1cd6d1bf63ffc6338b3d069a458a93ece390c8d45a68268d411bee320464190f90d1a413c6878cf318cd3ffe68786f11ffd384e30f8c83209d440e88190ff173a3d2c8588ee3119a384c5de8f1b25b2486a709d2532356486a98ecc971946353c850931d17862ef469d8e131ade486c7a58e73234a45a476c8bc31e1a360c7ee8f47245a4bb492e8aff030e205468f8cbd2162488c6588ce1195a318c6518d3b17562efc5fe8d4f094649f47cb8e9d1e1246b471e8e0d23764a645878d3926ce103476492251f1a44c427683631202317c5d080c523e626f4829830b1cde364c86882dd1d7a04b48ee8e5712b24c6a8b4cfd722d238245de921b1ce6469476c8bc31e1a360c7ee8f47245a4bb492e8187102a347c68c8cbd244632c46708cad18c6336c5d58bbf17fa388c71b92e91c5220cc7329225001a1f5c5ba83ff1ede3d04761916b22ea35f47a48e61225a15e464c8e2d1f924c847f191ad25ba317c5d0836d0f0a031482693331bf647ac821894d2572421a8b4d2991c122ef490d8e73234a3b645e18f0d1b063f747a3922d25da49740c38d1f197a488c6588ce1195a336c5d58c0d17fa45a471488331cca48940068b7507fe3dbc50489011e823b0c7a4915f225a15e4991923d17ce3f248d68c5f174203148f98785266647ac95c8f1d23323b6c2a68c2d236e47ba8b4ce09102a32b46578c6317863c345d58bc1177e30345fe901920f6) (q (ReplayFast.packedGroup 6 0xe140c38a07232a444c6098c3d208d390e4658dc717f236346cc90b11dc64a4c6ac8ed9173a357c7868cbd2142421c8d683c31bfe315494c8e9d1df6390c5f88bdf098e293c42b9145186e476c399912297bf371c6c68bc5197e330465e9097207238945ef8be1154e2e848ca82c922da1a347278fdb1b8e36346cc8b9d186e48248868c13030e34fa721cdff1b8e2fe46c68e4304f2293c357885722a645146c48ed50162476c3ed89bb044e441c65e8efb239e395c9bd910f203a31048f44e439bfe371c6c68cbf198232f484b90391c4a2f7c5f08aa717420b247c6916d07fe1a3477d8e4f232a390c6c6923b0fb6061c9bd4e43a2123f6a890cf091c0e396c8d691211c52182c7f88c8b051e3f0a890c8c90bd236f47138e5b1c0e1aac6f58d8d1a3e346464b8cbb1a46330465e92b904f2131c3579185222644846a692c91fe2322c465828f1d2a3f0c3f4840d1d923a2c79581d721f24494770912f15c6004c5ba8d0f1a1a1a346a491cf21fa40842f290bd1caa3e147cf80c91c86438418b8829232a47946098c3d1dc9303e7eb8dcd1b862fec4d58d2b1386485c1bf85771b0246b48c88d4d186e389496492091fe244346078e011a7e3c22607c3c317420b247a08e951a7e3c228a4ce07195a3c3471481d71e6a4894050911b25b9441684991c31cde02d47f0860726b13e1e8f19298a2373914553811f253239bc9b9c30b0afe1dec959537597fa2ea40a7860b20f54b265fe8ba92591396e70386ab1bd632fc64b8cbb1a46330465e8e5b1c0e1aac65f8cbd026e4dd44e44e5b9cb6381c3558cbf197a00349ba8b749cb7410464588cb1d2a1fa420690f91dc23e34687868d18be33e487e5041a08239929bacf411e92486463a93569a37153480a4c37986e30f48864e9d8786232c6458d1f197e330465e800d16ea3f1c8b691771e921a349ab8c5f18ea33e46a48e930f463b4a85ec88b0ece1e8c74e90bc9fb706043e391db1fb614ac3d99245204e1b647c24c559bfe0f0c4658c8b1a3e32fc6918cc1197a15fc3418d490fbe004c1038ee11f1a44c4742868d26ae317c8e789df19f247cc8b28a0b1d8d4a0e5c58a9f1b86362c5de9283212e2a3c45b8aa7176e315440d535b991615fc3bd935b1a9134565fd8dc31b02425c05f8a4f228a476285ccdbd07fa425a8f1ce0723c548866c58bfb153e370c5d78d99181a3e5c1bf85771226362491087db221d32965fc81810aee329262acbaf1b322efc60691072216479c6208c551c7348248864d05991615fc3418d490fbe2df47709129235e3a6c7448d051c7242e468790fca1732ebc4f586471c66391c65451af967a46ba72fcf510b8611b47878e5f2172345468d8c451e61453640290e9228e3e5a962c6ab17fa1c0c5d78d991b1630345e192c511e22374940914d175e362c597806d1cb64dd28a6d01926f2254442b9039088622dc8658d89229a10949b990d6a58b4b143558bfd0e062ebc6cc8d8b178230345e1907b0f362014597806d223644748859109230a3e1c84b9039151e488488280d9019a2a9c1258f8322924a02962c6ab17fa1c0c5d78b8b1b162ef45e190e920f623c4940937910ae206c9624e5ba30a396a8a4c171200144166cc92211316462c88391052292479c62a8c531b661bf460787db231d303e6079081184e41227aac5c31ea9488661b8c3d1b65445e5fe8703175e36646c58c0d1b8e445c7e48181228a44148859109100a293c83d9379207223744c592211fd9445e6e38bfd0e062ebc5c58d8b177a43a483d885523b2281c8a29117149e4b12910cc2b181d43a66c58bbd0f3601b488b9185258949de5fc8dc724ed47ee6de83fd23f5478e8f19218a0073bec0068f41213347248f1c35d238535e668690f8a2c715fc7e9ce070ef63ed28abccb1195a318c1558dff267e2dd48ab8f4923f3317c5d080c523f136162388d84a2d30a3c7038fc2a4fb2dcc742933f23594b3668690209a7f476c612910ea58b40e484b8a8f176d4a0694c928b0b2a4a0490c523b9b8e476c4dd8fbc999f38f42dd8ccea57336f42f490969f6f053c4e18fb6a0ef416c4cb9076a10f371c7e485e9228a293c84b5217935617a46c04ccfa04e3e126c0cdc31b02475286ec18723b54c7612386792166325c881931d21ba333c7a58d6f24a1333e5e18f0d177a42846c18b9d197a330465d8cbf1a32347c6678c63195a32ac90d92231fba490c739925d1e8e322c8d2922d1db24bb490b81872142322c5e18f0d244632ac6708cad18c6336c6c18b9d194634ec5e08bbf1a9e2fe4843815707363f2494c91ad26424ae470192dd24763f5a843cbf913222bfc0c390a119162f0c78692231956338466d8b9d210e4a649998fd71b824b145fc818717863c346868f1d26c647b2962d0f916fa4c6c8db8e29258a489290bd23d1c1a24bc8e487e91d1643e40098b751a1a46dc78e9225242e347c68c8de317fe497457f8d3f052636a48ee92cd025a3af290bcfd705b23992667ccbb1a46330465e8d83173a42c46518bc31a762f045de8c0d1a9e31ac8508f9324923b64925930519163bf46b08d99175e20bc4658ccf18d6353c5e09249260a3584465882f1dfa2ebc6c88c8b177a360c7c98ed9197e32ec6918cc1197a2e748588bc31e1a2efc2bf93331a923f5c3ef8b7d0026081c7e38bfb1f1a) (ReplayFast.packedGroup 6 0xe148498b7d040e43e47428bf71a1e34348e68fed1db63dcc72b8349184e4052836cd8b175e442471988cb2142322c5e18f0d2216425c81c8e471c4a39144c58e6f20da27548bc8d0f22f63b6c59e87db1a0a4a62607cfc518d6353c8d48bc117223d2c92493051ac2232c92b8ed921622ebc6cc90a119162f0c786931d1b16303468f8cbb198232f47138c0f1f8a31ac6a791a917822e447a59249260a35844658baf1b3242846458bc31e1a4c746c58c0d1976330465e8bf91b8e3c9c6e38bf924ae3b6465e90a104f2061c86391db1f9246b462a8e9d253239944dd91069e4f49747938e2b167a31dc8ec8181228a30dc5278d771bda343c8bc90f9001a2df47328efb1a9238a482f857f222e40e2793cfc518d6353c8d48bc117223d2c92493051ac2232c8508c8b17863c3465e931d1e4e38a404c8e65001a3f1c849838520bd3c9e98e8dc71f8a31ac6a791a917822e447a59249260a358446592571db22ebc6cc90a119162f0c7868d8b181a32f47938dc7175e36645c88bc31e1a362c6068cbd2142315474e92991df6417c5539039149e1abc42b8d89186e1f6c8a74f27a35a3f240c09145221630dc8848a4f1c8e304c71990972072389468292990fb62a9c76d905f1a1e3c9c1c287ee981f3c246f5828f181e1aac72d8e951f864a648d687e9081a3a2c7958e291b7a43e4770912f0026343c3468d49217a389484b82790d5e215c6c48c370fb6304c76d50959fae42545fd8a9f1b86232c5d78d991b1630345e190a11e52329468a91ad186e38941e18d211a0a293c9419298a12b3c241478c0f253242547009221235949b677e93051ce649448d28cad1ade488c4038ed91e9642c46c18fdd24ba3d1c13c818715fe2644916927725da3c249368cad19162f0c7868d8b1c4e39d4703922f1c5202648ab9163244a46b494c83fd20ea4a1445b86071cdd48be7038e751e1a488c6558cad1916425c85c8e25235a48bc5d08bff1ef60b22936cfd71b862a7c5fd8d472112477c84b8ebd235a389401282231c022e8496e926d1e394ba67eb8dc3153e2fec6a391df21a2314c75e4e759c0e3c349118dbd1b9646b496e922f1cea2ffc78e52859c8a2a9c256922525ba0e140eb8efb0f0a3dbc2bc9060a6b7381c2bf91e326b61fa405a90f11d124a12917ce071e1a488c6558cad1916389c8ab81d7229248947128ba105923e347a0917907fe470c8f18bf71a1a473c72692991e3a395c9175095851e232c6458e951f863a2c00989c91a920e1484a5117954e4a62883ce2920713f168d48bc1177e4c746a78c6b1f8a328c8d48bc31a763c345de8c97197a4c747138b91175e3d2c8588d83220e318c656921b1fba490c739925d1e8e1c0c5fe9117234a205457f922d1e1241ec9768a4b26c23f5c703904125d23a2c7c3510797223d2c8d48baf1b322e2c6518bc31a764c746c58bc1181a353c6359249260a3fc46b0870317fa441c8589257178249247f891171e121aac76c8b91192e32f471390a11c0e396c8d68dbd20823a2c90c8c7518e64b12883cfd71b86453483d9019149623749b0837f0aee244c6c48bf5220e442c9bc9185230e315c8f34fc596623bf498292511ade201c7a58d8324863f745fe863d24ba20547e25251848e19e4859924924a23d2a820c9c916ea41028f3d0391316479a607cdeb0afe322c65d8d231982318c46586ab1a922df400990f91d16343c75f81cb21f946a68d48b9d1e9642c477188cd1ab23b646518c971abe34ec7868eaf1a3e346465f8cbb198232f498e8e271a9e31ac8508c0f19b6318c6568ce11956486c7ee8d611d4e498492e8f471fbe205413c81870ed22bfc544922d1a564bb47eb8de1243633846568cdb1e1a36349ba8c95191636847869223243633846568cdb1c4e37fc8ab8e2903ae48949b98e2717f2371c8ed90391d5239349b18e45014239bc78e92dd1c3a34343b383ab1d894dce91e93731b964b7473a8f1d1bc6446c79a8e2517c22e8481d82c90b7e3d047c353739c4e40e47548e45154e0284737929926e64b726d0d1ad1b7a3f2495c8fbd247a38a408a8e071cca458c912800d07fe3dbc94c83851f8e3d048ba912d0af222dc8824de19eb60d5c0f09277247a381c6f08c8b2292455c7329163235a003494c8dbd11922d6c8fd8f4122f2403c6d08d9f23862fdc7de8e4d2332294c9028eda9bc3381c786922d25da488c6558cad18c632ec6608cbd1c4e490c6f08bfd0c164aec95b8bb521f2343478e87a7077e48948019298981f46a45ce8f4b21623b8c6ac8ed91d5e32fc65e931d1946353c635929324922f149828efd1ac236646c68c0f249242c477192931ab23b646af8d3b1e1a3abc71390a1224249248588ee32526357c78690b71ab23b6469d8eaf197e32ec6918cc1197a42845fc8e431b8e2fe46c68b8b1a762ea40a7860b2576421c3cd8805165e01b48d69119223a45148849185078637fc8ec91db1c6648ec84b9039057a393494c8e2517c225fc7228ba11a62304416488e5199e4b02721cff11916232c7218e2917b62f5c08a8bdf1be237fc8d68fc914be061c503915524ba444c3448d3d1872304c8ca838521261f7c5be82071dc243e47428bf71a1e34348e690fd1db6395c59e868d2336393c68d8f7297bf232c6458dc7197a39940068e9d1f8e46b48498fc914be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240464a919b186230cc6fd8f731db6257c7e74c859fae128c6549018a1d343a46c88bb3100a2cbc8a2937922123f247378d571c6646b46f38e03190943a697a8f8525160acc7f7910903023f248d690e59c064e027f7cbfd1b322e445e18f0d17663034719800f083a39bc6ab8edb1bda387c7f78fd70946370483d88dd21c93fbe6f38d19197e32ec65e8e091bfa3fbc5ba83991df647026a6cbfd1b2236645d98c0d0e06371c6a68dc71716201487491451f91353683d885511ba47648728ea9a2120602654cd91176608545b78ca89f0f3e1c85a8d051fcd345e20e91229f3b0f2c30b8f829f0f31ac6a79251260a3bf45c68f871fe22ff46358d4f24a24c1477e8b911e962f2469192571db242c47719293197e32ec6518d3b23522ec45c78d611f3a31ac6a793051dfa2e447a590b11dc64a4c0a78bfd17923c346918d191e3e495c76c8cbf1976328c69d91a917622e3c6b08e091a2e38246358d4f260a3bf492b8ed917223d2c8588cbf197a328c5e48d3b1ac246a471b81971d5238248588ee32526053c92b8ed91a3232fc6918cc1197a2f2469d8f0d1c4e38a453392c920be2cbc6a6937921be39bc6ab8de7249a418c78483b5179a45fc9b94ea99cca00345ba8f411afa3d248e88f8b18b639bc75491ac9a2f4a642f692830f362014597806d1a9a345c88491891cde365c88d8f09143e319c6b68d231e1a42dc8cd91a71c12053c5fe8d190b8638a4533905f21be418c15b8e45035605ac8158d310a2a453c81a88e717c135b67b28d6d20be22ac86f4f9d9fae31547ce8c751e122014597806d1c1a287c8a3937926ae3e5c7378da7235a379c8c687750bda355c81d500389da413c7ac90c5805643128bdcf411f523ad4015917aa077418c633cdeb128a06c47a090fb2392387c4a98c6697c31d0c8d1511b97223f548914ea9a6f206047e4537398b646b26d0ce6522cb00345ba8f411f523ad40159164992b24040cb8e09209a0ed47428e649bc338dc4028b2f228a4de47378d5718af379c1858c84a1bf389458587751a6246b428a88c921bd32160cb8e271f9246b43ba9063128a0ed478a917f252e38ac64291ef1c9a41528f3c6ab265a3b24276840d0fd216ec74d802d1e253f562f68bb118663f529bccbb1001e365488452f597fa04d497a4bcd971e2e347e48a07228a2f3440292c8a58b3ea47794c758a3e4b229abcbfd13863ede28f91d49f3b37045fe89c30a3e47547ce92c89f0f2e447a59253171a49447f88c6b1a9e4c146b08bc91b1a42c477191a91762495c76c8f8717223d2c9298b8d24a23fc46358d4f260a35846c690b11dc646a45d88dc7197a32fc94993750c163edc03690871fae46148d690971bfe38948208f4926ad3e1e7848cbd25264dd47db8b2f1fae442470385ed20824a6474590a09ef717b46c450e597fa406483d83f910aa43947f491d8979342c47718bc92525488640a8bb3244148be40a8d9117661c0c5fe90c7244343444bd9018a5072eb415b8eb09a4330d48714f559c063d527d2ce091f49345601292c29eab1dd46b64e5f9cbe31047aa4ca59a463d1c79550bd9b1a2ec438190c7115e4342795c7cb1e1d4ade7038eb4a35346a485a8d051fcd3dc65ff8f891322378c2df8f709cb7254472d9019256e2eac92f4f959f2a42a272dc8ab1066497a914c34f2451445e5fe8f8913221e9c6f18f71a0463adc6178c2d08ee3dc2883cdbb220d4c3680583b720f53ec65fc93631f6246649864c7783aa4b6c8f74f959f2a473a883ca5f1fc93a76149831b2521315628f84a325213c9e6868d8b89de359a78fcc41188a3c7c6c5533597fa4cd273fcbfd1c7a16ec73f4d8ba16e30646838f111b1534166518d5f1a75480690090faa3f344947c691f8a0db045404c925e981f3f7c54f8ea6a20b22dc6925163a0722a3c84b535b9b8e476c8cc8c271db537be5ba8d7d1e9241946f78c5aa5a73064781504b889a412c8444e758eea3a6a974cc9120d546867228fe708f60f2430991a11e6e2c2c6f390629d5b3bfc33c5305a60a2e64756509597f2476a936cbf926413f1687c8d0f21f9428635591e29b17335476d515197f6436e40a8aff21b53c4e2ca8f131eb2319a81ac951203240d48a880b0a5634ac47b4531d9c7a253473f51a9848e19e485991a916b2233477190b11e9635bc6bf51a9994646a45e18d3b1e1a4c746c58bc1177a2efc68f8d19197e325c65d8cc1197a353c63590a11f8a49b47e28ca323522f0c69d8f0d263a362c68f8d19197e325c65d8d23198232f463590a117222ebc7a58d83212a3f7492e8f4715fe48b497692e921622ef490d8e73234a30345e18f0d175e336c6708d8b218e39d45fc8dc725a630ac9144e759e1238cc76c899104f232b46458e071cea4d6c71480991cca458c912800d07fe3dbc94c83851f8e3d048ba912d0af2100c882535b9c0e09e46568bc31e1a362c86890391c8e4a149ad9298a12b2e447a590b11f8a4c748d48bc11786325c65e8e271a9e31ac850925724923b649828d61212a3f146358d4f23522f045c88f4b24924c146b088cb24ae3b648588baf1b3242846458bc31e1a42dc6518d3b263a362c6068cbb1a46330465e8c0f1be237cc6fa8db51c0e37fc78491ad17f23f240c38181228a455492e8c372212293c3448c13233641b4714809920be) (ReplayFast.packedGroup 6 0x32146418e1320a239347198ceb1fca3b6c8aa8c33240e374c6eb91a2a6f337045fd8f0d216e4de44178e2701e624046c087df00263e346be8f211eca32147378c811906003c94b904f20a2297c7268ceb1fca3b6c8aa8c331bb6481a9bcd2991faa3b6c66a8d06a003304c78690b71a46466c92e8cbd194634ec7048e65001a2dd47e38f411afa40044178d811c7a328c69d80f31eca09dc44792991cde3e147b991d10ffe30c45ff84c926f22a847675001a0be47446b48f0d216e466c5fc9001105e3824732800d1f8e360471e8b751afa2ec499984fd09123e2c7b98f851cde30c43ff800f0ac6129c1d1914b08d1400694c8fd51db633546834cf18796185c7985159a2b23c848278d5319e2049c6fe4cf184fe33c470a511d98624ce63539024a28f451c38d9338a5130d346834bcfa28e1c6c1bf919118b646b48838e4d26124ce699c8bcf0ac6379c73753099c6e3e14945909b2612413a5e7c1790c562f3c89e8e2525113c1e64589c317f6495c76c8cbf197a20bc6e091d502f20dfc8a38f9d23221c6c783911d1c420ce47c2862b062e406c53a8743200205c47c14f079a921f7c7c69294a67318ac99c52959b822fec79491d9235a38ac7019294a23f37048ea911b02f13a5e71e89c317f613f42448f731f0a30c474b88bb0ffe3e6a9a3cd9f208d3e6e7cd90249b43381c6d050878396421a60fcec91d16400c0098c7f1a914a062f49036a3fb13e48fe50e19c0e4a648bd800d239e1ea416486b71c5234ec8708c8b02fa13e45dd86ab0d1a3c6495c91ad119217a481b84c7179e3e1494592812136307c80150e19c0e38a48fe8d491c0e45ec1648e2118f631fc63e83391742478c7c291ad1d920c5c46485e9200643847229346983f1cb47cf4bcf81920c5c5e752b99742317c64189df19f2400c50591f29e3339145a08f18a22b3ad47d49087805635da8fecdeb0afe1d8427e84891d2a1aac3f4840d1d1643e4770912f23fa1a3466a8ed29f0f1a9c811510f9196352278ccd3111ca400a90bc75708f63be45c88eff0cf242cc6bf8b592206328c7a58bc91a763c348588ee318d6353c92893051ac237848d492171c5232f494992571356045476c8fd720be3c647868d231a323c7c65e8d8d17622fe46e3910f1f7a39146fa8f869e333c247038e65001a3d0474a4df597621a0c0798d810fbe2df40098207225639f47908e851df637cc6fa8dff235a3f240c09379221239bc719906f1e3241426c0c8cb212142660e08e012131485e6c68b911e9642c47718c6b1a9e49449828d611792328c8d48bb11bc232f46918cbf2526495c76c921724ae3b647868d231a323c7c65f8cbd1b1a42c48d48bb11b023c346918d191e3e32fc65e8d8d17622fe484391ad221e34fc7c34d819e120a3c7038d811c0e3c346918d191e3e495c76c8cbf197a36348d48bb1172245ec164800d1df6417c88a91ad25721abc6c4841d183d360694c85ed2212215c95c91ad038248642068e8b1f1a2dd488a8efb20bd485e7eb8dcd1b862fec69589c306fe485c6c08d89235a30dc71285ed1e124a6470081c122f60b245d0511583822e8462f8e2513be394c6988b410a2a3cd42638857222a447c9bc8d871e0d3e1e94c85ed2236432269fcdff1b8e363434188cb07864dfa887cd231a323c7c6c68bb117221abc42b8d89083a443a9bfd09722c638946988ba111ca4dfa71ccf15209d30de6c68d9917222e3c1bf8577232230dc69f8e389bc337847c390b51a0a3f9a7c3cf87177a2e447a590b11dc63c6c6358d4f24a24c146b08bc31e1a348c68c8f1f1826492c92e8cbd1f26364485b91a917662ff46a68f091aea0adc2f69109231a2cbc58b856d266a40646438e290e0631545ea90ff1fae16747068a1f1cca30c4619919b001a3b6c7b98f4107a647126bacb911e9642c47c38bbd1f2649449258d4d1e122ff46358d4f260a358468c8cbf1a46330465e8bc3194634ec76c8f0d23522ecc94c85951aea389c7068edd18d6353c92893051ac22e447a590b11dc6348c65e8bc31e1a31544198fd720be459477d4edd8d563b748bd8ec905924a5c8748e2718d6353c9828d6117223d2c4028b2f228e4de47cb8e6f249a3f5a874d2f520324a2c71e8a412006240482f4d7597fa36445c88b8b177a35d45d991030e061aac8748fd71b86453480c907b14964d841bf85771b1225ec8854de19bc242d46828fe69bc331ac6a78efd24a24c12642c19712023502874ce0723c6453e7459040995336445d98ca920322cbc88488af221535365fe8bc31e1a348c68c8f1f1b222e448d48bb31a9a17b47ea914f219535365de8b911e9642c47718f1b2352353487f8bfd18d6353c92893051ac2304c65f8cbd1786328c69d8f931db236445d99299032e43a45de8b911e9642c47718f1b1a9a43fc5fe8c6b1a9e49449828d6118263e4c76c8d91176632144028de1228a380c9564c85a5ea3e1494585bb190a31ac6a79251260a35840cb8b911e9642c47718cbf19762f0c7868bb31c66003c20e8b6f1cde355c76d90191bce387c8288ded18aa13b47eb8e0922853216884918d030215b47e48c87235a380c3ba8c85176636448c68b17032e32f45e18f0d192a2904654905f1c5224046a083b51d0a399264acc1324ba348c65e8bc31e1a42dc5d990191c5220cc5ea905f0b3a)) (q (ReplayFast.packedGroup 6 0x354a8d9ce7d0d56232c3419133235e43f470f802b152246cc7748cb7117a35226d2c2b720314cb60cb8e9b081a4cb25e1cbfd026a4ca25e4d1a717922f0c7868da51bc2348c68c8f1e9b4b327c64d8d051b4a35828d3cc9f193634146d28efc9f274c1477e4da59fce4c1485a92509bc337846d28bc917863c3485b8bbd1f2636448d48bb11722170c6918d191a0a49746098fe7233642d48d38f4b21623b8c67890011fae37a482f8bfb2162348c78690b72336469c6828fe7216a35a468c8cc1197a20bc76c93791e1247447068e8b22aa004c94c8d810bda404a9bccbfb1e1a4de46e08e03235a3aa452f8e13253137a65e18ae11bd133c66918bc31e1a42dc8cd91a71a3238a416c86c71fae417c6788ae1221537a674e8cf12217442c2bb8de89d532ec42f68ea89b4b34145e48bbd1f261d5c23d8ef917223bfc33c90b31afe2d646f08fe7216a440c6d28d2317863c34609925d1a3232f488d925d1a3232fc6918cbd0132435a88dd05f17863c3485b919b234e2e447f390b51e9642c46c88bbd181a46a45d88d99171e446c7eb8a9f17163cc4784837f0aee0a3c7bd935d253239bc07990c908e23dcc75192169cef39dc732511ba162328c76c92131e12371c88d8d1725321a0c0798df51b0239142d4820720ea49f46985213851e1aac70392129b4b38a45e18f0d24ba346465f8d23197a3f9c85a8d9123522ec45c890d720be075c7eb8dc317f636945c88fe7216a3d2c8588c0d177a364468c8bc31e1a348c85b919b234e38a40eb8fd717163c243558405119649746608cbd176238dc34190c91ee6187475f840d1d923a2c770836300261a346a484ef196e35dc7348e57036e4b9c751857726ba39ba6d2d2990bda3dec6d290cb06fe1b2c6a38c4a9e632fec6e18c0d1a8e4b9c7cb8f310d96314486c8d9d1b652e2e5fd8dc3176236645c58d1723223ca48b190971a8e4d845db8f31027e19d461a8bf4a19338dc5fd8dc317863c3485b919b234e2e447f390b51e9642c46068bb11b3230c4864817906fe15dc8c8934b23262fd49ae8f09069239bc3558d07204a11c475f89c71d924a2c80150c997f6370c6a390c925cd435e5e18f0d216e466c8d38fe7216a364460691a9176236645c88ae121b2435c88590d3230a3fa48c98f7b0aee14c494c9315178638f427e84891ee63e146188bff253a4be298ad3151ee630dc3418b911fce42d47a590b119463b648d48d3f1e12428430e8e071d923a2c1b18f1900262dd476091cf1f0a395c315901c986f3f5c6788de89a7f3f2469f91aca62b464c6188bff0d4e4a7498a902497932f2485a8d051fcd40f6618884d207943261118f309d533aa47e4511b8bda36345d88bf922364322862c0131d023a2c75f81cb21893dee6c68bb11ef5341e6b481cb1a0d46461bf91911f9230da68bcd8d17622e4426386af1a2e362290bcd8d23522ec476d841d1b114a36946919497932e447a58bc91e1a42dc6518d3b21623b8c6358d4f24a24c146b08b8f1bc2170c8d49217105e348c65d8cbf1a32497494992571e3e466c60991a723ba3c3468c8d231e3e42dc8cd91a724ba2e446f082d90d8e3f5c82f8cf117220b647eb8e2917de270c5fd8f0d216e348c8cd9257197e32ec6608cbd18d6353c9828d61105e328c69d8f4b21622e3c8d4903b13862fec7148ed91c4e328c69d90b11c7a1d8427c8e972532447c784937123a237ac70686ab1c9e1fa420690f91f1a2fdc55192971ee63e5c45d8f9aa07740ec5c882d91fae270c5fd86c71c52495c76c8d23105e389c7a590b118d64c2471492571a3232fc65d8d23198220bc8588c8b1e0e3c246f58e0d222a1fa47648c1f21f21d244f981271a1e4802984c8cb2612232c4e18bfb1c5235a465f8cbb1a4632f44178f0d216e37048ea817906fe3e748c8912919664a248a38d691c060cbc5a491ad220e39348278907235e341a8a3d381228e46b400991071c9a45628a3cf0d216e35a4944837f232646444658e29233620bc9c091ad220e39348ac91470bc60ad44f68bbb1d8242747b98e4f2239451e7c2862b228e44f44a28e451c7144a61bf919111961b1c7148cbf1976348c6608cbd105e35243ef8b7d00263e348948e87225a35f47908bbb179e37c4701832f169243e48d691af220e35dc7268cef20a54c2678491d11c1a1aac84387e9081a3b247a090f11f1a3a1c89684ed128a2eec94b93091f2e451c7ce8178a0774a6425f911f1e12383489e8e450792184c6988e6f1616379c81d51dda0023f5c5fd89c323ba2fec92b8ed91e1a42dc691919b1a32330465e882f194634ec85892071e1a42dc8cd91a71ad237044e18bfb1e1a2ec49bc8e03235a297c70992990bda447c7e48bd7140e060488993472211481e7848e0d22aa4a642f690131b02004c74591d0a3bb417c74e8cf123ba481c8588ee31e1a417c74e89c317f634646918f1f216e466c8d38cf123ba0dfc8c8925d24ae3b6465f8cbd105e34ec88f92991d2e36043ef8f8d2529481e7848e0d240e3a5c6759114a40f4a6425f913d1c8a0f243098d311cde2c2c6f38c671a81404e7848e0d105e38f413b888f1f0a3dcc46591d126e21ffc618840d1e8244bc4a28ed31eca33547378edb028e4a946ed90130135455688a80f319d73a2c0098d809c27384441780f3120236040098d7d1e42) (ReplayFast.packedGroup 6 0x425c7c2537f972234147f390b51e9642c47718c9f193649449828d610eae11ec77c8d5f1e1a495c76c8d23197a3bfc33c90b31afe2d646cc8b8d17922bfc8d491031b1a4bbc94c937f1e1216546f48ff122aa34147f390b524a22e348d48bc917223d2c8588ee30eae11ec77c8eff0cf242cc6bf8b59220637a47f892571abe4dfc78492ef2532363464f8c9b260a358478690b71db2346465d8d23198232f45d88d9915fe38a48578e292522327c64d8d051fce42d492893051ac22e348d48bc917223d2c8588ee30eae11ec77c8eff0cf242cc6bf8b59220637a47f888cb24ae357c9bf8f090d564bbc94c85951a3232fc65d8d23198232f40eb90a11c0e1fa42068ec91d1643d48928ee11f1a44c40098b7523821a348e791fd25723bb46828fe7216a1d5c23d8ef917223bfc33c90b31afe2d6488192571db23d2c64f8c9b24a24c146b08d5f23522f24977929921624dfc7848595197a32fc8508ec91c0e10347c691311a461aac6608b8d1dc637a47f888cb1dc21a347458b75239e32ec68c91fd257246b46de801309da44bc74387e921e2075c7148d8d1e1a328c13c8ca521c217a49699037251a39148018f59028a23947698d31043a428a776d2931dda39bc8d9913320061a4c7cf50af9fae37346e18bfb1a564b9c9b08d47215e42249498e57027e398c8cd91ad1b5e438c72e8e0121322fdc618908723fa3b247338f72a2ab36847eb8dcd1b862fec69590af25262a7c6d792cf1a8e422475e91ad251a38048aa4c999a4603cc27e8c9923292e7e465882f1c061dd41e18c5b05923f1c5cf84fd1b01315e64f8c9b24a24c146b08b911e9642c492b8ed915fe315c96692811e11425e3558775265936965d88da49cef065c80c82b71e6546ce8798c8311ca32448d950bd847a3c0c82fcc3321c54dfe8d492ef253236345c88d051fce42d47a590b11dc6327c64d9251260a358492b8ed9197e330465e8ca3171a2bfc0c38bf91b8e3f249b591ad1c5602fc6f48ff10d06232c9bf8e2920be232c3418dff1cca00345ba8fc722da45dc7a48d810d1a317c27e848919f23b4a9bfcaff04f247549bf8dff1fad37a640a922f1bd14a466828d5f179232948d4929121793f1665d8cc11446067487c5291993e326c7f390b524a24c146b08b911e9642c478692571db232ec6918cc1197a2bfc948882f19163f1478692911916327c64d8fe7216a49449828d61105e389c5c88f4b2162495c76c8d23197a2bfc2bf93331fae39dc7f390b5172232f47869291193e326c92893051ac23d2c62b92571db2061c84b8e031f9246b284bcfe7216a2e4441793331fae37045fc857f212d39de5fd8f091c1a45ec4a282c91cee36e47cb904b1c5240047da8c8119093f167998e8f1e1237ac7069281259a3f14706882f1cca3f8c0068c7d183d3f167eb8bfb1b72113482591d71f8a348c1c28767232a4b4c64c4fc59f6a358c4a98fc516f932669228c9925194b3671482d91fae4b165fd8f96a503383471391ad1cee07041648c1f9e823f02747cc9f193649449828d61105e389c5c88f4b24ae3b645d8818717f22e4c62b8d971b4e3f248ec91ad1c56380c7aa8f8f252d39de8d681c1252d425e71381872472476c7378e4d1f31315e5c88f4b21623b8c6918bb11b322bfc71482d90d8e3f5c6e68ca91b824d049498d9121a24b3c85786cb1d7a4a32948cb911fce42d47a590b11dc649445d88b8d102a3fc45fe91691fce42d49288b8d1fe22e447a590b11dc6327c64d93051ac2495c76c8d23197a20549488e3717fa061c7e49239235a39bc6ab8e0318ad4a4678492911e9642c47718e2918aa36847eb51699e6617b494190c71b224a4a85ecd051fce42d45c8875708f63be46af8f0d1dfe19e48598d7f16b246a45e48ca522064bbc94c8b911fce42d47a590b11dc6327c64d9251260a358492b8ed9171a2bfc85e8ff119161a0c2bf91691fce42d49288b8d17223d2c8588ee3217a3fc42bf8c9f19364c146b086831b1a495c76c8d191976348c6608cbd1b322bfc71490971e1239dc714857f193e326c92893051ac21a0c6458f4b197e348c65e8aff04f234ac7eb81d71c0e45ec164800d06d2473c7478c7b18fa47245d08c1f235a39149404e8f9bd615fc6458d19197633046a48e8f16fa35e48104e77a526303496792f11dda39bc1858e771bd615fc3418c8b03ae381c962917b0fd2307c006836921f2193c96691ce9cef3f5c6e190af17f6348c7cb8d47235a3af470081c1210e4a342388f38a2d345a49288b8d17223d2c8588ee3217a3fc42bf8c9f19364c146b086831916495c76c8cbd15fe061c7e49097235a39dc82f51699e1245a46b18fd700262fec6958e8b2526426454f8f972359417e7eb8d2b25d72a7c9494e779bfe39dc6b152819b7a4a0284bd251171a2e447a590b11dc642f47f8857f193e326c9828d610d06363492b8ed9197e32f45d88aff030e09e45fc8dc71f924dac86391db212e40e48d68e2b1c6622bc7268e251c8a4bac829929309da34ac89c8fd71bfe2e8285ec815217a37a69ba9292a003322c98d8e792589345696e8dc523be351c68a4cf1968e295487e4ca997f237044e191d4a5232ff49648ca925213c7e7759062a51f2ff457f8187102a4a3c6e0907b0e56475297ccc3117fe4be26f0c4ed0d0613f430e90030316))) (q (q (ReplayFast.packedGroup 6 0x3a9c5ed8fdea4eb4bbc91091a51db2486c68f8ca51a3232ec65e8279196232ac93a922503ae3bec8ab8b75235a36f41fe90b91e6a44146cb84ad1cde37f470e92dc9b1f4bbc9108e07234a3b6468c8cbb197a32ac6568caf19b6363c9428e291cca455c00687d7235a3f1c7a0917907fa2d6c8e1908d0342424c71080b5201e28547c25285a5de488470391a51db2486c68f8ca51a3232ec65e8279195632b46578cdb24ea48940eb8efb22ae00343eb91ad1e8245e41fe91c3211a3cd411484ad25b9363e97792211c0e469476c921b1a3e329468c8cbb197a09e46588cab19c232b46578c6319b6363c714906d1cca489400683ff1ede0e147a0917522f247e42bc91c31a1a016c8d68fe11ff64a146de83fd20c234943fc8e6e9b1f4bbc91091a51db2486c68f8ca51a3232ec65e8279196232ac6568caf18c649d49128efb001a0ffc8bc91f900b646b494283fd1e6949d613c8aa724ea3f7c6c78ea6a2933e1405093250c564cdc75e500995ba0cdc80452f195fe370c5fd8d2b1fbe3a9c54f92f11a8e3af27e9c57f0ef6347c6528d19197632f46518d051c5a32c46558cad195e318c7038fd323c6075c8a487e9081a3b2474590f923f22b8c5ba8d0d235a473c5b990211a6226f43c48f38a68b38f413b888f1f0a4d1478e52738c3a34349398ebea6b7325c9ad500d8e3e42429add37f1dc623348d38f0d243646a46508c7525b232949ad51a5a43646947394ca1a6fe469c90d8d6f1e1248f4650900d1e954d6e0c38ce119b62fe493b9221176236349ad90c69a0736e468151a5a34a2ef46ac4f39a38e1fa465d8fc51e721dfc58990f897c7302c6f1901117c6406a83ecc3b20f931a664b937f1dc6233492752919abe325c9bf8ee3119a4a448d38c6918c6358490d8f791ade31b48d48c75249e20549558bad24423abc97a8f4b216a489c7f38d3b1e1a312491692d5199a2eb46538faea44f3eb460392270c7a41ea97aceaf234e4a449bf8ee3119a48846348c631ac231b492792ab234e34147f390b523522eb463a881526fe3b8c466921b1ade2ff431e92f51f5e41ec71e8a41056e06f471492991b06382463a8187234e3c34911921b195a328c69d8f85197a3294916922525da399478e800d0db22c7c7a08ec3214e4c8c72692c72479360e9338fd6994f382478692231c7a290415b81bd244a4a646538f1c9d5f469c948937f1dc623346348c631ac231b492792ab24364b6463a881523522eb48d38d6f1d5e3d2c85a8d051fcd3abe5fe8eaf1b062efc93f5221a43648847ef8ea7177e2f044035221978a2f1c403537fa34e35bc8588f4b216a34147f3527f8e0649fc4034d83a1623b8c4668eaf24363a9c9308fdf1b06201a63ad1a71e1a488c72f922d24ba35a26c1c60b049241ea921ce1d21814a4694890b51a0a3f9a948cc97234e35bc7a5929118c6490c8d38d6f1e9642c477188cd16b2440c8d48bb124362ff46c18fdd24ba205463a8ca31a7646a48d38d6f1e96360c7ee925d247239bc40a937f17fa42c477188cd1762486c65692212352469c6b78f4b1b063f7492e9239030e205468f8ca5197632f45d8921b196232ac6708cad1f924b246c890c7172646647f752c99c1239bc6f38bfd21623b8c4668d591d4e3b647ef91ad25064b246ab8e291cca1f5c5ba90fb1afa3d248af8e1d20ca317c02891f2a44348f49108bfd25063a6496452219fbe3a9c6c890c717263a649104c759fae499c63a90db1fbe369c7539221218d3a6694c8e291c124c8c5878f41128a3e2a9bfd1a71ade3d2c8588ee3119a328c69d91a917623c3490d8ce119b6360c6528fdd245a4974976881524724dfc7378bfd23522ec48d392231ade31d49418eb11f963f5c6ab8e3d037a48947048e98a6ff3f7c7538d91218e10748cc8eda9d333c743038e98a5234a4485a8d051fcd4a4664b91a71ade3d2c6319243234e35bc7a590b11dc6233490d91a91b063f7492e8815245e4dd492f51a79a3e469a825cdb92095495e0799090a34f325c8d34b91834e3c72781c599203139a648d8e689ae738f427e8f1d186235cc7814bc99b1a431a996c6ab2659469e8d38bc915fe32948d48b91197a327c64d8d0524ae357c7f38ed91e1a42d49288f4b260a42c46b08ee325224dfc8b4882f18ae3a3c7f390b518ae327c64d9251260a35844178b911e9642c477192571db232fc6918cc1197a2bfc5cf91ad1f2e495c76c8b911fce42d47a58cbd198232fc64f8c9b24a24c146b08c57173e46b40c38fc89f2f3c248e88da11d163f5c0098bfb089a3e5c6dc8d8123ae3a7407992d319313a3e7998e8f1e12474494092131e823f5c4a28dcd17f611347cb8db91d3a38345d88d990ed248e45c98f611cde367c7a18f651c4a42f48235169972234147f390b51e9642c47718c9f193649449828d611abe495c65f8cbb1a46330465e91a917622e3440a8ff117fa45a45fe8b911fce42d47a590b11db246a45d88aff030e20547148bc31f0a39dc6d29299251e38241598b911e9642c476c8145270246b47e48f0926e247446f586ab265a17943f485d121fa46f487d8ced21f14a3e7eb928f1f2e3c2484b91aca2d345a45fe8b911fce42d47a590b11dc63b645d88aff030e20546f490b11db238246d08e651e122dd47e48f4926e537a67eb8c55251e3e5c5e18f09235a) (ReplayFast.packedGroup 6 0x2fcc863529183ce4b9272cca4d1cb131a62e78e112085488e14786ab1d7d339641786c71b013d1e67c868ca48330b46e99240a5f3271c97c4c7197f20d3c88351bf9c161e146b24ff19cda3fc271acea51e1e1a2a76dcf0d1f02469c66c8eda9e2311b47888cdd1e1a38d48d391991f013c467868e35234e3c447c05261972a35fc9304ead96b235fe79590b31afd3c3678692afa55e3ab40f8822513253ab675680fb0b5a264a756c5f70ea207c2957d2af1d5a17dc1ba81f09d5b03ec4a08992a55f07c430d8992a5af4b5c8d350b3973211ec77c90b3255e32947b652af9abe4aba859cc1d1d5a42ca5cccca50d16357c6518ea4972b2e545c78b31173246fa60ecc1b1746469c7c08c1d18e23d7c66a868b1dad31c660e8f5f23313cae7958f4718e13cae6388ce51e553d5e6388ce51e1d31c66388f57234d3e4e6358d4f1f25343e6f68d0f22f14d6e82a8a13209d35be66a8f4ea34f357c64b91a69727379c87d4bb3976636445c951a7a34e35bc9ad8f4b216a34147f3537fa1523f9472b80bf23ad4d6e9ad937f1dc623348d38f0d244631a49488cad2352341463a8aff0a0a264468c8d1f1fba329491692ed18ee33a463b91a71e1a347c652922d25da31a47ee8d19197631d40c3935b24464a446b78cab19c232b46578cdb19164a649488c8b18ee469c7868d1f194a48b49768c691fba346465d8c7515fe4d6c9118cab195a32bc8d4839b0afe32841cd8aff1f8a30046e08c8b194a48b49768cbb030e488c6558ce1195e336c98d8b7d21f2343478e936323d932866508e0d1f8249cc7da87e91e3a38a487c8c091a2a1dfc9595299a5324b6c6508fc1125e1fa474590f9002634348db8f1d244a35ec7b84ce999d22fec6e68f0d1a3e329491692ed1fba34648d28ed915fe061c682922319c2336c6e08fc525b64a647378dc11c5a32944c88e3d01e6122427e8d731f0a3c747bf92f89cdf39bc7088e0322924b72737c39b1a3e329491692ed1a3232f48d28ed9081e061c9118ce119b639bc5f38d1f194a48b49768d19030e488c6708cdb21de3d3465b8bb522de3c747b3839b19b639346aa8d7d1e423e2c70a8fd29ecf3f9411e91991ece438a7a6c39b1a3e329468c8cbb030e32ac6578cdb21de43e47a6908d128a13f47c58d631c2a004c7908fd323d939be5be81b109a619246b190911f1632dc5da83231cde45bc78e8d672152111472b92dd17f232c46708cad19b648a46ea9049220e394c62f91ac99d332847068fc1125e1fa42068ec91d163d0487a912d0af20d8c009894519d22fec6528aff243638a436392251efe477c5f78da71fbe4b3c7534ce999d232b47e08f41128a3a2c0098ec90af21034897912d1dc21fa487a90ef125e383468f8d1919762bfc6558ce1195e336c7c58e6f1c2a334c99c8ef5212202d48148dd91d7a3aac6e292b325b94ce66b1933921f133a694c8ce917f6347c652922d25da34644c88aff2446486c6708cdb1c7a4d149128f7f24be2fbc6c78be499d33ed46749091176a0c8c05a8f85246a3cf46528d191efe40a49128f6519a53cf697c8f3d1e3a37146b3822925b93cf65fd8ca52436477c755925f1d7a489479e8f651cdd497e18d829324bd376661a8dd8a053347c6528e571efe4d64912516f97ce061c618936322e3438c11e8fe49fa7338466d8e4d2452414c3a492dca5b7338466d8dc118024b6c8ed52b38e924aca7e2cc011b82329471486c723be3dfc9124c77a34e34147f390b5194a31a47ee937f1dc6233465e91a51db231d44c8818726b63c349488d6f19c232b466d91a91fae0b647048e65001a1f5c5ba8f6f1e8215e47e08ca118ee3f1c7868d1f194a48b49768d191976488c6558caf19163f148bc8d631a1a016c1cd8f1d2532301481e93211cae378c96e8fd3244931de5fc8c7717f23d246be91771e2a45c48b7916d1f8e347c6528d19197a32c46558ce1195a32bc66d839b1f1638547a690291dea424405a90510e920f5496e8ba1229141465fc8ce118c6350482990511c9a47c48838051235940a66be8f8b1a3232ec6588cab19b643ec8268749205131de94c8c77244246647ea8edaa29348a488391ac9deb347c65e857b091213f477a4f4d9f8e346465d91791ac64ce627e908c9fa70db48304d8f9fbe2b84753535b992e4d6a816c237142a40b29add37f1dc623348d3921b25b2469c6b7935b1e9642d46828fe6a62730246a3931323bd303e4d58c0ea6cb30246a3936523bd49ce6558cad195e49ca9add1a7234a3b6490d937f1dc6233468f8ca51a0a3f9c85a8c691fba346465e8ca318ea1da413c929126b63c346b78ce1195a32bc66d91a925e23f5c7038d8f1c0e3c34652922d25da32f46828991244632b4657877b23c610347458ee116ea39948e78efb1c52395c9128fd3196e05f43468e4f2672395c7038a891e9a452485153399e3a30c45ff93389fa73c346528cbd1c0e32b48f18e8b16ea3bec91291cf1cae32c4631840d23f246b40098ec906c61fa43bd8d191976341413c8cab195e336c7e990f9211a18748518ec1264a3e1475e8171114a40226c7d29925de48846c792751c5241b47329157244a00347b791ad1e8245b48ba91770af236f41fe9219238603bc5028fe10d1a2f446708e45086a12b48338d3125ba117c7fe8ed297a341d46cf8bd123f6)) (q (ReplayFast.packedGroup 6 0x4daa9b1cc9720d934ee9708293033622ec8d5902325f238344978e4d1a2648fc9a1848925694dae81192fd1f4e4daa7d2ce5f1c0e32947b68e511f7238a47268d1319c24d0c7a092fb001a0da43a48fa51ad634648104f6797aa49746e28dd50246103c839506d9f72356c83692d8a1db37148eb50dd961e338282fcd9b20bd2f1e5e38d5a9f67397c7dc8e291f65347672f8e0d09fa34725e3cbc71782325c842536ba54646649798eda9cbf397c64b90ac9cbf397c6528f6c9cbf397c9b58ca5245643748768f671c7a34ea7b3d22b24ba35a2876d2ed1e2143763b384fd257e4d0c5fc90dd19be36a47a28f5f1ad243b492e92911ecd397e72f936325524dac8808c971fba4d8c954936b1802370472f8fb91c52356c66f91ed196e497c7a28f5f21ba35a4779925d2692061c57f84ed01c23c847408eef1aaa39346a8937ea3db4d8c954936b1802370472f90dd1f7238a46b180131e42331c6628d531c9a30046e08f451ad249740c391eca20344046b38f451ad249740c38dc1180243747dc8e29198e33144d58fdf1f9a39346a984ed1d0240326b3cc971a6944067dc8d5b22022a7c75350dda6863d147af8d6921da437492e4fdd99c63f747888d2f24564bb28bacc9725c53f769b192a926d638c47ee50859fbe3a9a954d2a91ebe3db29b1d36b26c6421472f8fb91c5232f464b8ca51f6200347e38b9b17f23db495f8d63196e42448ba8bcb1e2a3b0c1ff8d051fce42d4123867925c63b8c9158d6924ba2a240c38cbf1ca2337c6328cd925fe48fc19186111ace42a47268e5707562c7c69691071da23bcc9928c931f4618ac75e8dff23f227cc6a55085a5c232947b64d7b986635ea7d8cfb91c52356c66f8e65239a382458f92d920da3bca9b1cce326c63ec49b553639e2234bc91592ec9f6332949158d6924ba336466f8fb1180a336466f9363030e47bc4c88f6d1f7238a484286a70e460f6c95f923f057a02d47419014a10b301466c8cdf26c6061c8ed8dc71c463ee4842864502b6156c12a8c0519b2337c9b1818723b6368c6d491ef24562f9c7dc8ba3047a448c616920f1fda4b6c3e98ba69d072fdc7414d3b99be33647d84ba797a62e9a72fd36b1cbe32947b64e5f9cbe34ec1cd8fb91c524d0c652922b21da35a4976925d030e3f449708e71001a3f1c93550839c8a40b2935cbf924d542168428bbd2105328e6518c191d4a3d3c66e92d11c693c366518e34a4bf35fc92f506d9afe41b27d8cfb11e19493e6bf924ea6c74d8c7864ef39de63c32881cead22054b2e85992caa547328c95152d99afe4b626b8cca31ae13c4678e8f109fbf35fc7ef4ee7a1663b9a849cca31d4946ae75691aaa4cf35fc9334d699ad23c42935cf111e1a328c6718f0f21da061c8ed8da91f7238a466f8cd923323b6c94892bf191649ac8498f1d016a3ec446892a09fa3370460091da9cbf32947888e5f1a760e6c9158f6d1ad24dac97093431b82300487691db030e497272fcf111a760e6c72f8fd1194a48ac7b68d6926d64d0c9b48d2d1ea6313c7c4818724d93d4e788922b1fa24da46968d691ea6061c9364f539ea23d4c0518f1c9f133c447a88b911f1134b67888d6921463c7499e8d2ca6d343b472b8c0526d230fc6178fab030e26448f782bd20293eae7888f0d180a43b49158d691cae337c2e18f53095e1c2c7798fab0b7e4c847f59022a6d33c447868c0521da48ac6b48e5719be4da46278f631e223c34876922b1ad22e8c66f87850d1e3dc47794f639ec6169c77985bf1dbe264404d85c31fd24c847d54edf88ee3ada9b4cf111d7a35a27b1cf891ec6061c6e493689cbf42cc6718ee71e8a397c7878edf267a31846974e5fa1663c447a28d6924ba061c7738f6d26864bb472f90b31e223c347a28d6924ba061c7738cdf19b231343c28ef30b7e3ec272fcf1d24da428a69dcd3b1cbe3d140c3936b263e371c64b8d34a63f3d7c98f4e5f9e22397c915925d1ad13f767888f451ad249740c392e11ebe370498f4d359afe4b646ad4c619a6a3182626d31f1b922f565ea8c4d1a3e4b725eacd191ec531863e58f51030e4da46968c41188a3182875d0eb17aa3a9a98fd36b263e3f7269dcd3b194a3db269dd36b194a34ea9b5d0b31dce325c9714d3b992e4b8c7888d7f2456356c9768f1d192e4b647e98f11194635fc859922b1ad23b8c92e81871f922fe47dc8e291ab631946af92d91a7641b49b58fe720b238ac85a8b1f048e4d4433c83ff192632f471d8cbf23f13f4e9708c0f9afe3ee46078d5aa5e72de49794f67a3323b6a8b7cba91b8645427a6d055142638528a4cf41238d3e166e988e720e535ce5d483bf203139a66868e689cdf0aac8e74d7b9ba60d3c20e92049e3f3c7c27652db984e30ac96d522597f2441a684ce1b1a123b1298bc833262d4b6e5fc8fc49727387c5c952b3a26a095a939cd8d218d362e6a48cb71b153f166cc818723b647bc6d48da3047a48145d290e29943075c6b252999bb630b44c28cdb828e4812657c7db248139ee34188cb209e39ec6a44ce19c1a4712655ce0f1f5133a61a6904e98ef30b45ff8991030e153480a82bd23dd33d68498c731ac5327664e8cf5208548b6602854d23b53f7660291daa0eb491c5b9843520e931d616c8de7235320bc8264cad8fb6061c5fc873323b636a46d38bf3a40a) (q (ReplayFast.packedGroup 6 0x310e6218c472585459e2778b3d22cd443e341910e9b2721e46c98f769be73efc821853d1be64ba298bcb3d069a45f279ccdeb19823ce28f3ca1f172a479a8c3c95112f6461a7e1c28f1f853fe67118e511ff14d565d493549973374c0f38cb897572eac98b504b97f6412a79fce0d1e7d3dd67ba8f7c97732ee46ce4c3d987a48328cccf811e1e4662780cf0f0d1530766718c1d17323c025d0ccbf197a2e846494c67972a319a7b5c1971ed53c4e5ca8f12a63b2ff498e529798c64a5a7ccce271f3134262e78d08a503318c9404c5d980e317277bc0771ded2e4e6f68b9298d3386c6344c5b9c06316a98dcc8b26354cc65ff93309f972ff47e553179b264c5a6b9cc0b1ae545be343916ea6670e6c9994bc3975a2f0a617cc2f2461340e5fd8d0297932ea45e45279980249e28d2d1a524a94a4639992909ce7393481852dfa5be39ca6b8d0931ade35c266bd1a719ae3374953523da16248f4784921b24a932266448d41191e31ec6718f2b21ed3e067c091a7a34e338e6718e911cbe34bc788922b25d9397e72f8c972159347630e90dc9ad737140e38eaa994b46f487c4e5f9cbe32949154e5f9cbe35ac4978d1d257e330c7dc8e291ab6337c6b48cbd192e3294682925d25c63db47f3840f1dc64d0c85a82470cf23bcc64b8d6924ba2bfc6528f6d1cbe35ac70692bf19863ee47148d5b111e4d3c72b8b1f127e4b845ea8bfb1b8a3aac8eb8ebd17b630d46e88fdf21d53bce779925f25c248547d88c93001a1f5c7a0908b19c239341148bd5264a3af456e8e589ad735ac7a28c9720d935ae6b58d5b192e329496c8c0f1eda4b82893ce01224d34166528f6d1a0935ae661888f1cbe3ee47148b1f1ad600345e592ff1d0a280c1ff912d0fae43d47618bed257e2f1c7af923f268608dc64b8d351f6a35a468c8bc51a3e49749ac80f9112a4bbc6698271008e2b4450a90671c92409c6ef8e4f124e429c726902c9ebf32947b652bf99864afc6528f6c9987330c7af8d0d20b24b5c6458e5f1bd63ee47148d5b198232ec64b8ca521f23db45be92e11ac6303c49792d899873d7c68692d71916397c6f58fb91c52330c97d892f192e41b47a28b1f1ad600346609178a5f7330c7af8d0d25ae322c72f8deb1f7238a45cd8b7d198243e27afce9119c634bc788922b25d9416696b876720b13d167a28cdf1ebd4b5e64b90ac9ebf3d7c77950599e8a3a449768f109d233a44652922a9f6b32949154e91994a3db47488fb520b24b5c72f92fb125e46dc1038e851f7238a47288cc90026457466c8cdf1d1633847fd91bf25c230249a18d131d0e30c46638d6926be49744c89022a5af32947b68cc92686344c7da905925f63a441c28c8b1d0e331c72f8bc525ae35a45e38fb91c52356c6378ccb198a319464b92d9181e497497080f925de381c9808f5b2546181c65e8e65001a1f5c7e38e7d24663ba4841923e999332947da905925f63a441c28c8b1cbe3db47dc8e291992331466c877b23a63ecc98d84710ace2df400982071f8e32347448e8d23fe325c72f8deb1ab64b6465d8cbf181e3d7470392e09d23325c8564e87a5f632947b68fb520b23a1c3ff93111d213a1e91f894d1d0e3a4664b90aca6232ffc66392fb194a3ed482c838526222fdc6528fb520b24bec1c28c8b1eda35a492e89911d9e409468983cf26862f542b38fb2a623322c72f8deb2621331e72f92fb194a3ed482c8f6d25ae35a47dc8e29198e31bc6648cc51d22319471e92bd1a864af471e92fb194a3ed482c8f6d1d0e325c8564d43a47e02e446892ab2686322c3bd8fb31ac63914238856716fa004c10392a31d123c847428d431aa62aec7268d6b1ece4b82743ce5f1f7238a46ad8cc71992331405a8c8b24661f7c5be8013040e3a1c7448e8b1d0a427484d8d43136605541198fc11fa54af671e8e5f25f632947da90591eda4b5c7dc8e291ab6331c6378cc91d2231940de884d138e4aac9a1923f016a322c95e877b24223ecc3ef82071d0e3a1484d8155025e3f4e96c8d6b1fa54bee6528fb520b23db496b8d691cbe3ee47148d5b198e31bc6648e9118ca4afc97d8e3d037a21344e392ab268648fc05a92bd0ef642443ef80131d0e3a2c84e909b136605548f192d925e24b8297dcca51eda4afc5ff8fb520b24b5c6b48fb91c5231bc66f8e9118ca4bec1a487ff08ee48fc8cc8edb24ba417c5da8bad255609dc84f8eb8a0bf417c6e78ebca5e349746bf92f0a5f732947b692bf18622ffc72f8fb520b235a492e89911d9e40947268d13079e4d0c5ea8e0f0ace4bec3bd8c9721592f166ad8bbf178a3a9c64b8fde9f6b3ed464b90ac9f6b3ed469d8d6924ba397c6528f6d1f7238a449792b525fa32947b692b5268616fc69d934d1ad249744c88bff0ffe34dc75b85cb1d794bf691f87a324224bf47b693431cbe24bc6458e511f7238a466f8cd91ac62df40098e7d22ba3fec7d392a32532466476d52fd80263a2c6704fb5992e41b295acca51a764d3472f892f1c1a322c6b4925d081e3db47dc8e290afe4ad47d98fb5137a39144f992fd17aa4a8c6ea90731b8a4b842199332a69b397c4978e0d1eda3934689934d268534ee6b4925d13222ffc72f8ca51eda3ee46ad92bf18621a9c69d8ca51eda4afc3538c311ad249744c8917517fe397c7258cdf26c624bc9658e7d1f4a) (ReplayFast.packedGroup 6 0x3b8c9128c92a14f480c7ab8c97234a3b6465f8c9b193e32f47078c1b1e9649447eb93051ac2254c6dc8d03235936e64698c5e99ff1f9c9538e0f1c32325c8d28ed91ae211ec77c91a9183600347df8c9d0a7a234c67c8cff1b6e37ec70e8db9192e330465e866307be1de40068137128a3bec8e187e9081a3b248228ee106c6429c734888f1022334c8f5868d20d231cc63d906320f136e67888cdb1de23d2c8d692031eae327c64d9251260a358460d8f4b21623b8c64b8cc1197a456c77d840d1fae3b846dc93650d1a31544658ff099b7300461687db19b5386670c829d208546a659890450fd2465a6f9cf57193e326c5cc8efd08f64c1477c8ef124a13bfe7738fd99eae327c64b8c9b1dfa4b7c98252719eae30043f38c1b128a49c485a8fd91dce48f45cc847b1df23bfc77887db1be6384464f8c9719364b7c9828d61202a32746fd8e1d1e6e4c3c7f89255235137ce60092031eae49c47ec8b9908f63be477887db18363bfc91e8ee71be6395c49f87851e223eb461681471812325c90292471b522f6c97591de9be73d5c60092710fce3f645cc847b1df23bc477390b513aa0c1c7df853d1e76325c92392ef086a46749438e1d1be540566008e5f2406395c49f87851e223eb461681471812481480a8da9038a475a6f9c6071be53f666008cad1de23be45cc847aa4e3405c60d87e71e9648f464b91a51db249c46008c1b127e1e147888fd71b823f62938cfbf11a63f248d6528799ba335485a928724e230047958f57216a10746888f171de232b477391b11abe3c3423d8f371bb6364c6ae5271a4e22e6423d527198023cac7ab90b51df23cdc77892f316f2376c6c987331dce327c64d8efd24e24c12943d2871e0a3c5c8ce8ef1182a3cac6008d951bb64a647bb8f111c8e39a448d8d0d0c9243bc7448e170fde2ed48634c159e6e2e6423d5287980242d45988d5f1e1a11ec77c8f37233a3bc494c8f111cd241143244d11980210749778f171de148f664b923c9943383c8ad87e9208a383c8ad8ec906c6311c66e8f01001a2cc46508d110fb6080c94392af182934466008b311c1e456c74580131d920d8c1b687f91c8a306c66e8f171a224abc7a58f0d215a11ec14788cb24562e5c8cf8f3725323c444478d8aa08b3d5c64f8c9b21ed344660087f914de1f9c85a8ef1233a34447348f11185a051c94c92051e6e36dc23d90450c5a328a650cc0118820db43fc8a6f1c8a311c66e8f011e4630cc20e8f17194242d47f98ef11e224bbc27790a71c7a223c9578f0d08f63cdc987923723563fc2650cf2b18023d5c20e836d14de391460d92af1e963c348589253215a11ec77192ef19424a1c7eb8ddb1ea2364c9494f179e2e365484950ad9eae3004924925317923fc27f9cc01188242d477892991fe63cdc60acf0d08f5424e7958ef91e2e11ec6ed9093182a3dda915cc8b11960e146a44d2f881e300272fc99118013a465448c009e570bfc6004c418a0a3002901caff180141fe3b48c00a02f061c600502b84f230028c6c8151801462e2bf910ea31346248c5918d2056405c6ca8d8d11d641fa887cc8b221d4836355920c9ae3328c6b84fb7980e3eda987cd9517524c3a6b2ce091ac934b671e929f227549564f79254a1ab438c46e907a9b0343546c04c43894e195c41b4f57a5da3d5a6b4cc431ad1328e6518d68a5e335a464b92f0a6cb4d946b4516ba2d635a25f1cd6911561e9c5f14c6d98da34b2989d3131ad1345668a8d689ee335a46368f70a22f35a46369116a5bb4b746b44ebd9d7a35a27bfcf7f1ad1378e6f18d68a147428c6b452ed98da4bb25dccc6d1771344670c8d110a32480a842cc972109312e6368025038e312a6b4cc6d1ad13d560cb8f54988b232c8474c6d98da31146208ebca38f254c8e34bdb97b6477a647ce1102d6410a5edcbdb23ad486e73e90f325d232442c3906e9acb0b646b252a78c5a0c947df4def8eea0aac6f7933e9ea33d4457f8d2aa3b33d440c38bf923b139ae8d68c971cd52f766568c469f033d4457f8bfb1b862a7c8688c1998a6477a7facf51030e48f491291ac9d57340c7558c931fe94b167a88aff25893ede6dc82311f6d3d467a88c191f0140ce1a68e7aa50f159c3fc9286a03b40745ee90329adf159c8d352558d8e318a8cbce0f22b54ba68798e7d25d1304e7038fac99c71fa479f4c59a0e6316481850c599c64312678cce319e137866718de09b43338c6d0517b99c645ea928cce324a1400e6719002a207338c8814f8198263e0289fcce3227d458667191609d9b338c76651a7a32e469a77fcce31dfd3e866718fa0a1fb338c87e4ce799c6339a85dcce321753b5e76b91a69bbb338c6ee50f799c643da922d2451f013d2e6718f4a9faf338c7eb4c019f023d4460c8c12a463232c8ce8ef10d063fe2787c6b523313cb67968ebe9e0725447814e79851e0b0c7498e79244548362ca8ebe9b3b29548cc4f7d83063c9a7a3cb751e9200348b682ab0f563d1c62f4e6b9db24692699c1cb2331342e161919899af4aac6b04bef86362fba8c3c8dd230e438a6b8ccd71ae1311e62391a699af469c66b8d331a1533d60068fc719e931b63e58c191ad1318e7f892df249e318c63692ab1cd54b0e7c081871ea230646094c6986da31a260cd1a71832311e66b8d0b9e02342c8cc4ca39946))))) (q (q (q (ReplayFast.packedGroup 6 0x306c94192929eab32fc65e8c5b1f1e3d525eecc0125da2f7295dd18d1eae30048588ee31fb22ea49768e2925763d5c7eb918d216a38a48588ee31fb22ea464f8c9b24924c146b08e23173211ec77c92ed192e348c94f918d216a3f5c7ab8c9f193649249828d61143e38345fe8e2921623b8c7ec8e23173211ec77c8c971a462f0c6d28f691de205147dd932d22f63b24016813720062ce481f529fa33a3eec3f48f411d9204dc2768363207e1a646c08ef11ae64cd498e92451ed23434685929ea57748f495d92931b22431c96d8c469b03282478950b5a16a3f5a917d22f26ea4a4a5cdcf571cae20bc1c28d1f1a32348c75e8e63044645ac922836d1a1a2e6c6c08d090fbe13347d04d47a4063d5c6008dc117f2351c8ef8ca91d7a4a4c62992f69d3b3d5c9018c971efe3a748ef4c0998023734604926e9853300480b8c29184a45c2802d20320093f5e7ab92031fae440c6a78c6b192e494492793051f262e746b08f4b21623b8c868929320563dfc5f7502b9eae480c8588ee32056494c9768d231e02347c65f8cc1197a388c8d3925522ee39ac6818ce5187e3af2868cf5724062ebc6c8902b24a64bb46918f011a3e32fc6608cbd21a238a414991a722ee39ac6818ce5187e3af2868cc0124062fec64b91a51db243449629281247a4d046e08c191d79339646592ed1a46330465e8959248a223c67291990fbe2cf4277936c987f480c7ab8e6b1a06395c9768d231e02469c81592531a3e346461f8e63044645ac9228e1106da223c6848ce51dae46645be80131f8e42446788cff1e423d62848d0171f9248f28bbc82f11960f0c62d90e505923f1c8b6917721221a344478cfaa0573d5c90190b11dc636346e192eb20564a4c5d78e6ea057480c6954e6f97f63e067c08d471d794bae7ab89ab25d53f5e7ab91031a9e31ac64b9251249e4c147c98b9d1ac23d2c7eb8e6f20563d5c8588ee3192e4bb46918f01197a3d2471481d705b2469c9238d8d239a37fc8e790a31b96028481c4e6fa48a232c64b91a51db22e6423d92ed1a3e346465f8cbb1a46330465e8dff1cde3d5c72f8bff21623b8c4658f011bd6484c74a86ab051e075c16c840d1e823a2c8d392471dc200341b480131bc6363434691cf1c9e408488e91ad172e322c85f8d4917ee38f48124b979df22e5c8cf902b1eae3a543f48cf111961aac2068ee10d1a44bc7c68e8b1d9238a41478e9b1c4a320c81b8f5709da0a3c6f58e45023e400c82a8f3709f22a4484690bea06f40dc6de8e6b18be36e45058ed30912400a737cc01247a4664623854d18ee3fd472b8f471cdd46b67b88c469d3744bc8d78e9b1da537fe64b91a51db2347c68c8dfea39b325c8d28ed925da347c68c8cbf1a4633046ff9017001a3d044658e95247a3f248cc8f471cd537fe7058e071bfe4b7491e92871fe93d264658c97234a3b649768cbf1a46330465e92131e923d5c65e9213247a39444658d2319824a1c63691cd001a1f5c8b691ad184243f459e84ef0d193d267fa8dff267e3d1c8cc5287a5da0d3c6234cfb99f6298476951039eae405c8818d4f18d632f464b8cbf24a2469492793051fe22e746b08f4b21623b8c9438e2918aa3f5c7048e65001a2dd47a08f4923a2316c7e48e6aa50f4bb46238f57231a494464b924f173a3d2c8588ee31f263fc45d4928725764a4a943d18d18022ff45d48d99181a3644863907b185623748715103a31a30047ab8c9724a2440c9278f931fe22f245ce8d9917523d2c8588ee3250e30ac9ba8bfd21a94a1e9768c46a1ab4a4c606870321a9470e9018c070d0e34528d6d2ed188d461e8c68c011b222ebc8638d99181a20cc8688bfd2032461c83d4c1b976630027ffce1b0f6a3ffa66ecc4719ba3c049538c1b234d490e6008e0f1bd64c0c91c8d9724863cda60dcf5724062e6423d8ef9183646b47a58ef1183a19e468f8d19197e325c6608cbd1c1e395400682c922b629143f4840d1b72411477091c325be3b8c6498f71250d470e522913aa50f412c9438faca2772cc477c8ef11ee23c44277868d1c42232c1598ff117fa44ea7b8cd691836051c7b851ad9eae480c64b91a51db22e6423d8cbf1936327c6608cbd1c1e395460d800d059242c49248ee3260a3f646b089531b7246b48e18f57193e326c92493051ac242c47718fd9173211ec77c8d1f1a3232f4707800d059230b46f18f331a32347c6b48c1b028e3dc2799cf331de2429c95b8e65081a38a47708e5f1a32347c6f18c9f19364c146b08953173211ec6608cbd19423fc44658bff0d1a393c2f290250e463da28e1cf112386103477084ef0d1a412c71088cb05663fc45fe913b1fae4a1e63691cea27746345d4913b201532868c68e5f1a32347c6f18c0b17521e9c80885c920494a9e6008f572056311c66e8f010fce0b24953902b1eae30046238c1b19ba3c047228a6f0ff20db465092871e9642c492492531dc63e4c6c6923d25b6371c9398fbd20722f4c94952a7a54e49c46f58e0f1c3235c465d8c97197e30748d4847b234a3be476c8cff1cae24fc3c28f11214e42d477887db19b64a6480a8da91b6236dc79b90b120e24304771853d11a6379c79d9075235949c69388cd3127e1e147888c1d1fb237cc7718ee721623eb496184c91fa1334e9388c1d0cf237cc80b87e71f7e234c77f87331fb2) (ReplayFast.packedGroup 6 0x2e6423d8ef917663bc491c8f371a66490c0cb89f31762348c9768f01183a347c68c8c972256466476b834d172a10747f88c63218e49247738da71b223eb48ed8d7b245a421472692dd248a2f6c72b8f7f191e469c3f38af91c7144ae0cb89f31bce32fc65d8ded15222e4c8618f5d036244ac0a090631e4a41ba5cacfd7216a300480b8b9908f648e479b8ef917663bc4699924313e6379c5d88d2325da3c0468f8d1919aa3b5c20e90c71b62369c6c892e51c9a400c922922d13b22e5496e5003869a065c27e904f09da03847758e811dde418c63d8d8aa4873d5c80b89f3192e493c9768c1d1a3e346464d8d23193e41146b083730be64c1495592df24920e6c7738fad1b82476c8cc8c471c9a4a1c2a692dd248a384470e84fd20e233f48274d33992e493c9768c9b1a46327c6998c011eae346468f92431eae38346f58de7197e326c65d8c9f1c3a430c8608ecd1e823eea921d2dd161e38344f98d2325da3c0464b92431c3e466476b834d1f5210747a08ec92482251409b9003248a3e2c6f08af9207d490e7068deb1bce32fc65d90c11e823eea699d0451ac21fa49558d331e7d2ece60090b51eae2e6423d92391e6e347c68c8cbf193632ec64f8bb32606369c9218c0125da32e46235243a5ba490c60092ed195a311a921cb9524863d047dd8ddc972b3d5c9018e1d02d6384464b8d2325da3c0460e8c9b193e48f47738fad25be4a4c74e930517b6469c6b08e5724aa49947b283b5230232748cc5265992e20bc50f8c079dce318a95dcfd718022e6423d8ef91a32347c6b492ed183a326c64f92bb1f5a301c78992651de2475493384a30b32147c5ca8e6d260a433c6b08efd19c22eb415b85ed183639548c48e4d216a38445cc847b25da32fc65d8d2317ba3b9c8cc8a1f2486254c8a44ce1a5ba32e462351d5a31a0adc5d69018a4cb4994901918d216a3d5c62a8ee3175a301c60e8679173211ec68f8d191936327c68a8bc3258a3da464991d51dce2c3c4de82b919c21fa42068e7521ed499680b8c9f1936499c9828d61032e348c9768f010b32469c4808e2918aa3b8c60e86791e463e3c6498fc91dce38347ab8c011fae327c64d9267260a35840cb8d231dfa38a45cc847b22f625147c592649f1f32fc65e877518b63e3c6a051d5a40630045f38dc126824754690cebd027e3482673cf570d6a1ed46734c55a406463485a8f571802327c64d8c9725be4c146b08b9908f631545e18f69028a065c6038d191a3e34543a492c51fb22eb46a38e23183a19e48d28cbf1976348c6608cbd1e460acc8728c931e1237ac7dd87e91d9246f480190f91c7a2fdc62e4f139fae3d5c9018c1d25763eb46038b9908f63be464b8679234a4bb468f8d191936348c64f919d20f63bc47898fd7240630045cc847b1df241ec778919d1a464bb47808c1d0cf2346468f8d691936327c7718f03171a2e3c6cc8ba926aa38a493384a30b32147c98291a7219e43346b0890114123e6496e8dc51ad6312c75e8d031ba2324c5dc8f551b2e439a9aad2031eae3b8c7818c07183a19e468f8d19197e326c64f8cbd26aa34549628ee7192626f465491269e273f6496f8c5517524c149aa8d15258a35843a481971e2642d48c681970e92388c5cc847b25da32fc64b8d23197a0f0c3ba8c5b05923e347618c79147208ec7b48d4111e240fc8088a09017249148cc84451e4d3c4e6498f09137a3eec3f48ec909da4664789834d142641527ccd0b51802327c64d93051ac2065c69192ed1e022e6423d8e111d8e466476b86b51f323cdc6ca8203218d32a63f4840d21ee3e3462d4f03a406301c60e867925da347c68c8cbf1936348c64f8cbd16623bf4822930509a6499c68a92c51c22324c8cc91bb8f5636e283dcc0124063d5c6038c1d0cf2325c9278d1f1a3232fc64d8d23193e32f483d8ee3237646346038d2325da3c045d48bdd1dce4c7478191a6a3772cc477e9045217646ec98287e909a642149338ca91f6e4d5c68a8ee7192636d415c8db9224e2d1c673507b9eae480c8c690b51802301c64b8d2325da3c045cc847b1a3e34647ec8c551b322ea4987901920f634546b991511e6e38f44a888dd1c2205ac9228da7234e438c49f90c71856342476b531d9fae30048c690b51c1a37ac5cc847b261e3cdc6f38ba91df2467465f8cbb04be4c74735921d1c3e3aea735cfd718022e6423d8ef9233a348c9768f0123323b5c3ed90c71b62336c9228d0b1e4e3a7c8ad52bb980242d47ab8fd7173211ec77c8d2325da3c0468f8d19197e326c65d8c9f198232f485892491dc64c147ec8d61257639ac91e8e0d143e43f47eb8c011eae463485a90b1193e326c92493051ac239ac91e8bfd143e38347718fd917522e6423d8ef91a464bb47808fbb22f61fa4764894509da3e2c79b92b118023d5c85a8b9908f6383450f8d2322f625147c58f3724723f62958d19d1b02469c5d59293029e22ac80887a7157e4ac492250fd9de24c3c79b8de70d563eec63387e9081a3d945c98ee1234e43f489d8ed6983746347ab8c1b1fb136064808d809cd73d5c80b8fd7231a300c92490b11dc63f645d48c9f19364c146b08b9908f63be469192ed1e0232fc65e8fc91cd61dd462d8f8d14722f747788c85261a405c6008c0317523664976885511ba47bc8718c23188d4c3698691a69837)) (q (ReplayFast.packedGroup 6 0x28e49748b0b235e388480550fb9f16300420e8de72186307468f8d19197e32ec6608cbd03620ed487d8e851b6e387497292dd13b235ec9228ee7247a31547d691790b3e473a640cfd716622e6423d8ef9128a0c1c4ea87e7190232d46fc92f31de2065c62090b51a464bb47808ed71662107461991991bce430c5d68b9908f627cc8318b0b192241bc835830b1c8e129c62181bd1ed23bdc9224c8198023f5c3d489451a464bb47808ed7166210748cc8de7173211ec77c8d1f1a3232fc65d8cc1197a43046db8e1d25ca4b744ec8cb9248a3bc44f98197069a418c3ba8c8118f62c2c8fa84ef22ce24ec34653039802348c9768f011dae430c68f8d19197a32e498192dd1b6236ac70e8cdb25764bcc6368ecb000d3e2e8c690b5167a065c4f98de721862e6423d8cc1197a3e2c8318e2918f62f0c34685e51ed14bce6008d2325da3c0476b91992186347c68c8cb926064b746d88dab02d6327466d8c6d2575430e85a8fd718023d5c5cc847b1df24bb468f8d191936325c6918c9f197a430c96f92f31e6e3d947738deb1c1a38b48cc8ce31eae38346f58de7197e326c65d8c9f1c3a29547ae90c121763d0493291c699c74b7465c8ef113e6335c0e58ce3083a34cc920924521ba1fa47a08ec921ee251400684ed12a631d48e78f591e72167c6524e2da5da311a7b2d2ed188e30047b28be7186638b45d8841d240a36a46d68bf9185138b685a8fd71eae405c6198b9908f63be47168ef119ae4bcc79b8f65192e430c96f8ee32492348c9768f01183a19e49278d1f1a32326c64f8b311dfa41146ee92ab03621f5c1b98c051802348c976919913e613f442f9053200638cc9954c05a48a30146388e5f1aca3e1a638d1a70d8e3e2c7018e11192631c496e4e2da16a30047ab8e5f24062e6423d92f31e6e430c9248d2325da3c0460e8d1f1a3238b494881e7197232b48cc8db71bae4b745988ebd1c2205ac82287d70be6327472b9015207a469c636925f26823eb2716d2ed188d3d967eb8b9908f63be49768f651eae42d46208b9908f64bcc79b8d191a3e4a1c96e8e1d02d638447268e2d1bce430c9248d2325da3c046f691991dae30cc613854d248a335c8958b31069a2ec48018f15209e38f457c8183234e129c2778e470e864c5c75e853d11a6323c9018c1d0cf2325c8d28e5721463aac7d64c8fa5d217cc6474f659de21ccc62350039bce346468f92dd1c2205ac69192ed1c3a46648959003192e251409b87e71f16323c851893f207d335e64b924f1936327c66b52f39eae30048618c9725be493c9768c9b1a46327c8cc8c4725e63d947208deb1be237dc6fc8ee719ae300468c8d1f250e4b743a48e4d225648e45984e4198023d5c9768c4725e639345bc8d23233233547208c9721864b7c68f8d191936327c6598c011eae4bb462392f31c9a348c8cc8cd51c82325c86192df249e347c68c8c9b193e3b3491c8c009d9b2cc477e90451d9a4aac3f48373072213f41cd90dd1dce4a1c96e874920a638546868f9099674914920854d25ba3b9c3a48b0f19661fa42068f411d9243bc87b8f8d226225143f384ed069a3d347b54cb3992e493c64d8c9f195632ca7b2cf571fae30049768c4725e639346ed8c9721864b7c5cc847b1df23bc49488ee72472338e64b924f1936327c5988efd208a338c9554f919eae325c9278c9b1976327c6608b311dfa45849558c8b217d335e1cd819719ad2ece5a18ebc99673cfc66b4c69927e31a26b2cc1d1cae3dfc6b28faca4bf3d5c9248c1d192e32f4714925f1f5a38247324ca59976330465250c3a5da311c64f8c9b260a35847f88cbd218632cc4f98bb305b238247328f9118e92ece7f88c9f19364c146b08efd218632cc5d98c011cbe27cc6f38d2325da46646198f011a3e34646bd92dd1c223d9435a91a720064914602854d1bc63e1a5d9cd33183a48f47d68dcd17f62eca659cfd71802348c9768f01193e326c9828d611a32347c5cc847b1df23bc465c92dd1eca469c70e816b1c22379c4178cb316fa004c6be906319022c2c90d8fc699673f5c6008d2325da3c0464f8c9b260a358468c8d1f173211ec77c8ef119724b747b291a71c3a05ac7088de7233220bc65982d91d2630046918d191a3e32e496e8e11193e326c9828efd195a379c6b08c1d197e32ec633923d1f5a37345fd8bb29d27418c6408c7b16163f1c90d85f30aca3274749901e996738444178cbf197641340d890fb1966232c8474fc7980231047eb8b9908f63be477884bf1a32347c65c92dd1c3a348c9769199193e326c9828efd083a30cc5d88d61198232f4253913b1c8e4ba42d14f659c3a38446f3882f197e32ec3638f65128a06c47e390fb19663112861d0b51802327c64d93051dfa2e6423d92391e6d2ece95d8bb2a257325c8228861036217cc83190710a7a234c8fb4ded9eae379c65f8c9b1976327c6f6912b1d9a430a5d9d0b51fae30045cc847b1df24bb491c8f3717663bc469992431b6a380c7088c4718023d5c901907f1a32347c96e8bb1192e307433c91a5083a35ec6e990c7247a3c2477392e51b3e36447d68c93252634541188bdb17ae14e477252439fae42d46008b9908f648e479b8ef917663bc46998d2325da3c0468f8d19192e490c70f8e1d23323b5c96e8b951af6301a921d0b51fae3d5c60090172406) (ReplayFast.packedGroup 6 0x38247018e1125ba4cec9438bf91fca3fd405f90051f5934067eb8f57216a463469192ed1e02469c5cc847b1df2430c8ce8e27192e469476c8c1d0cf232fc65e8d0118be2cc40cb8ce7176637146df93331f761aac862840d23163e3462d929719263eb47718da125be318c71491e717fa2ea47b48abf26514cce7eb90b5231a065c5988b9908f63be4861919d192e307433c91a5197e32f47738f09247a3eb4649933318b61dd41e18c6305923e345fe8ba918f20ffc7b4933f157e23c4714901097673f5c85a8d2325da3c048d38d011766317c0cb8b9908f63be4861919d18b239348178d2325da3c046128ded1dad40be8178e45136a1ebc79b8f3b1bce0c2c4728b0b1e3e4152817cfd71a5e39345cc847b1df246749768d23205e46646238e53069a2cf44ec924509de4acc7be4c59a5da311c6978d011a464bb478091a71ba6316469790b51a464bb478091a71a02317c8cc8b3d069a374c0cb8b9908f6347c64b8e45136a24f43d78f3720923cec6f38e531616418c4a28a3918f23c2c89691cb20ed316662c9072a677480c64b8c1d0cf24694784923d1926412c7d64bb3949a2eca6f6d0b5173211ec6db8dd51bda3cda62ccc591765317e7ab9017216a34bc60e867925da2e6465f8c9b192e327c65e90451ac21fa4269930525be3b8c62f9017161e4cec7734c5fa3923b9c9438dc917f23f949128c471c56324c5d08dd300a2317c79d8e530f5e40c28e4d2ed1a464724522919899cf405c99dd287267534068c68d2325da3c048d38c9b193e34040cb8cd719ce35845f88c0d260a3f2c8424d019fae346468f92dd1e1e1d245cc847b1df2430c8ce92ed197e325c6918cbd1a023f5c6008b3123ee346468f92dd1a464bb478091a71b46339c8c18fd71c52346468f92dd0e92348c9768f01234e2e6423d8ef92186467464b903f1fae42d472f8b9908f63be4861919d1a464bb47808d1f1a3238f40c185bb248a3da46f18bff173a42d47eb8e911a32347c5cc847b1df2430c8ce8183248a378c2dd8f691c7a36a407e88ff266e3af26d4cfd71b521d245cc847b1df2430c8ce8d2325da3c046d390b518023a445cc847b1a3e346471e81830b7649147b48c2f1bc63af4452901a9b4f3b1c8cc8ed70d6a369c719820320a62cc482283729b4f3cac85a8f571a464bb43a48b9923321ad46d38da91936327c8558f771c7e292479d854b209e415c2768b0b227d415e9768d2323321ad429e904f260e415a5cec7ff1e6e409470e8c2d1bda3b5a81fd1990d6a40fc7eb8d191a3e4b743a48b9908f63be4861919d197a4ccc7eb8c011a32347c96e8b9908f63be48ce8d2325da3c0464b8cbd1d8e466476b86b5173a2cc41a6904f09da3b247b790a1239e395c6368c2d18ee3284603503f99d204dc3f38369207e322c819904506e619248278f2719fa407c7df5183a3323f5c3a48b9908f63be4861919d198232f435a9183069a2cf49ad84ed06e603847759137230232248268dfb20e233e434651839eae307433c8c9b192e327c8228d6103621fa42f99305209a456c96f8dfb1dc63b9c8388dbb11a6324a8fbcd191a3e4b743a48d2325da3c048d38b9908f63be4861919d183a32f48fb8cd5069a3b5c9ad84ed01c23b247b78eef23063eec7be9245222e3f5c6008e571a464bb478091a7173211ec77c90c3233a347c68c8c97197a491480f8c2d18ee4ccc7738e6518c638a465051179bc62ffc63b8ee7247a3a748e78faca3ef4bb469191989a03411443081b109a60dcc2f9935b2332340467e854b18be41c48fb8dfb20c53c3e9768d231e1d339e7eb8f571a32347c96e8b9908f63be4861919d1a464bb47808c9b193e0e6c0cb8cd721763c4c6738fff23322e7476b4ce99eae326c64f8f1519d237725cecf57192e493c5ce8d191a3e35a464d8c9f197a41146b087e90fae4c14955915b239e4b7c7738c6d0a9a445a861d0b518022e6423d90c317d6320479b91db24722cc28edd0b523b62e6423d90c317d6320479b8d2325da3c0465e90450fae32e4600918d1d22326c64f8d61260a41143eb8bad1a3e346465e8a411756158c8428be3248a473c72b90a3136a407265ccefb234d3e562778f94a3b7300485a8b9908f6430c5f58c811e6e307495d8dcd1f5a42c477192391fb12fae80b8c1d1a3e34646da8e0d1c12384495d92dd17d637347d6923d250e476a640d2ed1a46320466a919899033d5c7eb8c011bce430c5cc847b1df2348c9768f01183a347c68c8cbf193632ec64f91991dae32048228ddd1ac21f5c2f99305249232e47ab8c9b193e32046b09305192e4b7c82287e91a464bb47808ed72332430c68c8d1f21ba3d5c80b89f3192e326c64f8d61260a4b7c77190450be6379c60e86791c3a1ad48959071161e234c7738fc91925437696e90dd180210746bd92411dce347492250dda1ba405c68c8d1f25ba300c9438dc923b5437677f81cb21b932e677881e719724c0c96e816b1c3a327486090151bd6469c77f925f18064752640cfd71802348c9768f011dae30cc8cc8b9908f63be468f8d19166210749818ef11902393435a92051ba64b72640cc4119023c548b68f411a464bb47808ed716621074619919921862eb471189f3032e0d347d49055209e0c2c71e8de5094e391c87d918d21862ff40cb89f31bce2eb46fc8f8b0362))) (q (q (ReplayFast.packedGroup 6 0x4bb45cc847b1e56348c7808e27234e330465e800d0fae45b45c991991dae2cf489d4e65997a39947eb918d1a5e3cfc5988d2325da3c0471391a7173211ec77c8f2b1de2325c71482d918c62ff44a88ba920314cee7eb8c9726763f5c8c68f571a5e3cfc59890c31a32347c9768c97173211ec77c8f2b1de2348c7808e27234e46b4922919d1a1a32ec6608deb1f76342c3f48ec921f20d8c5da8c8b1a5a318c5fe8eb1230e4a4a99dd23d1a5e3cfc69192ed1e02389c8d38b9908f63be4861919d183a3eb499d8dcd243e4aec6314d2f9fae42d49018d2f1e7e346468f92ed173211ec77c8f2b1de2348c7808e27234e46b49228c1d0cf232f47718ee7216238347dd8a1f1e8232a44a2800d192646848258fad239e395c8518dbf1f0a311a79fcfd71eae463468c8d1f25da325c9278b9908f63be47958ef11a463c0471391a7235a491464d8c9f208a35843f4930525be3b9c6858f3f25562ff46bf8e5a9c4f3d5c8618c97249e307464d8c9f197a389c8d290b11a8a3f5c7ab8c011c4e46948588d191a3e384496e8b9908f63be47958ef12186467469192ed1e02325c65e8b311b023f5c60090b524062cc471391a5216238445cc847b1df23cac77890c3233a307468f8d19197e325c65e8e031952487c62d87751f763e347738a3918c62ff49878f371bce097c8328e2914ce34547d64d819b02382477d800d0fae3d047dd8ee725be2e4c8cc8ed711ce374c3ed8caf240a49145fb891b163e3e526a2d0451ac235143eb930525be3b9c706892f1df64aac7d68dcd1e2535167ab8e27234a42c468c8d1f1c224b7464d8c97193e32f48228d610fd21f5c98292df1dce38346a28efb05723602713cfd7202e346468f8e1125ba2e6423d8ef91e5649b47784e119fae3d5c80b8b9908f63be47958ef1183a19e49768cbf1936348c64f8cbd1c22389c5ee8b311fb241146ee84d323324a9c67b8db926a63b8a713cfd71eae30048c690b506da2e6423d8ef91e563bc4861919d192e307433c8cbf1936327c65e8e2722723f5c7ab836d1c222e6423d8ef91e563bc464b8c1d1936327c65e8fe51db24cd47eb8f5724063b6460e90c31fca38445cc847b1df23cac778919d1936325c64f8f411bba3eec77392df20f63f5c7ab8c9f19363774598836d1c222e6423d8ef91e563bc49768d23197a3bec3eb8b751cc22e4c687507b9f5a3734962907b1a0638a46318ce517354cd600687e71b3a3bfc77392df260a358499a8c69248a38dc77d8faca66b4bb46918d0ea27346946498ca91a4e3bfc77392df260a358490f8c5b0eea3fc4269913917524c3c41e8f37266a379c70e8f6924362b2c22f834120b5389e7eb8f57173211ec77c8f2b1de2430c8ce8e27192e326c64f90b12492498491e8ee3260a36747ec91b11ac2496498e929b1d16318c00991b69a4f0ae46ce8d2699533d5c65f8c9b193e32f465451a59fae3d5c5cc847b1df23cac77890c3233a325c8d28c9b193e3b8c7848fd925be4c749829255182e318a6ced2ed1a463672687d1991a1e348c9768f0123323b5c64e8db719b5343e266924497273f5c7ab90b51802327c64d8ddd16622e6423d8ef91e563bc4861919d197e32ec6608b931a1e3cdc645930f1fe13b667eb8f57183a430c7f2836d1c222e6423d8ef91e563bc48ce8d2325da3c0464d8c9f197a3b647a08ec31bba3eec7348b311dce491471b8fad1df62dd473090431b6e386c66d8ed69db34bb469192a7233138de7eb9203173211ec77c8f2b1de2430c8ce8c971b9a4b1483d8d031c52318c4ac8b9a9e573f5c85a8f2b173211ec77c90c3233a389c69192ed1e02307433c8d191a3e35a464b91a5197e32f471b8ed91c9624045048d012176339c7eb92031caa3b644808b9908f63be4861919d192e493c60e8d1f1a32326c64f91c922f6335c6808ed9120232f45338efb1bde41143eb4cd79f5a37345fd8d15257638a466b8f8f208a35845be931b255545ee7ab91c91a023b6460e8679192e469464d8d23193e32f46c0917b1fae3d5c6808ed9173211ec77c90c3233a326c64f8cbd14ce3bec00687d716ea3c548798e7d1afa377485a8d2f1b7e240423d81971b0a350479b8b0b1906375479d935b0b8e21c4739517b9df6324c0068f0922f6377285dd2dd1e1e42ec59881971d8e466476b834d19d24d6c16489d50cc613b40708c5b1d923bbc7dd8f27248a3f148e48f0919263a8479b8ddb1b2a080c83e8e471fca41847148a67258a3eb285dcfd71eae405c7878b9908f63be48ce8d2325da3c0460e8679197e326c64b8c9f197a411485d8d610fd2134c3248fff260a466476b92df22b63c9c7718ee7248a153491291bb19253f969018e570f0a340c7d64ea18c0e3a827e2cc01185a2ffc2a68fc49b033f5c9018f571caa2e6423d8ef92186467460e8679192e469468f8d191936327c7d68dcd17f634548b592bb1c52324c7718f0925be318c9828c179916305c6b051c99fae3d5c6808ed9173211ec77c90c3233a326c6918c9f249248f49828b0f239235843f48ec909da36028b5d2031caa347c68c916a9a03480c64b8c1d0cf2469468f8d191c1a38247018e1125ba340468c8d1f1c22339c96e4d019e1248f46498fad22d735ac6818e639cc645aa76cd017192e469476c8d2325da3c0460e8d1f1a32469c6808db51c1a) (ReplayFast.packedGroup 6 0x4c146b08c1d247a3eb47289245173211ec77c8d1f1a3232f48ce8c8b1c163d5c7eb8c9f1936325c80b8ee725be4c146b08b3d11962e6423d8ef9233a348c9768f0119aa3b5c77f8cc1197a38cc3ed8ef10d060d342bf918b0fbe004c7708f210d1a33cc6a94e0ba4824b747058f7119162cf44658f2b197e325c65e8683069a15fc8c58f0f0fbe39ec7c69125235e1e246dc8f9e9ee33bc47b891a7070a075c67a8efaa31b3d5c600918d1ca249146168c971e56405c6ee8ee7248e3bfc6cc8c0b17524dd486a4ddd9fae300472892451e562e6423d8ef91a464bb47808c1d1a3e346464b8cbd1bba473c598902119aa3b5c8588fad1c0e410474592b71f5236747788caf25b942c67ab8fd7231a42d469192ed1e02335476b895316623cac5cc847b1df242c492490ad1dc63fc471987db174a48bc7788e7f0b2a0d340e58f2ca043348c9769198a39f3d5c6ee8f2b183a326c64b8c9f197a45846b0930524923eb470390409bbb3d5c7288d2325da346468f8c1d1936327c65e8ddd1fae30047289245173211ec77c8d2325da3c0468f8d191662473c6ce92dd204233540e58ed7195e3bc2810d2ed1a4646628e7c28f1ca24bb4691922b1d7e254c8cc4ddda08a37746b087e90fae159498292491f5a381c8e78efb204236748e2877b19ba4662915d2451a464bb48cc8fd71a464bb47808cd51dae254c74580131e821f9c2068ee1051e2cc45cc847b1df2347c68c8cc1197a232c3468cf9233a462c9158ef11ee2469a67cd0b51cbe30047eb8b9908f617947b48cf917fe348c9768f0119aa3b5c77c8d1f1a3210744e392f92482378c72f8e4f09de4a947884de39cae378c96e8ef11ade3efa728d2ed1a46330465e91991ca2342c2778a4522b639e491188cb26dd39e67eb8b9908f63be473c919d1a464bb47288d0b188e3cac64b8c1d197a2cc420e90ad1f5a381c75a515b9eae348c9768e511a16466460e8c9b193e41146b087e9260a456c60992489cf33d5c7eb8d2325da39446858c4723323cac5cc847b1df2307464d8c9f1a1a39e47ab8deb1e56326c64b8cbb193e330465e8e07195a3cac64b8cbb198232f487c4cada56e32b273ccfad2162492477193051fb2358473c90ad0fb63bc49068e9f1ef939e64658e789ca34bb46238d232332394480b8c1d1a3e3464773923d1f5a428c7ab8fd7193e326c64b90171dce4b7c9828d611e56491c77f8b9908f63be46608cbd1ba6453c5f98ef11b163f5c7ab8c97202e3b9c5cc847b1df23bfc795924717e63bc46e9914f17923d5c7eb8b9908f63be480b8c971dfe3cac773924717e63bc40c18c9f19364b7c9828d61069a374c8a78cc1197a38cc59e84ef1efa0d8c4f691371e421a346398d5297933d5c6008183193e326c64b90171dce4b7c9828d611dfe3cac9238bc91fee318a6c5d22f167a13bc631868309fa232c3468ee10fbe095c6c550a3a5ba428c70584cd1c4e0034761916d221e343427790a4a21f3d5c64f8c9b192e4b7c9828d61198232f49178b3d09de1a344658c629fef3df47fb910e97e730046e98d8d0fb6239c5f9514f9fae30046c68e4d10be3bc43ed8bf2a45f3f5c600918d1eae2e6423d8ef9233a325c7959247245e3f62656d161195a42fa75ad14f1d6943e63f48e8b21f232b664590409c1325641118ebca02f3d5c80b8e091e56325c9278c1d1936327c6568efd260a492496c8fad24ee3d448428bbf17823dd2656d0171fae30047ab9203173211ec77c92ed188e32b47788d191a3e4a1c96e8f0f25b62e3c5c68d23233238245f38f2b1ad2307464d8c9f24a6371c7e48d8d24e642549168bf117622ebc6129245233a439c7be8c3d06c64334740913f1a56462c7d690aca4a73f5c7ab901718022e6423d8ef925da311c6568ef11a32347c94392dd1e1e348c8cc8e091e56325c60e8679197e326c64f8cbd24a6491c96c8fad1dc64c146e08d61069a3f2493c922d192638ac9228e0511a636e416484ef22f94a1e80b92871b924252704d0171a3e34647048db51c164b7494390949c133cac60e867925da347c68c8cbf1a46327c65e8e091ac23bf46738dc91b8e36ec96e925b1dc6324c8cc8c4700f636e47c683ff1f8a389a673cce7202e3d5c6008fd7193e382477e92ed188e4b6c5cc847b1df22f747788d611a46466499d8f2b192e307433c8d1f1a3232fc65e92dd1e1e497c80b92ed188e3e341ff922d1c4d497e92f854d248a31b47e491d91c5636e46498ee3248e2f249398ff1176248c292fd0172129389e65e8c6d239d4cee80b8f2b25da325c65e92d91b8e4cea704d0171e564bb464d8c97197a4c1496c8dc72677339c84a933b188e15347c68c6d07fe473a99dcf57202e325c79592d91b8e4b7c7718c1d0cf24bb468f8d19197e348c65e8ce71f92476496e8c93233238ac6dc4bdda02e3cac9768c9b192e327c5ee8efd260a4b646e390950e66311a795cfd71eae2e6423d8ef9183a326c64f8f2b1de24cec5ee8efd260a49247048fd724064bb45cc847b1df23cac7788d231e02389c8d3933b17ba2cc482287d71936327c77e930524be2fe46e08f7f23bd38267d68e091fae405c5cc847b1df23cac778933b17ba2cc482287d71a32347c9768d231e02389c8d391ad248a32f48e7926d21454cee99d8e091cca3d5c7eb8c971a5e4b7c79f8d191a3e)) (q (ReplayFast.packedGroup 5 0x2cc45d890e3027e4bac6008fd71fbe2e6423d8ef9233a348c9768f0119aa3b5c6198ddd17f6366c6e68b311762438c09f90ed24b23d5c7ef84ef202e326c64f8cc1197a3b2489b913f221e2cf4773868d18e63afa92cc57916aa13bc92c8c011fae42d462092031fbe2e6423d8ef9233a348c9768f0119aa3b5c6198ddd17f6366c6e68b311762438c09f90ed1c1e107459e8e311e56307433c8d1f192e330465e9197081a3d047c68ee1026e1a344658c7f18f60acc83c91351ed2310c723853d174247ac8258d03234e395c953856720d1465e6ee8c1d0cf2347c68c9197224e324a92cd2591dc61034770910ea5d73b9c92392eb26c143b69018ddd17f6347c68c92dd1ad6398c8764fdf9bba2fec9018ddd1fbe370c65f8c8b202e348c9768f011a3e346465d8cc11d3a3d5c9018ddd1fbe370c65f8c8b1a3e346464d8cbb193e33046f59161197e0a3c7ef8c8b1bba307433c8d1f1a32232c9738e2925d63f0c7718e011c1e324a973d2031bba3f7c6e18cbf1a3e34649738d1526ca395c6ce8ff9248945868b08d61217e4c146869245262626ac54f90849d3b3b9c74e92eb234e34549b291df070a491472b8d0d22d639a41b18ec3228237c46fc91991d8a159c953516ba5da348c26691989927324c8b592dc9fbf3d5c9018cbf1916377480b8f2b192e307433c8d1f1a32326c64f924725b23b8c77393051ac23f7c7ab8c9f1936325c79592d9260a358465f9017248e3b9c6f58c8b197633046ce92590fd235e49154fdfa5ba2fec8b58d15192638a47008fc2997f3d5c9018ddd202e3cac64b8c1d0cf24bb468f8d19197e326c6918c9f197a2fec7ef8c012406493c6ee8bfb1b1a370c8b78f511fe242145d78a9f1f01493e6ee90171e56325c9278c1d0cf2347c68c8c9b193e2cc477e8fd91dfe411498292ab1dc61fa496c92672386349c9628c929fbf491c96c8ee31dce4c147f88d611fbe1aac68a92c51b3a383c6499259081a3e346dc91989fbf37747958c970946147c7ef8d5c9bbb348c976919918023f5c7ab90171bba3b9c64b8d2325da3c0466a8ed7231a318c64f8c9b25be4c146b08b9908f63be47959247183a3bfc70592ef1de21a0c20e8bb11ca24914616923d1f5a232c791925718023f5c7ab8c9f1936325c80b8ddd1dce4b7c9828d61167a348c9768f0119aa3b5c8c68c6311962e6423d8ef91e56491c77f8e0b25de3bc468c8d1f1ca2491420e924125ba3c3c6608cbd0fbe004c7708e6119f21a3292bd2571882397c35384a726621d0c75e5257a34e075c92b4e0b9eae30047eb90171bba3b9c64b8d2325da3c0466a8ed7231a318c64f8c9b25be) (q (ReplayFast.packedGroup 3 0x3f5e7eb92031cbe3d5c5cc847b1df23f7c8ce8c9f19364b649828efd176236646b08ddd17f6405c7958c97248a30c4604813f0692475c72f8fd71fbe2e6423d8ef9233a327c64d92d9260a3bf46cc8ddd176230241a48c3118022fec7268f0f1d9e213477851d7a3ae38246ee51d7a3ae40946e181bd248e3fc4773922b244530067eb920318022e6423d8ef91fbe467464f8c9b25b24c1477e8bb11b3237745fd8dcd1a3e346496e90ed1ad6348296ccfd7173211ec77c8fdf233a37747958c9725e24b62780cfd718023d5c9018b9908f63be47ef919d1a464bb47808cd51dae30cc6cd8ddd17f6373480b8f2b192e) (ReplayFast.packedGroup 0 0x3f5c600916b193e326c96c93051ac24bb47808d232331)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000080180001000000000000440000000000400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000080180001000000000000440000000000400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j6.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [8,34,47,58,102,106,156,175,176,187,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b53,b78,b87,b88,b93,b121]) rfl
