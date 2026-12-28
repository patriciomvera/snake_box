import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1183547452611514839356069363806)) (leaf 35738356211759)) (.fork (.fork (leaf 4342109) (leaf 58384737)) (leaf 53582199))) (.fork (.fork (.fork (leaf 452503003883) (leaf 78624276406403)) (leaf 87420906365063)) (.fork (leaf 68727060930605) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 693292364427837482149534138376)) (leaf 99517413531813)) (.fork (.fork (leaf 469013799703) (leaf 137997098901595)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4489713)) (leaf 96214716899343)) (.fork (leaf 4473335) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 128108474425541)) (leaf 72019286728707)) (.fork (.fork (leaf 88521357598865) (leaf 140204310323383)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4243717)) (leaf 4407743)) (.fork (leaf 120406926319643) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 42280214599)) (leaf 114909770817677)) (.fork (.fork (leaf 140203907735727) (leaf 85218258296859)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 43756789853) (leaf 461630923525)) (leaf 4391261)) (.fork (leaf 4497955) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1134023806189564056888371396682)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 442301211343) (leaf 88521357615247)) (leaf 4301323))) (.fork (.fork (.fork (leaf 673) (leaf 139105067032699)) (leaf 639)) (.fork (leaf 66527500738601) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4407683)) (leaf 29140078370853)) (.fork (.fork (leaf 96214716899367) (leaf 99517815234611)) (leaf 4227397))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 114912724066501)) (leaf 131407143362735)) (.fork (leaf 1030033819615609698666218127392) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 70926084087873)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 138005287166179)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 56679153) (leaf 57990033)) (leaf 469282267927)) (.fork (leaf 110511187435657) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 70927023743041)) (leaf 53332690001951)) (.fork (.fork (leaf 117111747322053) (leaf 4227381)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4424185) (leaf 85221748859011)) (leaf 671)) (.fork (leaf 4342047) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(monoC true 29 8 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 472235418401)) (leaf 455456154355)) (.fork (.fork (leaf 70926889525313) (leaf 117110136348821)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 4276485) (leaf 881482221023039860632889884708)) (leaf 4440573)) (.fork (leaf 44535523123217) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66524816023605)) (leaf 4407703)) (.fork (.fork (leaf 124802288099427) (leaf 110512261243017)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4407727) (leaf 14844950634499)) (leaf 653)) (.fork (leaf 132506789388457) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53328528793617)) (leaf 24740152582149)) (.fork (.fork (leaf 120407060602907) (leaf 66528037642313)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4506097) (leaf 88520954912905)) (leaf 51944013910)) (.fork (leaf 58384693) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 673482904471784551806394269704)) (leaf 95111849811981)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 980510172086854270676569718796)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4440523) (leaf 96211495673871)) (leaf 96218475782191)) (.fork (leaf 4473315) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4211027)) (leaf 86322065793051)) (.fork (.fork (leaf 55614063) (leaf 56302275)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4506029) (leaf 53332690001999)) (leaf 4456961)) (.fork (leaf 4588017) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4292929)) (leaf 4497955)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 56515293)) (leaf 53002939))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 130306155323469)) (leaf 4456953)) (.fork (leaf 4210975) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 54155709)) (leaf 16516627844052246619)) (.fork (.fork (leaf 4571573) (leaf 4506057)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 58384681) (leaf 1084509830141125496230477217846)) (leaf 114912858317001)) (.fork (leaf 16516663028424859803) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 95118293082253)) (leaf 4309253)) (.fork (.fork (leaf 53008689) (leaf 55531042086981)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4571585) (leaf 4407755)) (leaf 74225826193411)) (.fork (leaf 85214231748619) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66528440148023)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 112706183635021) (leaf 48934106112023)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 140203773255855)) (leaf 136905775440087)) (.fork (leaf 45636067449) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 455858856691)) (leaf 4227353)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 135805726941411)) (leaf 56859399))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 107212249784323)) (leaf 88520954929301)) (.fork (leaf 53332287348809) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 69825498701903)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4555261)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 70926621089889)) (leaf 114912724066449)) (.fork (leaf 129207986053219) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 67627683438643)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 48051224604) (leaf 871577492225609516479219892256)) (leaf 54172095))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53331750395921)) (leaf 911196409186092209084383756336)) (.fork (leaf 4555177) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 133606166782051)) (leaf 123709622493385)) (.fork (.fork (leaf 4587973) (leaf 4473303)) (leaf 4268551))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4588003)) (leaf 1138976170883411369896697167948)) (.fork (leaf 55761537) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4489709)) (leaf 123705863938193)) (.fork (.fork (leaf 4522423) (leaf 1129071441495734758279226654792)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 625)) (leaf 1109271653573455062324326301760)) (.fork (leaf 583) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 138001528610971)) (leaf 66526426767385)) (.fork (.fork (leaf 47834058006599) (leaf 4588033)) (leaf 4522391))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 127007486189767)) (leaf 461765157637)) (.fork (leaf 57416523) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506789388489)) (leaf 52822711)) (.fork (.fork (leaf 55269957) (leaf 62129722695761)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4571561) (leaf 577)) (leaf 1143928535577245169356555534414)) (.fork (leaf 48934106505241) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 99513654517813)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 136901614280873) (leaf 121510330736797)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4473337)) (leaf 62129454227497)) (.fork (leaf 4489725) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123708011454623)) (leaf 70925010313305)) (.fork (.fork (leaf 44535388905489) (leaf 1228113899115955198962762645616)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 141303956299993)) (leaf 473443525411)) (.fork (leaf 655) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4342021)) (leaf 139103053652125)) (.fork (.fork (leaf 54663675) (leaf 66524279119897)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 443375084243)) (leaf 629)) (.fork (leaf 52212482138) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4456951)) (leaf 134705812644067)) (.fork (.fork (leaf 140204578660475) (leaf 473711993635)) (leaf 4235779))) (.fork (.fork (.fork (leaf 48453926946) (leaf 457335431929)) (leaf 67627280851043)) (.fork (leaf 4325725) (leaf 16512123694669062235))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 140204578791547)) (leaf 4424161)) (.fork (.fork (leaf 53565813) (leaf 69823216607263)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 35736342749209)) (leaf 16480616639220310139)) (.fork (leaf 4522497) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 132506252353741)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 99509896388629) (leaf 127005338427527)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 141304224686305)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4424129) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 475188568873)) (leaf 54303183)) (.fork (.fork (leaf 53205321) (leaf 47380054034)) (leaf 4522419))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 970595771292620742025836265480)) (leaf 58383297)) (.fork (leaf 53331750035473) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 57809787)) (leaf 57730333810761)) (.fork (.fork (leaf 4374789) (leaf 841863304062557166928214392852)) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 4506083) (leaf 133606435217507)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136905372803273) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 29140078338053)) (leaf 141302345244833)) (.fork (.fork (leaf 138003407790235) (leaf 138005018534011)) (leaf 4227445))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4506059)) (leaf 1143928535060736335292688089166)) (.fork (leaf 56187573) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53689057392)) (leaf 105015105904807)) (.fork (.fork (leaf 4210971) (leaf 141304224768237)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1267728283084220674327277469824)) (leaf 85214231765019)) (.fork (leaf 58399683) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 452637237995)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 67626206978075) (leaf 4268551)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 66526963769429)) (leaf 4260161)) (.fork (leaf 29138736029701) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 92919001391241)) (leaf 132505178546321)) (.fork (.fork (leaf 99515801968661) (leaf 458677773053)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 445120127705)) (leaf 123709890928845)) (.fork (leaf 58384761) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 59930430972003)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 96210421899303) (leaf 53332287234073)) (leaf 4407803))) (.fork (.fork (.fork (leaf 54139323) (leaf 124807791796355)) (leaf 114912455172233)) (.fork (leaf 4473319) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4424137)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 132506789404841) (leaf 89619258433539)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4587983) (leaf 454113813233)) (leaf 56892171)) (.fork (leaf 99517816021045) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 62129722662957)) (leaf 468879565591)) (.fork (.fork (leaf 4276503) (leaf 57629541)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4227393) (leaf 1257824460501553204927940493436)) (leaf 141304224555201)) (.fork (leaf 68727597867061) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 119311441666247)) (leaf 139103322218701)) (.fork (.fork (leaf 134706081079523) (leaf 109410601984131)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 58384741) (leaf 139104664461493)) (leaf 54122937)) (.fork (leaf 57039645) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 51132995575837)) (leaf 35737953558581)) (.fork (.fork (leaf 136905372803241) (leaf 5021876)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 451026428647)) (leaf 693292364427837485998026178568)) (.fork (leaf 124805644050563) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 61029271330887)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 113811198697607) (leaf 112713163448397)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4227369)) (leaf 53942691)) (.fork (leaf 458543538941) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 112706183602245)) (leaf 69825364418591)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 136905775063223)) (leaf 54335955))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 45099130993)) (leaf 87421443301511)) (.fork (leaf 4588027) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 123709085573325)) (leaf 124808194449539)) (.fork (.fork (leaf 58384725) (leaf 926053502972490749277473914966)) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 4538779) (leaf 4342041)) (leaf 70926889394241)) (.fork (leaf 55204413) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 58384719)) (leaf 4309265)) (.fork (.fork (leaf 42682916941) (leaf 4366867)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 139103322218709)) (leaf 955748349207967563039883952259)) (.fork (leaf 57613155) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 54712833)) (leaf 4587977)) (.fork (.fork (leaf 106113677861009) (leaf 54499815)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4374809) (leaf 822053844696854088489839919116)) (leaf 250)) (.fork (leaf 88521223397517) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 136905775440055)) (leaf 5014110)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 464584073995)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4374829) (leaf 66524279136309)) (leaf 62128917192777)) (.fork (leaf 4538777) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 1238016210762704572061983604852)) (leaf 70926620958785)) (.fork (.fork (leaf 112707257344069) (leaf 4456849)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 49796268086) (leaf 56875785)) (leaf 4473301)) (.fork (leaf 16079778123998781467) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 139104933028021)) (leaf 52883652708)) (.fork (.fork (leaf 57056031) (leaf 4243781)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4506095) (leaf 466060649233)) (leaf 58006419)) (.fork (leaf 443643552467) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1084492905179650891422031331382)) (leaf 62129453998121)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 455321920243)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1218209169838954549289179250796)) (leaf 4210959)) (.fork (leaf 85214097530891) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 123709890863261)) (leaf 4424165)) (.fork (.fork (leaf 16480603444543774819) (leaf 693292363247137775041065943048)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 57730333745221)) (leaf 4522491)) (.fork (leaf 123709085556881) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 138004750229731)) (leaf 98)) (.fork (.fork (leaf 54909465) (leaf 33538661785629)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4571523) (leaf 58219437)) (leaf 467402990357)) (.fork (leaf 4555201) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 54893079)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 128107668906183)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4522401) (leaf 55237185)) (leaf 123705863954577)) (.fork (leaf 31339638497305) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 56695539)) (leaf 4407731)) (.fork (.fork (leaf 55528894341157) (leaf 132507057823917)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 476933612333) (leaf 92919001325703)) (leaf 55056939)) (.fork (leaf 4522457) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 34638307647519)) (leaf 4538839)) (.fork (.fork (leaf 453979579121) (leaf 4465183)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4260137) (leaf 127008828350631)) (leaf 140200686117039)) (.fork (leaf 141303956250817) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 101717107974297)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 53332689936415) (leaf 47832447000599)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4563499)) (leaf 140204444672231)) (.fork (leaf 1163737994057491022556762914902) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4505987)) (leaf 121509793341517)) (.fork (.fork (leaf 44964896879) (leaf 35736342732825)) (leaf 54680061))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 58384753)) (leaf 43432789811215)) (.fork (leaf 693292364427837485998026178580) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4489729)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 58203051) (leaf 4571567)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 56367819) (leaf 4440571)) (leaf 99513654485013)) (.fork (leaf 53959077) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 48933972287513)) (leaf 35736342732817)) (.fork (.fork (leaf 58384665) (leaf 53762445)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4292893) (leaf 62127843434573)) (leaf 110512261111943)) (.fork (leaf 631) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 478275953455)) (leaf 55253571)) (.fork (.fork (leaf 4522451) (leaf 4243805)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4571575)) (leaf 56138415)) (.fork (leaf 138003407855771) (leaf 124801751228515))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 124808731320451)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4260135)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 112705378295821)) (leaf 464315605771)) (.fork (leaf 4432411) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4555259)) (leaf 46732801122309)) (.fork (.fork (leaf 4530727) (leaf 53332287348761)) (leaf 4456919))) (.fork (.fork (.fork (leaf 55941783) (leaf 4292891)) (leaf 4571537)) (.fork (leaf 46734143692805) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4465183)) (leaf 53331750395977)) (.fork (.fork (leaf 4358513) (leaf 54843921)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4588005) (leaf 1138976170440675999679115264076)) (leaf 105015105904687)) (.fork (leaf 132505178595533) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 762606125262424593148619816980)) (leaf 138001394393243)) (.fork (.fork (leaf 66526426865689) (leaf 4473257)) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55220799) (leaf 1247920940039705221737177874552)) (leaf 31339772813337)) (.fork (leaf 101716973658265) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 440556167885)) (leaf 4440461)) (.fork (.fork (leaf 40132468775) (leaf 72018481422339)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 601) (leaf 708149458509379421723259224078)) (leaf 443509318355)) (.fork (leaf 15940171481205268579) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 118210990497927)) (leaf 58186665)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 58384705)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 42145980485) (leaf 123705863954585)) (leaf 70927023743073)) (.fork (leaf 100617059360903) (leaf 4456913))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 116008879808643)) (leaf 138004481663099)) (.fork (.fork (leaf 57465681) (leaf 124806046703747)) (leaf 57269049))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 131403384938543)) (leaf 46843117578)) (.fork (leaf 464449839883) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440541)) (leaf 54876693)) (.fork (.fork (leaf 4440475) (leaf 136904835899561)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 4407775) (leaf 673482905652448238364382052364)) (leaf 599)) (.fork (leaf 4424105) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 4407707)) (leaf 57449295)) (.fork (.fork (leaf 4424109) (leaf 1064700371882249584611597336622)) (leaf 58384669))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 688339999733990172990103502854)) (leaf 35737953542169)) (.fork (leaf 53823291506) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4342045)) (leaf 4506061)) (.fork (.fork (leaf 4276505) (leaf 119311441666201)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 54352341) (leaf 4555237)) (leaf 4571547)) (.fork (leaf 473577759523) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 119311039013063)) (leaf 122606352326811)) (.fork (.fork (leaf 4292909) (leaf 123705863938201)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 4489645)) (leaf 4456879)) (.fork (leaf 437334549187) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 85214097530899)) (leaf 40669405231)) (.fork (.fork (leaf 50601672770) (leaf 138003542139035)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 30239724216359)) (leaf 4505997)) (.fork (leaf 1223161534459014884902752075886) (leaf 66528306077785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4440499)) (leaf 635)) (.fork (.fork (leaf 57729796874309) (leaf 4440501)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 55531042054213)) (leaf 4587989)) (.fork (leaf 136905775308983) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1138976170883411369896697168012)) (leaf 457066963705)) (.fork (.fork (leaf 42686259806) (leaf 437468783299)) (leaf 1148880900271092483463989821520))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 46574649350)) (leaf 111610833232003)) (.fork (leaf 119307280507029) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 911196409186092210184164016176)) (leaf 4522421)) (.fork (.fork (leaf 56548065) (leaf 4260167)) (leaf 5218911))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 56154801)) (leaf 131407277777123)) (.fork (leaf 130303739076653) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 54368727)) (leaf 4440531)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 53975463)) (leaf 4522493))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 70927023808609)) (leaf 53332287332425)) (.fork (leaf 4506001) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1247918824308831417896466317432)) (leaf 56531679)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 106115557138605)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 40266702889)) (leaf 136904298930377)) (.fork (leaf 88521223381137) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 127008962797667)) (leaf 52229017165851)) (.fork (.fork (leaf 136905641205941) (leaf 4260113)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 67627817787491)) (leaf 1049843277800734667185996464168)) (.fork (leaf 59928820162629) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1143923699357457876775989264462)) (leaf 139100905971885)) (.fork (.fork (leaf 623) (leaf 120406926254107)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4489723) (leaf 5218508)) (leaf 931005867666333555936184696888)) (.fork (leaf 138004481728715) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 441898509007)) (leaf 105015105675311)) (.fork (.fork (leaf 53330676293663) (leaf 4407779)) (leaf 4440451))) (.fork (.fork (.fork (leaf 4391269) (leaf 4522395)) (leaf 4440493)) (.fork (leaf 4358505) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 827006209981051255601953849358)) (leaf 4424149)) (.fork (.fork (leaf 4407791) (leaf 125908377215173)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 88521223397525)) (leaf 4538785)) (.fork (leaf 113809185431687) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 43433863553039)) (leaf 127008023044231)) (.fork (.fork (leaf 461496689413) (leaf 118207768879239)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4243741)) (leaf 55958169)) (.fork (leaf 70927023611969) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4972590)) (leaf 4309317)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 135804250415303)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 53598585) (leaf 67627415068771)) (leaf 58384685)) (.fork (leaf 4358441) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 70926620958809)) (leaf 58384717)) (.fork (.fork (leaf 127008828317795) (leaf 657)) (leaf 4210983))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 127005338443943)) (leaf 112707257376845)) (.fork (leaf 140204713140347) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 114909770817673)) (leaf 80823433846787)) (.fork (.fork (leaf 53017886822) (leaf 86322064891931)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 85222151577731)) (leaf 4530727)) (.fork (leaf 641) (leaf 16512158879041675419)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 102814740275227)) (leaf 57645927)) (.fork (.fork (leaf 647) (leaf 4309321)) (leaf 5021748))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1178586625400023222798062420060)) (leaf 42336097181701)) (.fork (leaf 101716972740661) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 679)) (leaf 141304358772929)) (.fork (.fork (leaf 4473317) (leaf 99509896421429)) (leaf 55827081))) (.fork (.fork (.fork (leaf 54696447) (leaf 66528037642341)) (leaf 673482905652376172523805573128)) (.fork (leaf 4506031) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 55974555)) (leaf 35736342749201)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 112705378295877)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 99509359386645)) (leaf 53331750412365)) (.fork (leaf 4432411) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1168690358751333830316596068440)) (leaf 437603017411)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4505991)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 1049828770395719859609753681960)) (leaf 4407783)) (.fork (leaf 135804653084887) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 57596769)) (leaf 645)) (.fork (.fork (leaf 100617059377319) (leaf 57432909)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4456857) (leaf 58384671)) (leaf 103915996995637)) (.fork (leaf 112711552868493) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 131404458745903)) (leaf 4571527)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4456841)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1143928535577249675704961974350)) (leaf 4210999)) (.fork (leaf 95117218521101) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 127004935774343)) (leaf 98416693764227)) (.fork (.fork (leaf 95115071037453) (leaf 103916265447477)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 44535522664463)) (leaf 132506789159081)) (.fork (leaf 593) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4473299)) (leaf 54532587)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 443777786579)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 911196409186092210183895384112)) (leaf 120407194820635)) (.fork (leaf 136904298930329) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 137997233135739)) (leaf 464718308107)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 7129)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 48856629288) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4571565)) (leaf 4407759)) (.fork (.fork (leaf 53330676293661) (leaf 125909316690019)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 51809779796) (leaf 438945358537)) (leaf 4399639)) (.fork (leaf 105015642808479) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 39058595863)) (leaf 56171187)) (.fork (.fork (leaf 131403384741935) (leaf 4555257)) (leaf 56711925))) (.fork (.fork (.fork (leaf 4538769) (leaf 55040553)) (leaf 5218380)) (.fork (leaf 458812007165) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4538829)) (leaf 473846227747)) (.fork (.fork (leaf 109411004637315) (leaf 68727732084829)) (leaf 4456945))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 51132727140421)) (leaf 53331750412361)) (.fork (leaf 138001260109979) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1005271996146404661023355322390)) (leaf 141304358985975)) (.fork (.fork (leaf 128107132035269) (leaf 1158785629363652716749034913876)) (leaf 4489627))) (.fork (.fork (.fork (leaf 435992208065) (leaf 119311307448473)) (leaf 136905372803301)) (.fork (leaf 96218744217647) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 134702322327605)) (leaf 4210967)) (.fork (.fork (leaf 107211712913411) (leaf 4211031)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1163730740281207899548793618518)) (leaf 4276521)) (.fork (leaf 4325697) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53385567)) (leaf 137997233119347)) (.fork (.fork (leaf 64328477483107) (leaf 106115288703129)) (leaf 681))) (.fork (.fork (.fork (leaf 53926305) (leaf 4538831)) (leaf 18144022437905)) (.fork (leaf 130) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 47782756376)) (leaf 4243763)) (.fork (.fork (leaf 4440533) (leaf 141304358904033)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 50064736314)) (leaf 439079592649)) (.fork (leaf 1005271995260933923337441165334) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 16476112489837125755)) (leaf 138005018599603)) (.fork (.fork (leaf 457201197817) (leaf 51129505521691)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 42334217674757)) (leaf 30238650343447)) (.fork (leaf 861672762837928402911926845516) (leaf 54548973))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 460154348287)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 51407077454) (leaf 53332555702301)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4563499) (leaf 4522453)) (leaf 138004616012003)) (.fork (leaf 1228113899115946189564484649072) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 891386950410734484999266664520)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 99516339658901) (leaf 4292895)) (leaf 53746059))) (.fork (.fork (.fork (leaf 122) (leaf 123708011454617)) (leaf 727958917284696619459446849542)) (.fork (leaf 105015105871919) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 38521659407)) (leaf 123710025162959)) (.fork (.fork (leaf 56122029) (leaf 34638307581975)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 51133264076869)) (leaf 127008023060679)) (.fork (leaf 58022805) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4555249)) (leaf 4456887)) (.fork (.fork (leaf 444985893593) (leaf 66528305913909)) (leaf 172))) (.fork (.fork (.fork (leaf 4325659) (leaf 123709085556937)) (leaf 134705544077493)) (.fork (leaf 136901614297269) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 467671458581)) (leaf 615)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 643)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4424193) (leaf 35738356146207)) (leaf 454248047345)) (.fork (leaf 1158785629363652716749034520660) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53331750363153)) (leaf 44535388905541)) (.fork (.fork (leaf 44) (leaf 1030033818471898054197563752480)) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 136904835915945)) (leaf 85218258313243)) (.fork (leaf 101716973494325) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 226)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 31339772813353) (leaf 46173003905)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4538837) (leaf 109411541508227)) (leaf 4325661)) (.fork (leaf 53332555767837) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4309289)) (leaf 132507192058031)) (.fork (.fork (leaf 575) (leaf 732911281978543932467369508872)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 469148033815)) (leaf 139105067163771)) (.fork (leaf 56908557) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4571553)) (leaf 96217938911367)) (.fork (.fork (leaf 92918464454791) (leaf 29139004465157)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 140202833862863)) (leaf 4407799)) (.fork (leaf 56482521) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1030033819615609698665949691936)) (leaf 67627146567723)) (.fork (.fork (leaf 57105189) (leaf 55089711)) (leaf 4473289))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 64328745918563)) (leaf 455590388467)) (.fork (leaf 48933703852101) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(monoC true 13 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 123708011454621)) (leaf 100615985488007)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 134705544192197)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 467537224469) (leaf 47830836387863)) (leaf 4555181)) (.fork (leaf 1143928535577249675705230868558) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 42951385169)) (leaf 54494462076)) (.fork (.fork (leaf 106115691372719) (leaf 633)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 57285435) (leaf 87421577420827)) (leaf 101717107974313)) (.fork (leaf 70926621089897) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4407687)) (leaf 55401045)) (.fork (.fork (leaf 130307497500845) (leaf 118211393151111)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4276597) (leaf 136904835670185)) (leaf 1158785629363639204299945443412)) (.fork (leaf 137997098901619) (leaf 57730333745223)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4522393)) (leaf 140204578857083)) (.fork (.fork (leaf 137997233119323) (leaf 4587999)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 105015105904783)) (leaf 4227333)) (.fork (leaf 55530505150469) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 137997233119339)) (leaf 132507057627309)) (.fork (.fork (leaf 135805190037703) (leaf 812149115899509319876720754696)) (leaf 55433817))) (.fork (.fork (.fork (leaf 475054334761) (leaf 134702859460661)) (leaf 53332555767885)) (.fork (leaf 128106594902153) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 29139004497941)) (leaf 99509627953173)) (.fork (.fork (leaf 4587981) (leaf 87421711769627)) (leaf 4473223))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53328528744465)) (leaf 137996964552795)) (.fork (leaf 83022322917507) (leaf 138004481400955))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 96216999387271)) (leaf 68726792233005)) (.fork (.fork (leaf 42334217707533) (leaf 18144022454287)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 118209782145159)) (leaf 445254361817)) (.fork (leaf 76425118900227) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 43891023967)) (leaf 57088803)) (.fork (.fork (leaf 4456839) (leaf 4489665)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 34636696870927)) (leaf 4456865)) (.fork (leaf 70926889525345) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 17044242358287)) (leaf 4342093)) (.fork (.fork (leaf 35738356211743) (leaf 130306155323589)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 460020114175) (leaf 26)) (leaf 1084509830362490931464203714614)) (.fork (leaf 127007083520135) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 123709622395033)) (leaf 53778831)) (.fork (.fork (leaf 141304358985951) (leaf 141303419248833)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4358445)) (leaf 4596271)) (.fork (leaf 4211023) (leaf 102814874558491))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 136905775325399)) (leaf 114912724033613)) (.fork (.fork (leaf 130303739125805) (leaf 4440525)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4489633)) (leaf 822024830477183337389646970892)) (.fork (leaf 4489693) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 48934106603545)) (leaf 134702322458677)) (.fork (.fork (leaf 70926889607261) (leaf 585)) (leaf 4211015))) (.fork (.fork (.fork (leaf 450892194535) (leaf 649)) (leaf 136901614280857)) (.fork (leaf 91818818592899) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 50467438656)) (leaf 114912858284177)) (.fork (.fork (leaf 4424177) (leaf 53331750412305)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 57072417)) (leaf 45631544647683)) (.fork (leaf 4456905) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 135805324288227)) (leaf 129208120270947)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 70926889590881)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4424089)) (leaf 452368769771)) (.fork (leaf 55073325) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 96210421899279)) (leaf 135805189939383)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 132506252353737)) (leaf 4538755))) (.fork (.fork (.fork (leaf 55450203) (leaf 4243829)) (leaf 140204578889919)) (.fork (leaf 62127843385361) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4473305)) (leaf 45501833335)) (.fork (leaf 4407767) (leaf 47245819920))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 1049843277800703140339202981928)) (leaf 970605442699177659059233914888)) (.fork (leaf 665) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16544798a5d018a18045498cb699a71034669822a99cb24fc61f8ce499d324fc672c9b70455339e66b8b2b16522c8c6738b291646337c1648bd917ba33943464ce794f22f6c5f182c90d1a1d7c0624ce5964e1d7c13c8ce394ba33863008a9299bf335c1ce80c510061d7c300868d15262f9466ec279164f2bfc58089930a8601fc2744cc199b2335c590859514ba180447980c5196e2a4c13c807f1982150c58e8bdd05913306373859514ba180406288f319812c8666b8cd911e616540628b21164e336e1648bd90d1933663738cd7847233565818b0119aa0bc43e388c706c609e453c807f174a150a66ac4e915fe264c5ce8b9f0a8629e435883630f8d334e2b0885699a32f7c5f38cc69993127c1ce81250fc22ad430e80e513f624b408085ad124e130c5ef8be702d6016432a88711991333e24f8be917c23322666c323191e0d62665c93f0c8626dc42b8cc299932b4c0198673198f1a3458e82c8998b063c27786b90ac2330e2068c31045533063468cb717ca2a4c2a1827900fd32fe13d8054997b285465c4cbb8d5632e63ef8474996f32dc58e8b2505922f6c53c4cb78d1a2f645f182c9163e29e265acc7f190e32ce2478b850fed32c65c38b8d195f123c63e87f6995b32b463f8b89091d32b65ae832299572734654cabb0709329e2bf85b4994b06bc2da4ca38cc616d2650c29f0b69327e3f685b4993b121c2da4c9b950a16d264cc70d0b69325e13085b4992b16d43d781e6992716d422181e6992316d403281e6991f16d450281e6991b16d434c81e6991716d416c81e6991316d441c81e6990f16d426781e6990b16d407a81e6990716d449081e6990316d42db81e698ff16d40f581e698fb16d41e581e698f716d4253883698f316d4064883698ef16d4530883698eb16d4374883698e7184c34b4c71849e1a5a637c79d0d2d31b6217869698d7013434b4c69955a1a5a633c8370e5e16d2632c83706e616d2631c837119a16d2630c8370ace16d262fc96d106d3176117883698b700f441b4c59951220da62bc713106d315645f883698a7154c41b4c51941e20da627c6a3106d313617288369897210441b4c4989b220da623c0fd106d31163be8836988720dc4fc84cc988320dc34784cc987f20dc16584cc987b20dc41484cc987720dc25f84cc987320dc07184cc986f20dc53d84cc986b20dc38184cc986720dc1a484cc986320dc45984cc985f16d410280f0985b16d41ee80f0985716d400980f0985316d457180f0984f20dc41e83c6984b20dc26a83c6984720dc07c83c6984320dc49283c6983f28cc34b4c1d81e21b142da4c1b81e20c1c2da4c1981e221a42da4c1781e213f42da4c1588121a5a609c69700720b5a608c69706a60b5a607c69704be0b5a606c6970f5a0b5a605c3c7014e20da604c3c7148620da603c3c70d9e20da602c3c7062a20da601c46301e1300604280f097ff28840784bfd8d6e03c25fdc77301e12fe61da80f097ef242c0784bf5897203c25f9c0f101b6247a5f8c0f114e6247a5f7c0f10df2247a5f6c0f10682247a5f5c0f11156247a5f4c0f10a76247a5f3c0f102be247a5f2c0f1131e247a5f1c0f10c2a247a5f0c0f104a2247a5efc0f10f3e247a5eec0f10862247a5edc0f1009e247a5ecc0f1155e247a5ebc0f110860f1a5eac0f109b60f1a5e9c0f101fe0f1a5e8c0f112560f1a5e7c75d0d2d2f361cd8696979723c434b4bc9878e164c0784bc7878e07140784bc5878e27840784bc3878e19c40784bc1820e0f1a5dfc937078d2ef610383c697770f7c1e34bb9802a0f1a5dbcae5078d2ed63b783c697670ebc1e34bb192020f1a5d7c3c702b600025d6c3c7131200025d5c3c70c1a00025d4c3c7048e00025d3c3c70f2e00025d2c3c7085600025d1c3c7009200025d0c3c7154a00025cfc3c70e5200025cec3c706de00025cdc06b03cd2e6650381e6972f0b7c0f34b9583ce1e142da4b9383ce16bc2da4b9183ce0b3c2da4b8f83ce20bc2da4b8d83ce131c2da4b8b83ce2a042da4b8983ce1c2c2da4b8783ce0d3c2da4b8583ce22ec2da4b8383ce23242664b8183ce062c2664b7f83ce26cc2664b7d88de0b5a5bdc09305ad2de636082d696ef0c0416b4b7590ca0b5a5b9c4cd09ee079a5b8c4cd023a079a5b7c4cd1296079a5b6c4cd0bb2079a5b5c1d709992da64fb84cc96cf1a2c2664b65858e13325b1c82509992d862668163106d2d7e2668619106d2d762668737106d2d6e2668291106d2d6626687dd106d2d5e0f38155123d2d560f38245123d2d4e56682d696a30b5c0338696969f1a6c16b4b4d85ae0b6c34b4b4b85ae134434b4b4985ae039c34b4b4789420b5a5a2c1cf123d2d0e4f7891e96831a0448f4b3f903e247a59ec4b3123d2cee06b891e967329bc48f4b378dea247a59acaa7123d2cce48f87d701e12cc648f809101e12cbe48f8a2b01e12cb635f891e9657247c08c80f09653247c2eb80f0964f247c1f880f0964b247c01080f09647247c56080f09643247c1c680f0963f247c47180f0963b247c2c280f09637247c29f80009633247c4c88000962f0b5c1ad8696962b060416b4b13934e0b5a588c63105ad2c3e13782d6961b1ef416b4b0b88a20b5a584c0010d52247a583c01d00012c1600085f1078d2c0e0008441078d2c060008063078d2bfe0008a03078d) (ReplayFast.packedGroup 6 0x26942fb82e317462ea45d68b271bc6106c54981870c02149c52e88030ebe385c6718cbf162a2d4c2a58b7316da34145a74e179506152c67686e10fb6254c1ca8b8905922f643468e1717f638645e78df51c362dcc5b68b0f0dd620fc69a8d05169d386e19986fe9beb17ec6fa8cb90946212c15e86d31b2e1bac531883f007634d44ab861b086e34b47044e198fb633b43708953072a1ed470c895319da1b841ca87b5161e0ccc37f4e1986661bfc70289c914c600ea70bc8271506152c70b8d35107e032c6fb4e179c2e2c4c58585fb0dfe32e442580cb107e24e46958e009c2f34145b98b6d169d384e120852d104e384c01d4e1593da07ea709ccf7162a2d4c5978a6701020922708cb7116da1f3426b827e9c1f0f0457e4cbf96a62474541854b02e22dcc5b687b518e632fc7078b530a962dcc5b68b0d1a0a2d3a707c2410dfd32fe4138cbf161a34145a74cbf8bf632e437f8bcd10962d4c6128c211b2e054c296883f007634ac6f9861b00aa32fc4be80ad1b8e13d44428a5f016629b430383671b7a085402d83ba9c1b21f452f4df396de2db46d6834d0e1200ec4428861021538267048df29c170bb44054e099b0a02ca703c9c914c600ea702c9731972212c0a187ab033d380e1f5847a9c03255c30d4dff8bf632e26fec9ed079937ee52f887d15e937e62cf85bc9bef342c5a58cf904ba1eac37f85c7149a2cfc4684df5984a30843da8c73047537ce6bf8dc710c2259463588849be3212c65c4def90fa089a6f6c22710fa16c26f5c80b04cd37a637b8de7878200326f2cafd07822bba6f1cbad160629e2676cddb089e00fc3dd892d0b5a130c0b580590caa10441718ba317522eb45d78b2703b209e41868ceb073a140c3f08ab50c3a03944fd8101124e2f7c5f38ce30592200c6768601164a2a4c53c4ce3963a2c7c3468a790ebe338a6f0ca5d0c01376e6ec84790e76096453e869103fa27ec072861d156a1f8409285bf124e2f7c5f38beb17de377c1648cd1163e37243af8a790a0629740ec86011742376a6efc125073a335c40185950ebe1804281868d03b22c945d08ddd94f2376e5938cd9952609e26ecc5e51bb225640e38cd89bb333ac0ec82791baf2e845d38b26999b33346eb8837049a13326ebcdd70b6a14e40f34dd7899a1b0c0f34ccd999a375c266830303cd375e2da88a703cd333641b8611099933166628ccd195a12ac1218cc51baa372c6eb4ccd96ba2e4c6664dd7846202e447589530fb62ac445689f516b22e245c983591906123c32f850d15b229942118ccb0b4a1bec219864f09f61d4c3fd814105c630dc61f840d045626dc0874dd5971e2e4c3fb8c8b06b132b63b3850d16ba2e3c6578317080e32b4191865f190e37426e9c48f064632a418b84069ba3372c3fb4cc5846202e447589530fb62ac453a85a516b233141db84bb0866193c27d87530ff605041718c37187e334a6e7c50d0cbe123a6e6cb1f163a2fa45f68bf117e61a3453c8b27124e09e4549860114ba1d7c092830d0fc2076455a8baf0c3a0b8c07285f713f61eec0804dcb95761d1a654cca9035932ae65580a89b9323cc66c4cd7818a335a66ac97b19a932e61498cb89b8f027c51b4dc58d8e0c226e1c86b09fd370609089549b7f178410e4dbd87fe00ba6ddcacb0eb136e61cc88ee9b6f16440e04db593be19ba6d9c2ab0ffd36c624d80c09b5f295c3714dad8656223a6d5c521028d36a620980409b4f2a3c38b4da586ba23026d1c559030536864d486329b3f09cc3e14d9d88ae01ea6cdc103126536662e182029b2f0f6c0074d9595be1daa6c9c3a911f536464f4867a9b1f0adc40b4cbd8b2e32f26c6c1c91979362e4f28cbc9b1319d465e4d87856632f26c2c80d1979360e39c862a9b031ce42244d7f997a11cc34b4d7d997a026c34b4c1f983e32f26bdc5df197935e610c8cbc9aef0ff465e4d75805632f26b9cac7197935c63aa8cbc9adf0e5c65e4d6d91da32f26b5c58f197935a60df8cbc9acf0bac65e4cbb997a211c65d4d65997a137c65d4d63997a24bc65d4d61997a07fc65d4d5f997a0f5c65d4d5d997a2b6c65d4d5b997a1da465d4d59997a0e9465d4d57997a166c65d4d55997a1fa434b4d53997a120434b4d518e7201ca6a7ca11197935363528cbc9a970b9c65e4d498e722b426a3c73912f1351639c85fe9a871ce420c4d418e7214d41e34d3f8f2232ea69eca97197534ee38e8cba9a730d9465d4d37997600c416b4b5396a632ea69accbb0eb60b5a699ca59197534c63728cba9a5f0cb465d4d2d912232ea695c523197534a60a48cba9a4f25d465d4d258bfa32ea691c2371975348620a8cba9a3f32f43b68cba9a3b32f41d58cba9a3723f465d4d199976167465e4d17997627ac65e4d15997619f465e4d1399760ae465e4d119976206465e4d0f997a12bc65d4d0d9976034c65e4d0b997629ac65e4d0999762a8465e4d0799760ab416b4d059976201416b4b47968e32ea681ccbb058a32f2680c4bd197533fe06f8cba99fb29dc65d4cfb8dfa32ea67cc345197533de4578cba99eb1ce41074cf394ae1b8c0754cf18dc2162c2ee87db0516254c0bd88eb130e124c0374cef9992052a604cc0518123052657cca915760a743a381ad17122e3c6574cbf90c232ec5a98cbe99db2eb45d18cdf160629e2675ccd919ae)) (q (ReplayFast.packedGroup 6 0x2eac5818a791526180452e875f073a200c6ec82971bb609b467686e10b16047c1ca84931972212c717803b1c6a2ac43ed895311d633b424986e1072a162c08f8ddb01722ebc17185f704da1eec6ec8c85124e04044fd80e50c3a2ad414b87e1024a38bc01d8cb910962e845d38b2704f22eac5818a791526180452e875f073a200c541854b046a388401d8ba1174e2c9c55887db12a623ac05c8baf05c617dc3dd8c85124e04044fd80e50c3a2ad43f08125073a09e45d58b0314f22a4c30088031bb20a5c6ed826d19da124c5b98b6d1c26365c5d08ba7164e09e45d58b0314f22a4c3008a5d0ebe2f643468bcf165e36b42728c73180e30145d78d7f16e22d8460482230be6143c19e8a6d13da27c43c48607100e180c4108e31110a0dfc037880f107e3824711883e9c1334d44ab83bb0c36347448d832f0b65384e1648b53161a34145a74e219c422dcc5b68b53161a34145a74e2185922f643468e21028636443d584eb0ca13886407883e9c6b1ed45878e351b5a069c094888504ce31ac5d38d7f1c62181c53684030be630245fc8d489c4f2e845d38b2715621f6c4a988eb01722ebc17185f70f7633240a58c85124e04044fd80e50c3a2ad43f08125196e061c37f8e2715622a0c31185fb12e63884642892715621f6c4a988eb01722ebc17185f70f7604044fd80e50c3a2ad43f08125073a2e845d38b2704f22eac5818a7915261804401852d19c612a41644e218076321449387db12a623ac05c8baf05c617dc3dd810113f6039430e8ab50fc204941ce8ba1174e2c9c13c8bab19922c0c53c8a930c02200c2938e2117b2384c1644e2198e635fc5e68c85124e1f6c4a988eb01722ebc17185f70f7604044fd80e51812088c19e88230c3a2ad43f0812517422e9c5938279175633245818a791526180452e875f0a4e376c1368b890d1a2fd4065845918e635fc5e68c0902620af4369883f05e6388427a8e089c4334d402a8d2b0666209a713ccb915621f6c4a988eb01722ebc17185f70f762e845d38b2704f22eac6428927020227ec072861d156a1f8409284cb1506152c311884b1c4e338c7108bab17422e9c5938279190a249c47580b9175e0b8c2fb87bb020227ec072861d156a1f840928ce319922c0c53c8a930a4e376423c873b04b229f40ef8ddb04da302c6038d7f19da1b841ca8e291c3e2f346048223067a02f40a98b53107e09ec5fe8c010482209c695861b00aa100427a81f5046602cc52a888c9c3f33b4370839516a62cbc642892711d602e45d782e30bee1eec08089fb01ca187455a87e1024a2dcc5b687b5162a299c5a78d17049209ec70f4e218a5a00ea713c9531096321449388eb01722ebc17185f70f7604044fd80e50c3a2ad43f08a831c4e2eac5d381531c41385e0ec854b190a249c3ed895311d602e46ed8b7316da385c13c8cbf05c617dc3dd826d020227ec072861d156a1f842818cc1164213a457f8d051c3a321449387db12a623ac05c8279197e0b8c2fb87bb020227ec072861d156a1f842818d050b2a335c5908ddb04da152c5b98b6d1c7a2c545a9854b16e62db46828b4e9c7b0b245ee854316261ac431d8e3d0b2a335c1648d91162637245ec868d1a0a152c5b98b6d169e34d441f86eb1c3138f637f80cb107e34d45a74e1d932617ec5ce8cb90a86212c358863b1c3a2d4c5888b4e9c77054c0658cc69c732c4c68286390f8a01bc41385ab19f233d270ac3c91c2a077271bce0f130138d65878d9109961eac5b88b6d04fe38d43468bd905922cd41464e359b221eac0a1819e9c6702f41f583c29c6337044dc8685153138be65c884b17422e9c593827917562c0c53c8a930c0229743af839d10062a0c3d58d7f1c5a1ed46398e2f1b5a28fc3a088d704ce221403786851c62152c5b98b6d16a62c346828b4e9c630b245e78c090be629b43038a990086064c2ed883f1c460eea717cd911c5e212c6c88bd90d1a050c42886509c5f0b2458687c9051938b665c884b1b22132c3d58b7116da08d44e48b0f04fe299c1648bd90d1a050c42889c29c5735dc48d4e2996e22db46398c6b0f6a221458a8a670cb209fa713cc85124e254c47580b9175e0b8c2fb87bb020227ec072861d156a1f84092839d17422e9c593827917562c0c53c8a930c02200c1648ddb04da20fc7118bd91bb23214493895311d602e45d782e30bee1eec08089fb01ca187455a82970776376c136883f0fc204943008a5d0ebe1a344ab8e2718d6221471284a90075389e5e58d35180e30146bf8c090be629b43c484a900760bcc30d84371a3a34b443085b3016608544424e259a6a0bcc43084369c4734d41ce8ba1174e2c9c13c8bab1a522c0c53c8a930c022974401875f05922f6434689571b2e186a65bc39d0e36106c3008a5d10061d7c65b4e218196377c1644e1f9bb623ac05c8baf05c617dc136883f17422e9c59382791756054c6714e018cba246a70ecdc90b2a335c1648bd90d1a341452e8cd51506152c5b98b6d1c3a365c0658333107e209c69a8d2b1c01387637f8b0b169e34d470c86eb107d386e38481dc9beb25cc65c4e198b2a297466a8df79bee209a65fcba317522c9a70bc62f190a249c42285ad098605ac02c8655061a0e7424f814b0fb633b43708953072a23ac05c8ceb0a061f844e28ab50c3a03944fd81010f76) (ReplayFast.packedGroup 6 0x3c461f580bc9e1f101c14e83169e1b261c7434ec596da2dc47678ec50abd334e5ac8cd29e172e7c5d68edd1bb93b262868ec908453c2628684830cbe23746594f078fb6047a782c231134a09b46ee85f717460b8a665cccb0b493c0e49f85a49e03392c2864df18bf637c277fcc6318ce1912770c05d1dc1395634f8e549dfb36c457c4efb95b2033277cc59f03e13b866a986850bb63b840214ef799ca169277acdc30fcd3bce327886704cd3bc649388450b593bbe059848f19521b4272fc42314ca2b6472f4eed880a015a72acd870ea23952775c64f09f61d4c153806f01722b143da88eb12a62704743817b0bea0b8425880c71dc53ba618f804a9dcf14343fb8ee591ba120a65ac579053a0c5c3b384070a1a0c8c241865f11ba32d2771c52918260532731c5bf1cc539860ef8e609d2f3a5c00d4dd9852e376274ace950d7132b66568560998b32b46624ee19c6e0b4a76fc2310c5e33445818cd50a4e387c3dd85f705c62eb470e8cbe9d833b044b04cd994ca2b641914e07846218bc7038e830f7618042fb82e3197e33646f14ecb9d962aa276ec2e31db717dc3dd4ed998ea31e41ab4cdb9afe31cc6c6896519b60c6476bc3c10be93b564678ed38a56000a768ce63174e2e845938279175607f42df89fb124e03945f3861d19c62ad43f081249d9f2db45b98b4e9d9b25a40254ecb896a395c4ff4ec995b22992669ccad187231046694ec791d6124a762c99f146a107a761c56910cd3b063fb8ebf91ba1faa75ec0d91d77059c1e44eb99a9a32f404b83571516309e6d78c269c0f376449685ad0986381a75bc4e30ca608d275ac3c10ded32c62bc84830cbe23746584eb395360a041154e559aaa3952758c3c1145135265e18d489d5f20444424ead82162212755c305111200a43354ea9861a1d7a745c7531d1538866ec892d0b5a130c0b580591c3e335471088269b9b0af45384e7197da39c46e68ea79742076268bcd1713f53a966bf89649c4338ac71083ba9c57354c7154ea3928e10e4750c3eb05fd3a7e186816b00b2195274ec16b00b2271274dcdb302653a6653a8ab09d2f0bdc74accad031d3a4e293882699a313741df882d116a10ec0d18a3b15a63342743c0b911d63a1c4a94e918ea61fea668c49f0ce60e74019830d19a23a0674086549d1f193c27d4e8d9ca21bda674cce9121a00ea745c2a700dd32ae2038cab01653a264f688969d0f193c4e084fb02f61d4c74282a705c201ba742ca8719761c3a741ca5d0b2a140c26e83bf105a22d421d856f061a0e743af89c510063344740c059124e05ac42285ad098539fe261816b00b139f61f581909c0f05ac14b80591c0d309e5eb8c27185a31e40f64e7b821e27d273ccb1d17d22fcc34689271b9204042818e7793f639d63f080e50c3a2ad2739c8570b4932b61218cad095539c658e8be917e61a3472e89269cab01c45548e550f6d39be2118cad102139b663183e29cd7043c734c423136d399e6e084ec9ccb01d41ea8e638d22398653e82590e7611e46ec4e5f999a2d741914e5d9b92140c3f08ab50c3a03944fd81010f7608c42fb862f108a16b4261816b00b21954186875f14ba18045818a79152609e465f82e29cb705ec03789c1092639664a988ea9caf167c0f44e5590fa0cfa729c437107d37ee5e68c2f185237ea728c3c11301393e29581509c372f3470d4dfb8e12180c6fd81dc9c9b354c0f14e4b990a323424787f71b96197a724c7bf02ce04da723cc19051e391649381f5108a24526eecb0315fe387c300899309d2330428187e1156a187407289fb0202249c5f58bef1bb9390e5ca84449c83355461c8c3707721ddc19e8a6d114217cc6a08bc3178e305266fccd719be1d7c53c8be30d1938fe2d98bb505a538f65858d9106fe2ce60cf8b390519387666c8a789c4f2f340ee82b50a92389a70fc92d0b5a130c0b580590caa0c341ce8a5d100616543af850319a238a63f08927156a040430e89fb01c9388e69a8d970666186c69588269c132c0457f892d0b5a130c0b580590caa0c347048b0316020e745ef8be717d62fbc53c85430d62301431d4e09924e04044fd80e50c3a2ad43f08503198233ac274863b132638c63588c09973a150a602ca9319c6301e30088030591384e2ca8dc919ae3342710c2971c0f271455a85030c3a16546e480e519ae27ec6688d178202249a71ac86f04ee19745e68d5507221c2470a81e29c4f209c713806e9bcf379c57e4e1796ba33341918caf171e2e2465684ab04863314532881115b2143436884830cbe123c63e87f71c2e2372717cd351a0a2dcc5b68b0b169d336e6d882e1130e35340bb4e198b2a335c6e48b531c32336a713ccf9162634142d58cf49c2f2ac470b87ab190a249c55887db12a623ac05c8ddb17422e9c5d58baf164e0b8c13c85f70f7609b4664810113f6039430e8ab50fc204945818a791526149c7138d911c5e17ec4b98b0f1c6a2c3c5d08ba7164e09e45d58a791526180452e875f073a200c2a5862316e62db410489c90076345c4e4803b161e2f643468e07104e203c2e38d9115061eac41f8d351a56186c5a188d09a2f0b245a98ce3113220fc22e8b4f1a2e092271acd97051938be6c88c85124e2ac43ed895311d602e45d782e30bee1eec08089fb01ca187455a87e1024a2e845d38b2704f2))) (q (q (ReplayFast.packedGroup 6 0x1d4c27d864f08661bec66985a4996b32c465a4e1f8f9610d272ec231134a37740ec8baf1da20b8c785c5f704d9378e5af8d9b1a0a2adc0b68a4512821de467a8d19122139e61ce8be917c22974401875f198d32ce422830d0b5a39fe73f86549b97369c5548bb70c1d2dde5bb83ef0215392e5d18ddd03b13b467688e4a9a87030c37b860f04960cbc1b08d43077533865f68be917c20e7467182c91606200c6708a7899530a746548dcb196537566c8814310a2234273bc1011ced392e0fe8e6313f6249c0728bdf0c3a0b2455a87e119bd376e6ed8e4b124e375455887db12a623ac05c8e791bc630dc61c82e303b217dc7858f050f7639740808e1f13f6335470480e50c3a2ad43f08cdf0a0638bc662862f1c96249c68288450b5a130c0b580590caa2d4c7388b1119da15e42a58ece9c5f0b245f08ced0af2152c5418e2f17b21a3471d883f1a6a3cc42fd8cb91c46212a717c6ff1c5e386441f4e799baa2ac43ed895311d602e47258927187e310417181d90bee1eec08089fb01ca187455a87e119be39e462081d91c96249c61f82e31baa2ac43ed895311d602e42fb87bb020227ec072861d156a1f842818cdf1c12387c66a8f0b1cba376c78285790a962a0c70b8d0516a62c447674e178592385c5ec868d1cd234d479885fb1972388c4254e699c7620fa70bc6ff1c5e386441f4e7999da2f8473c82c899db375467686e10b16177404c8731172632b442b8359068627d4486810f1c2e39a2713c52b07a5378e725892719da1b842c585dd01321cc46668ddb17262d8465688571bc60b8c6ea8ab10fb6254c47580b9092617dc3dd826d020227ec072861d156a1f8466f8e2717b22f6c5f08359068627d4486810f136e108c7378e170af201842a58a83123a38e45ed8bdd05c6254c47580b90bee1eec664814b124e04044fd80e50c3a2ad43f08125196e2c0c53c8cdf1bb609b45d08b2704f2061c54986010a4e29743af8a830a9637dc5ec868d1be63cc469a8e3b107d37ce2fd8cb91c46212a6fbc6ff1c5e20fc37f8b0b0a9634145ec868d1d9e1bac6fb4e3983b231146ee8e5d0a06387c579868d19aa382419e877f1c721bfc7178e19107d389e662862f1c96249c42285ad098605ac02c865519da1b842c585dd01321cc45c98cad10ae16941648e7106b229d41a189f5121a043c4db84231c2e15e42a58b1116a634147674e198dfe2c2c2a58d051d9e1bac70c4e39979636444378e23109632e42fd89731c7207747138df3107d37565ae8ccd06462e4c5c48cad10ae16944568a7513ea0d646ea810f1906372c4db848f0cbe3b2266fccd70b2a049428181d917422e9c5d58b031bbe2cc466f4e2d918a38aa79ec4c91ac227f2738cb5d199a0c8c5c78b891906322c24787f71b96197c2868ad914ca108c4db810f13ea22b455887db12a623ac05c8e709bc733143178e4b124e21142d684c302d6016432a8bad175e32fc0ec8279061a0e746f18a930c02200c79e8be117d2338c1644f3d975e0764662862f1c96249c42285ad098605ac02c8655061a32fc13c8de31526180452e875f073a200c6688527029632dc0c38ceb0a0627145d18ddd134a33b4370858b0bba02643988b5d199a0c8c6578b93171e32b442b85a506b229d41a18ab113ea24343ed810f023e26dc2118e6f14ca385c56c85791b961b442a58a830fee3cf45ec868d1c5a38145d781d9124e21142d684c302d6016432a830d197e09e46f18a930c0229743af8bd90d1a33442938e531e6e34d47998957109632e479885fa9e6f0ccc4134e53975e076449388450b5a130c0b580590caa0c3465f82791bc62a4c3008a5d0ebe0e744018e3b107d381670286ff106a1eac729814316e22dbc6d68f3710a22cf401d88d51bd53cde6d681430ca1394e37f8143179e35f448e8a830a961eac6128c211ca608d432984e29ca7394c7178f369ca700ec4288e5314da297c4be8c6d110a1d043284e5390a22dbc5b687770c0e394c41f856d1e7222143a084ed1d5a0e3c6e380b31aea16a2702c84b1972152c37f85fb1c0a152c79886eb1bed3816717883e9c5b2f643468a8302e233b44a988eb09261b841ca858b023e309461189730f6a38b44b98cb910962f64711868c9c5b1bfc7168b0f007638146d68299034e04a4037888504ce0b045138977061e11ec19e823f0e4236f42ed83f9077602cc5a38d31156d3cf62a58cbf04f2378c5498601073a200c1648b531a0a2c447674f339b4234d47994d43968e209c6a18d2f19f2369c55b8dbd0c1e36d479dc8810d3a04e2705cb7116de36ac7054f399b8231b4160808d1531394e69a8da112ae389472988851b8e31b41608a989e6f203c41f4f359b8231b41608a271531388e065883f12ae388a799c9391a56186a798cd0516263b3a735cd95027137d64258df49c9733b4370858b0bba02643988b5d199a0c8c5c98b8f17122fcc72583590a1a0d0c56c89f514ca39aa661cb5919853cbe2a58ece9e5b269441f4f2b853a1b42794c1bb11b627fa793c22b195a215a792c33d15e63112791cd93110d3c860d18a3a9e3f368460f84050b513c761e089189e3710d43e583469ca3394448c4f199c9e001a78bc5031b921a32724ce491acd3c56012869f15513b360dd8ecc9dd306ec7744e9d89863a741dd4f13908a1d4c31787fb0281) (ReplayFast.packedGroup 6 0x33e47a48f4b1e76237c17e885d1d563d3c67c825d1e7636d47a38cc91e7233ac6608343121a05c412e8d051c0e3a4c3ba4e0794ea2ac43ed895311d60e5405c84930f6a381c76f806f179a18e438c85251bba0eec3dd85f7156e0b8c6108c25184633947938d431cde14641e08885018e3b6a664cc4103b13d1e7a38cc90f7631040ec8cd1017223ac4a987db156229d4749877499a308c45d685f70c5e32fc668814b1c5d3d3e74983590eea2fc473b86fb0f7610cc7a78c410c9e076427d8753054e01bc7828c0917e6398c1df882d116a10ec0d18a3b199e052c31d8e691e260b8a782cf470c722c9c13c8f131e093aae6048eab1e86384c5418dff10963d3467c825d1e7636d4581803b1cba3d1c31d8c4103b232dc5f68bf1185230ac6168bf319ce29e47318a93077e18044168e79116a0c3421d86550346016451d816b199e130c0a585ad1cd238bc42282e3164e18bc2ab8bb7176605047a2883f0ff601bc3a983fb09f61ed432789970c2e3bb47518550996f33e412e8f3b1b6a2a0c6ff884b1e9a39747a3803b199231040ec87bb165205c45818359196e052c6688cc50c5d32de73482e30bee02e4662862f134a20fc65b8e091812076431d8b03173e29e4549860119921eec17185f7017223ac4a987db156229d42d28e5f163a32a460481d90c762c0c5cf8a79152618047418bb5176233243dd82e30bee02e447589530fb62c8428187e1156a18740728d051aea1c9474983b7097610cc3d0864f0aa213ec3a982a700de265c2ae83bb1c0a391c55b8f1f1b7a0f340038aef02ce14ac1e080d906d607e448c8dcb1dfe3cf434f8c770a123112654c0b30da232a442285ad098605ac02c8655061a0e74401880f059138263da8ac509f6193c21984bb1d260eda76dcc6d12f93c4e6738ce1061a3a4c32a87751e2532de65b830d0caa01640b584c30b5a21144938bef17d638bc5934cc999923b6c704814b03b238bc6eb4e5d807639740e5883e9e9f339c11885f70c5e2ebc171884503b237cc2d6860109863a7c73c4f3f95de3a9e1e087fc9cbb3b445948e5d1d4e0a9c3a984fb0c9e10cc7a289a51cee3cfc1ac4ea780de18e47538cc513493a9e6ee8ea69e8b3d144ec81411e093d364ab8f32998715444a987a10fb5397e49f8e5f0c8626dc42b8cc29e973414589800919e93d26084811302713d1e12e8cf90dfe171c5268b3f0f561bfc58588d0996336ac0934c098d620bc45808c0919613c8641688b508763c82654cca9124d3d160148f43860a06747a0c2531c27037474983b69cc7399435389269da33b440ec81fd13f6039430e8ab50fc2398c2818e129e7f3a4c756c3b7097539de6738e7719b9339e5f989269c970da40438e4b0b9a339c2328cc29ca7394c05186c9034610ec45a882d077e13743178cd303b13ce63988deb81322cf62ee8f378b1633ae3708cc19982113c7688cea9ca7234c3d38707059a2bdc1748e659d5605fa673c3e51c971a2472581610e6202642ee858b0dc233ac5d08cc1089e07f44fd80e50c3a2ad43f0812519cd392e0b08731013217742c586e11982113c0fe89fb01ca187455a87e119ba0d640b08731013217742c586e1007e1eec7258e65065206f410b8a310a7a0dda732ca8d1cc933ae0ec8cc1089e07f44fd80e50c3a2ad43f0850319d609e465f8e131cc610442274cc1807e1eec2088e4a975b3b6c3dd85f7175a0b8a718ce31173e330276dce31173e3772718cbab03b1392e72582e2996b1d9c65a850c9c27384c4934cbf997e0b8a590cb211c612ea65d48edb1ca52ea65d482e2974f2e9c5ce8cc19962140c6604e53974e2e746ee4ba7974e0762654cc8d190a32a25d7cbaf05c5392e5d78e4a9d573c1474983b701ba094c0ce8eaa995f32bc18b8407199a2d741914f05987e0b8a753cc4103b1397672e8f051d4d38166cd8b4713c6348c30f4ec99b8a0b426f9ccbf04f22eb45498b0314f12e8e5d18cb119822ebc28181d8998f21444e4802c986f36ac2f44c3f987e30dc6ed4e9389de3a546568cc299c71a9c1df4cd799ae0b226efcbc5178e1912793cc37187e3c9c2064e1996be34146888e189b9334d409182569c432e8c17185f70f7636545d081d91c0e38844d683ba99bf049466f8dc9073a127c5d08ba71756377c5d38ba1164e09e45d58b1f14f22a4c1ce8ce3093e18247494ddf964e2c0c53c82c904f22a4c3758e929b93076428185951b9229743468cd5163a209c37582c899bb04945f88cdd174207645f88bed17d22f842818ddf1b92331a66ecce119b937de110868c9cc304047304e39979a31b438481dd06ce3a240fd4c05965e092265bc39d093e052c65b8cb105e218ec0c38b27174a2f745f28c0514f139a65d68e2f197d3c4e37d8059086605ac32784c309f63c4c2d64e17952618ea70cc9111a1e07cc67a857b05f1388e52287b1169d38c66608ceb196218ec7184cb98c42151a798c5470c4222c261ccd9d0c6931066208c391bb72d642068ddb045538ee4568ab09d9f1f6c4a94ced968e096a655ccab0645396605c87db1cb132ce37d84330c9e13ec3a987fb191a322c58282e3028207643178ddd0f7617dc05c88eb12a61f6c5588a7506b2339c65989269ce3145468786da9c5b366c7164e2f830e2c0c20d8a78996313a457f899299a72ebc17181410ff6)) (q (ReplayFast.packedGroup 6 0x30846c04f759a3e18840a78f74a127347c314897f1ee9424668f86051ee93b7e5af816713463b7a847cb5f0a5618b476f508d96be0f041358edea1172d7c43e87b71dbd42265af844d1dbd421e5af817d1dbd399649381f51cca1a9c3c04e61924e39840fa4ce3924e39946714dd987763764072861c9d530764754868c9e2f3c5c0ec4f219e420762842c1d9061a0e72841c1d90a061652840c1f5125a245283fc2c9104e19cc2934cd58592209c4018cd49c970b24339814a9d7f0c8c24780b30fee3afc725812f0b31392e44d8e4a9df70c8c77d8884a0fb0c8c4428e4b07461bb2787cf0f06453c2e19183a306693a56206803b10ae2432756c40d06b23a547564f37881a00ec74a87749ce739cc2064e7b9cf610326f5c3590aa237ac53a80509d2f0d6401d8e9709753d061ac84ef1d593a6674c83589e733ce41a183589d8705ec1338f411d852cf659e828b02f53c1e1338f071e6d3b46171883f1e163b42748c2e31d22050283dc68d024a1d7a729c0330d1937de7298df69d833b042474ee581661fdc77288789e573cac0594e139c26185c2a850798f42154283bc7b5158a02e2675cceb072a1ed2763c06f1d8e330283ac9b7045532b6656822aa0e700ec2778774a0e300ec49f890ca0df221447c80cc969f1f2c3138b4e99eb1f2c2788cf4a0db1f2c225506b8f962aaa834c7cb116d419e310811119e94196310872ca0c7188415150618c42099264bc167117a325a60ac1670a1e305282fc16715f541760b3866ca0b7059c3914c458a5607e462250598a5604c460a4b058a56286c5824d418a5620746a050578a56043282ac52b1209414e295836aa0a314ac251504f87820c9409f504d87820f446224d67878201dc6b3504b87821abc5825049878203546a0504787820e02822c3c111fd410e1e0883aa0830f04061503f81c205d45a7503d81c206d281dca35133e2d3a81cca3507e540de51a827ca06b28d43805033946a0d2a818c5bb04e2359a817c5bb10f630525fac5bb0b462fd2816c5bb08b62c12815c5bb039a3502814c5bb10ed409e2dd89dca04b16ec54e502387d6189464b502187d6146c09f501f87d6213c582501d87d615da80dc3eb041540661f581c2a02f0fac07b501587d627c2809c3eb0e9540461f58540a01f0fac2484e6f8db20ec47374b2d8db20a14596500d8db200d2805c6d9148d402636c839ea00f1b6436f50058db2111a801c6d90b19400636c88309fff1b642ad4ffd8db21b2a68dc6290022346a602c629131630127fdc629128233d27fcc62915b93fde314871e9feb18a45064ff3904e127c2934ff1904e297466a4e1794f21bfc20d8186981329e437f8e1718113fbe43e899d192d3fb643e800b18893fae43e8a131acd3fa643e85f318293f9e43e82c317e93f9643e86f31a813f8e43e88c29fc321f42694fdf90fa07427eec87d0e21390e3c58e429fb72b8468d4fd986a2346a7ebc263169d3f562a58b4e9fa72b9c7374fd1802e39ba7e7c3e11cdd3f364cd8e6e9f9705746024fc98a6e30127e3c8a318093f163118c049f8726f45964fc1832e2cb27dfc85919e93ef62e78cf49f77018467a4fb982e6325a7dbc355192d3ed62a68c969f6702d409f4fb1925231127d7c4531acd3eb64b18c149f5707545fa4fa98d0e2fd27d3c9f317e93e9603e8b049f470bbc5824fa18cfe35027cfca9b0f9d3e7610689f49f3723ac05c4f9989ba0efa7cbc92d0b593e56092839c9bc7127c0a54dd9956a3762724cdb11c9205da70cce191bc53b866cd8ee0998f36ec6634ecd9b4e3b3278acda71e2939566d38b5f18e2395279dcd951e752ce66c88b3896ef37045bb4f939b6a206a7c8cdc115313e3e6e087209f1b37042104dab9b5614127c5cdab10e53e266d5895a9f0f36545264f859b6a0aea7c1cd970ec93e065a8898c9eff36740a24f7d9b2223427bdcd9d12e13de66ce85f89eef37142b94f7596fe08f27b9cdb10a9d3dc66e288329edf36c40bb4f6d9b620d5a7b5cd95012d3da66d989469ecf36cc1f64f659b6604527b1cda708593d866d38aa89ebf369c1254f5d9b4e012a7adcda70c1d2c1658284e69817302c0674f599b7a239a7abcdc50d293d566e280ec9ea7365c56b4f519b2e23da590cd9707413a0e6dd8ac89953365409c4e5f9b2a0c72704cdbb043533166e2873e9d47369c5174eed9b4e0a227a2cd1f11e939e66d584a4996f37040854e5d9b8217226ffcdc708493d0e6e380449e27371c4c24e699b761d5a667cdbb0059398e6d686929e0b36441464e2f9b82214a668cb5f12213b6e6c889c29cdf2cc44814d439b2215aa793cd910ca133966c8819e9bbb36ac1584edf9aaa01c2749cda70f31381e6e08042999336440ee4f47985236dc4d54d37985636e44004dc99b423722602cb53180933b66cd8cec9c57366c7154ed99b623b62742cdb11d093cf66e28f3c9aa32f446a84cf59a0a33d2721cd371c8539c66ca8e709e9f370449d4eab9d563d3c07883710b693d3e7a781e708e216d27a7c91f07ea03c2755ceab1e9e247c01180f09e9f079c3ec85b49d5703c439585b49d3f37041b34ce182f627044a94cbf8a56195a5d7cd9d1119339e6ce851e9cef39dc3dd8ce7046217dc3178baf197e211413c85ad19c2130c74f81d89c03354c6cd82771c013d2e594825d00c2) (ReplayFast.packedGroup 6 0x24740b88e67054242e28e2cf0f08d615948bc51c3a14227447be51c1961e0a6478251bfa14234347ea51bd9c0a3a728ddc1431ef946e66c98f78a36f36b477151b58a9233228d9c08d03260db48bd4e599f32338c3178bf31cb146c669590aaa35f3c7c7a951ad98da44fa8d5ccff102a3f128d4c52f1df946563d5825d2329469e77985071d15469667b9174a3470b047c651a19df242728cfd09d1bca45528ced09523373af4749519999f2465e589915aa32b3c9c59f8e70a3273e3c71b9154a2ff2a0c586917f215546466db85c51f8a33fc670518f82a6334a8c6c0a119913b865488ee0a317343c7dd51899ed632ec7aa505ba0b6271a8c3c58307de252487551858f3632da8c1ccf7162a3f128c0cb7d1c8545fe6878fc4a2f345e46e9517d9d522c74889517b9dde3cac8bccb851ba1394e569907f1fe62c7472951779e2642728bacb1514ce3f128b9c957215145c66e88dcea2df3a84205516d9b9a3d6a8b5cb790f36399a8b4cb391e4e2c3c0a18df09cb33a6472c8230a2cf2c0c70b5165801243928b1d0851de239fa8b0ccad1ce5457e176879b1cf145760a18edaa2b716ac7dd4c0b9a12302a8accf8722af418c45851558536360a8a9cc7100da423a8a8cd2f2175453e5f28be31fc945366bc8d82a29715b484e4d4197ba2f6c6a051499396360a8a3cb2316523aa466b51458802428a718cb9316b232b46188eac974f2fa45f3902297472e8c5d38e311fc9436e7aa8e511d3d450e7ca9143174a37847f9907b143a436a8a1d0831e2e3fc45ec8a1d19ad45063428e06a27f1a147c8513d84ee26b47f98c08a2773b1c76786fb1d3210cc73b8e8f1d1544e65858aeb167144de68b90811832306c8828715175d44d65ef8be722673aa466b51318b8a265c1708f5f1d0a220c6134e5ba1063c5c5ec8cd69983330400485ab1cb533c66788cc0a2333b747689119174a44c468b8e74a263420c6f88b0b226237c45858d051a6a117489987a3206a42a409a8b6d207544ce22e8df11616341469a8f7d13a221fc854834716da2d3a898ccd717b23c5c2758957028642a41a38e1f1ef9438e84290e2a25f34a4852512da23638aa895cec11e1544a67678f0702763b1a893d0a5224b1fbc7be51239c3e3df2890cb6d16e6388a88fcd2b1951447671085552237407c1e151199bc2345c73a8c412105445e7be87ef222b34a48525113a10a301a888cb791fa9443e7478f9b20ee443c8728ce0a21f3a3c7cd90770012338287dd08521f544366bc8e3ea2172f9c884cbdf220f3c5c8418b1d19ad44167cb8e7f210a2f9c5ef90fb99aa43ec7f85103991a306c60c8d7b0de23d7418f8bc111062efc7b58baf19763bd47b851019af23802725cde315a6394c58e8e4aa1ff2c0c60450fd9f2e39fc8428be717be378460390fb963a3aa287ccc8d190a2e2487c8dcf171e374287ccf9f19222d7477d4f399c763ce47678f9b1ced43de4b58cd0a1eb3e5c6f08dd91d3a345c7ca8bdf17ce301c58e907aa1e734fc66850e5962634047dd4f098af23c22878ccad20e5437e5ef8f951b5f345c73a4ba596062e9263ccc791b5d2d564418f6896af2d5c5aa90df20ed438e7f88cd517b23aa2595cb2b1652438c8788b2317b2335c5f18b2b2106438c87250f1974a3c5a6f9cdf3174a3fb2877cf0f21d343a46e94cd39646335c6698eab16562ca47298c071be62e947488ea90c5e3a02873ccd31652394c7558ff11fe63aa46f98e7f1d22439a876cb91171643ae7958eef21d331f46e84ba59756439286ed0dd1d5130266048ba50dfe1c6c0c34ba5973e2e945934cd39d56338c4388f211cfe334c873c62f1de1439670e8dd6a1c737845948b231f2a436c83d50e19ae2425a86fc18d169a26d286ed08521b72f646034eb99b62365475c4ecb9b4e354c76550d98c7a36447998f1b11a1435e6e08ee09c6b36446cd8e34a1ab34d46d084010c353ba62ae8da71dd137ee6c88c6d1bf5434e68486210f261c9a752cb9502ce29247524c0b98f60fac2568c0aa1a3342436c80470e4d433e6848629084e1c9a866cb9510fa14447524f4598ea21f43b18f44a19731ec43e88131815334668381e519a143265ca80ab1d49431e5ca86d31d49431663a80371e893e0663088a91f01430e63d867918153cd645c8f349c2b366c6bc8bcd1aa6364438c8549129e38541694f299aa6366c2ae8f2899b72e543568cdaa1832f4c6c983269e472f4c7914c7798ee370c32d4ef598ee3bd285fcc771b8606a2611cda5184606da85ecda518461fca85dcb471b3610f285ccb471b361ea285bcb471b362ada712cda11c492c265848d8f092942d66d180faa1672d546db83a697032e046e18ad4a163369411650af9b6e30a431b4b199b262c6449150ad9a6a36843d250ab9a6a368402a50a99a6a368421b50a7968e366c55b50a5968e366c30f50a39a6a368412b50a19a6a368430d509f9b32179a6d7cdaf185a16e284ecda1183e16a284dcd9f18320952736cdbf1cd942666dc8c2b0939425e6a98d9b123539366cd8e4c9c7f366c6a98e3ea12b366c6a982d29b07366c6a985b29c37364470d4da99b6e30a413a4c25984a36a461788209a9330946d48c2f057d2c5e58b852b0bc635226a8cd0310fa1ee46a84b1b962e21f42018d4899e72c6c6794c219b4630846c14d819b46)))) (q (q (q (ReplayFast.packedGroup 6 0x30648328b0b1d3239d47cb8d73183e33ac6f887330f462acc8199237167a353463b8e9d1c0a420438a8383244e0aa424b8f11204e414c82b83b9137e055c3ea8acf1e3e42749238e99032a05646f58f13222e3c1c14a911ca48f3dac5db8bb10c8a491c34285a11e2631146c48d551fd5491e7839099222e37ac7b3847f188a39b465e808322a541966cb8f7c972f3a7432e8e20a2071c54913523d91ae0c441bf90711e0e1a1487c5117a01237c40a1831104d201e45b78e7898ef35345818d73183e354c32e89ad24721e241e18e571c1e3b4c73e8f11203a29a457788cf226e3c7c84e8d9d1fd632f46c48df31e260a9425b864517722ef47b59021032a31da91bcd01245d491667586fb08663a3c76e8ed1248a48dc5ef8cd3227631045ef92151cea3e5c73f8df11b222eb45d490fd226a2c0c70e84eb12ae2c9c88b8b0b030a3a746bb865d24721e241e18e571fc237bc78884b5226e367491583471c3e45746d6923d113e44c478a9102a47b197491c8e0f12be2f7c59052379dba3b445d68ba9246e2c2c6828d35247a2e842758f171a2e39d291ed23d22422aca91ecb0b174237c48dd8f171a2e39d291bcb271c3a310492051038cba48e476988cf1cae001425a83c3203a3c443c48d771aa606146488c8d190a306c60b8c951be237cc18f81bb1dd2440c55190c518ee3ebc810839305f6407a865cd09219538ce63a8c7b1f5d478e63691e2a23304ec14a901e9b5f36bc90a52459dba2eb45d492451da23b7473b8ceb22322c2c5d08f971cfe37c488591351cea050c2758f7d245a1e8c74e90351aee19749158e211c6644da88cd20d1d32446491b923d16162e8491684eb1e2e345c73a51199da23b7488c8dc7172e2c2c5d0922d09d648d25cbd223135a19747158ed30cba35dc76e8e77175a2ea446782a905ba259c7d38df1135a38ac3c48e0d172e32d454187ab179e2c2c6828d351be2365c5fd8f051efa36b44e8887f21423f546878b511f76368c3c74b97a41a3ce44d68e2b1cae0cc46be8bcf1aa61e247ca8b970786404c75d8e0f1a962c2c6cb8bfb1e0a1e8c029903520ca48ac7308715248e15f439a84f31fd248cc6398f7b18f63ee2923c7151aa626b471587891f2a489c7bc8c7b0e2a26b47158e5706620f0c8098ebb1c1e1e246a98ba1172e48cc1c38fe918e231cc7f68a411f7149165938e1d248a310487e52459dba2eb45d48b271c3a310492052439c524852920cde1247f36bc841523da44648ee4d6865d1c5548e64d68e2aa46f39dc5d68ba90f12298c7f352359c523c5a911cd171bb1487e1de8fba9f2b319c6308fe8a4673dac6d38fa524662e847b58fa51b6a369452780af1dda309c6d183bd167a3dcc63a8cbd1fd948ce62e8a4b184548865f38edd244248cc68b8e751f2a487c3049222a4672f6490a920b1ce948c66138f72a45f0ef47fd4b979b5a235c188837f1e0e46b4757842324532d6490e511d8d0a1912904c88b2411488e76e8be7161a39dc9068e9919d63b4422e92231da21174586922d17ce44647688edd1a2e39d45d6911d1c3a37846209082a23b2f9c68b8dd91b8e11746f8920d1e722ea45938ba10aaa11dc32e89ad223a38843c483c31cae3b4c73e8f1120260cc44679229196a2e5c9158e6106f63bfc4c18def1fc233f46bb8da7161a2ebc7bc8d5b1ab231ec62e8f6b1fda292c5af8c71184e308c9178dad11ae0dfc89f8eaf08464872917cf05156630147fd8db71b460ef47b98b3ca44744ec6f88edd245a31045f38d171bb22a4473a8bad1752420c6f08e1d164e155423b865d223a0c7c8949223111639847be8f1b245548b66f8911713a202b47be912f1972014a915cd2121a92e5e67e8b0d068e151470f8cf51ff2301478283bd172e235c85952299a0a2c345a98df10f563df443f8b6d1fa9489e1c18baea44b05c47dd90a71b4636f47b05117961634a46f890a1068e41a470f9116a4472a447158ed3119e0f0c7888e7d0f1235dc1bd8baf1dfe356c6ac8c7b1ed63fb4516811b18e2422a910ccef1dba2f9c9078d171cea3e54120921f9fe23fcc5d29082a43b41c4321907518623a5290dc31f203d48666368e9ea42f41fc5d290e2a42b335c7ca9083180e2e92909c78d2145484670290809c3b2c0c70e4cef9dba33ba907cbe7175a2ea476e8c09241e378458f8d171c2e39d45938ba12105483e6048bd9180e3e549058e7498132c0c604520d9c522caa675c6fb08663a3c67590771d9e39dc74c8b2b1cea482c76e8cd317be345a905cbe71dba345a904c31119c9439600490e4a40f3bcc902c88b19c9480e7699094a403160467251ff96f633428fec3371f8947ee6ac8baea3f3231484a50f396f643ca8fbc6dd1c3147d6697848d214d47ce69983c504ba29442348f771a3232a28f8cd2f214947be05890a6a3db34c43fa90a6a3d7022c65451e9944a32a28f3ccfd0b56479667a8fc8a3c705bc2ed8e9ea3c33c6474f51df83de01e47e851dd9a1a342c7ea51db9b6a3a128ecd0351f8d475e69590a0a3ab379c84b51d3a0c6397a8dfcdf51a6a1eac5418edb13a221fc8df50e99e1e0e2c2ea90e8a2f33c3c35d864722f147464248dd0a34f3a3c8d38f9aa39f31ac8e6cd852199390e4458eda96fb1bbc5be8abf1a72390a8e5d1bd1c8946ae58a91aaa393445405690a0a38f) (ReplayFast.packedGroup 6 0x1eac3d18ab300a615e48198ffb20c6368c8de8e61051e35a45fd8bf7101e49645d98bb11d2a2ec45d98bb7248e3b4467c85c7161637c48dd805320c646f47308d69051e2acc7fd8da30f4640cc3999009200e050c57f8e77241a3a646758da70aba488c69790a5214e3cec7c382a11b7a36d45048b41216249147ad833f114a37bc7068fdf070639f47888eff244e31ec8ef4e95a27648bc3bd8b3d24a6488c74a8d0b22413a5689d83831e7233ac79d8f871b6a28246f58e950f12158c24b87831b063bfc9138f791ab631ec23f8f6f1cc6259a92cccf9237a39846b48383051e3fec7fa8d05241a49646b48383051e368c73b8bad1a5e429c79d8f871b7a25345b38db51412364c89d90b51bd636c44418f63096a0cfc4528ef9204e3f847509019223242747bc8c7916aa327484c5259a446354c870878907863b4c7ef8e0d1bde3e5471991df1a16448292bcf171a2e39d292acb3d226310a48984f2b98da3c4a650cca91f0e282458c511ba27644a42ae911b21c143163c790c504753d9e6f78d691db23dbc6ad8d8d175e3fbc7889027014a0ee43ea8f6719424272731d051188a31c41c8878f04761a0c7314e9588d236d46f78ed91d2a3dbc3218d8908463cac5ae8cd8a4a734bc853894d1e7549166d6857124893a566da8a251ede32f474a52519b463a646da92511b6a368c79c81f70226237c74a8deb004a220c7b15251967a3dbc7428d5b184e25bc5d751df9e220e0c6d18cf91cee3a645d48ceb1e763e1c6da8a091b2637ac9138f791ab611fc7b78f25167a31c41de878f047644ec862c571184946f669285a71f0d491e5858df121b23c5c68b8e74a1b3050c4ab90d8a0ab34bc70285a7206627547c3524fa0ca37aa7e7c9390b4e4562832c54911063324825d04b0019455e6958f4d22ae3cea922ce791e0d456669591592141488691090df248a419476e8c41247a2c745a98bad175233ac6f88f1721fa39d487f8e1d164e3414588923321020ad47688d211b2e43548908544a0cb488486f924518823b748328fcf21fa0ad487f4fcf8dd636ba832cedd1f2e39fc73b8bad175233ac6f886fb08663a3c76890651832307464a8c1717be324489a910b21fa334c59289571cea43fc70e8e99179a2c9c3e2886f1f9e37c49278d6d2102381465c88b11b2e48aa927cd2910de1f145e68df112ae323460d8c1d1832365c850834720d244547028d992102493c89b4fcf9d3a2c145cb8d531aee19743c483c31c1e3aec6cb8fe91e2200346389137199237cc69090d50e7a316c81a8f071f4a02ec6c98a8b1f9e01e46f550659b5e49041998c08a46735b41c1886f0f8a2f346468c1b183a306492791029e6334a47028f3121a948f658e92371a2e2e9473a907b1bc1493e92682a91c4e414c82b8cc91c36191439e907f98b639b2729cc91191a32147cf8f0b17123b0276fcc710d3e3b7a86fcff11dba3e5c73f887121be2c745978ea91ca62e9286fd23f174a3fcc86f907ea47f3fc4882923ea48b48849228c411cee2c8c74c8b0d163a2d4c5d68ba919d648dc76e90fd1c3a3c5c5938d05249e341473a8f97161a2d4c6f8845d245a3a746bb865d172e0f0c7889137245644842a2524f9da2493c5d48bad21fa38746828b27164639dc74c8b0d16a648f48908ab2a47b35cc6828e751f2e306c60c8b0d16a637c491e800715de3b4c7538b9722064204702912102d948f66b98e751f2e306c60e8c1916463ce45868df11e3e365c7be8f051b1e276c3f7887f1b5a235c1bf923d1e0e41c487c8c6d160a44740b68e05217242046de910324664502927d13b1b2e493c8908ab2a49f2ea45d68edd21fa387459381851ae6341473a8f97183630645868b531be23df47828d8f13b63c1c894924d2102493c0038ed3172e3814890816ca49f36b46b98ba9175a3b7487e8e1d1a0a2c9c7cb8c91191a321464a8c1d18322c345a98df11e3e42749278e05224205b2927c1851d3a2e5c582865d0f120f0c72b85a10d0a44645348fed1e26009c72a5245a442310476e8f971cfe491492791350df610cc7478bdf19a6442c832913b17522eb476e90fd1c3a2c2c5938e771d3239d46488c8d190a306c64a8c1d18323e5c6758df120aa42046cb91bb248e1e8c32e90332379491e73a8ceb175239dc74c8bad1c3a2c9c89d9055210206145858df102863e5c6b98c1f23761e8c5598e1f2066381474e8e211aa631dc3c483c31cae383c7698b3d1fbe38347f08fe3096a29a45778d0118f23c7c84e8ffb1b46491c5df80270b123d8c7f58025129e4312923d0191d4237c4436913b030a39dc74c8ba922323c1c6129099248e2d548ef8deaa49f1bac6d7524d8e2a0e0c881924ba0ba3e92924cb0d1be23df4782887f11ae4472919ce4f0551447667e8d0516a63fe4602922f1c46445e5cd90b2960b3a745cb865d078639f43225237963a3b7491a5055830a2c2c6b98df10e2a0e0c88182a9092e3c448288dcd20aa3f8c1dc89bf02ae3c7c84e8d9723762acc91b8c25248e3dac6818d4d1ff642bc6d18ee302de3c4c5828bbd1ec6199c3a88c44960b48dc82b90530c8a2c1418f8e6ca48f33c44c386f11a0242bc7898ffb02de368c771523782760a54582506597522eb476e90fd1c3a2c2c37d84331d1e2f7c6698b271cee37c40a18c91191a321460d8c95183a)) (q (ReplayFast.packedGroup 6 0x44ec82b8f1f213a40345a590f904ba275481991ed23ea41f287ccd2f19f22c9460d8c1d18323e1c6548d93167e2d0442e8469144a2ebc83882a920a619146df90f91a5e33e46828b7f219e346c7318171214e1b745c49092a01b35a4806825d13aa40cc8f691f5183241f484e500d9ad234bc67c8c1b183a30647c38ca91b262cfc5a08a25175e0aa478890530772191478f8dbf20e240348388cf924a605c45c78b5d1ca540367fd90f89fff3a7480a90811b2e21b42d38d251b2a40546b8865d1aa633e46488c8d190a2f9c60b8c95183a30648de825d091219948318fff201a387c9278c09179a21bc13b8e010f120f0c72b8e0f1d76072c7f4900f1cfa406c534800d15de31c46368645199242747f68f130b4241fc6e28f071e4602ec6d98fd305da1f048388b811cc62e0c61c4c0f9da234d469589391e9a255c7e7915715060d1c2a29159210228248348e1f16fe364c6f5924f219e302468d8c0f1ad635bc74e90a70fc62e245c78ebe981f347c1c18db5175e0aa47888ed303c2380474e90a71b7a1f8c5c48b8f1d7e0c4c7b851c99616050c2e38f7ca49f2c2c8dd50159ae219746a98c9118362f9c5ef8c17192a307460c90151ae2197460d8c19025a493c4af5015a02a35c432e8c1b1832001c9278aeea02b46bc5e6886f1c021e241e18fe91cfa3c44638864519ce31647f6524f9da63a9c8708bb3244d398e5c78e5296ff2dfc5c18d1aa0af0e0c4378bcd191a306c60e8c19000e2bbc713905320ae3a9c322922719ce2ecc62c8cc91c361cf4736507d992232346428b89171e2d7475f8ec106da41f283fc82b0e121cf483f8fa4a1f305b43b090a723ea13e43a790f91cf21a147834e559ad20e0c4378bcd1922323460d8c95183a30642a4863919921dfc00681fb1cfa3c4480e8dfd0c8a489c673909d12de316485f904d1332395292bd22124ae31047314b1f95fe28746958cf7163a447c7c38a0910ba289458c8b1f0f6547565e685490e3247546644e67923a399a711c7ab04ba3eec798cf0507ee32a291ecd4521c13a566b88e949cc733ac76e8d171cea420c6f08bad1c3a398c604923d17522c9c23b8b111a0a33dc5a98b231cee37c479881531da234ac50e8e2304ee19745e68549199200347078e011ad6398420091591b262bb49274e23a2762e64512911f13aa1fc481a90a116da388a798cedd1a2e39d48418de1175a38747318c09247a2ea45938477162233dc5918ceb1be237646978f311dba345c73a90831bc22eb470e8e631812054c91e4f319da228747988e6106f6103c1c1901522763fe49178b1f144a447c4ea9033206a4722711c1351c452e6667b8a1d207d3fe66f8816d0a8a472258fcb111a0a2c7c5a98ff9180a42cc5c38b99219e346a81fcb73207d40565e685490c7233243bf8af51cfa405480d921b2232383477f8c252132303c6388c6d0c8a3fb46438e6ca1332c444be86031b4636dc8f2521b9572486a731cedd247a2ea45938d171cee40146ec8e631a5634947688e61081e19746f886b308ee2c445918e9919ee42645888d0516a6448455950999efa3c14445887f2236235c81f4e639dba345c5d490051bb237c43598b111a0a2bfc593923d1cee2c8c74c8b531cc611dc5fe8c7a9cc73b4488b8f7d13a221fc8eb834716da2d3a81fcb111a0a2d4c5b68b89207e2d3c81d85c11f923efc1de90b2a23b2b0c71f91df9cae421a88bc7a3196a40d49154c7b8cba37c43598b111a0a33dc5a98b2318f6222c43f911b222e2c4467b8ab300a6477c88e51179e0a492446b87f119520fdc42e8fbf19ea40ec1ec91171f9131ee3598b111a0a2d4c7be91211565477e83191e8a0b734148904cb198c6319477f905b196140166f886b31622341467b8b531a5e4014702816d20663fd46028ffb0f4627547be9249195221fc48b91df1c4540166978df10d662c4457f8cf7163a32d47be87ef214a2654819900513aa32828efcb6b216932d667b8b1d0e66014c80290631941495e76e8c4124ad3a5674a90e0a097425c74ac32f1b05496671b8d82a48f31b47f450c199ce2ebc05b90c0a4af495c5ec8cd72106482c73a5257a4422eb45d48daf248238745939257248e2ea45d692411c3a2c9c67c8ceb1b5e2f3c6be92591be22ea45d692411c3a2c9c6758daf179e483473b8e950c722ed45db913b1b2e2fec5fb84a910563cc4730904b1be234ac67c8e991e7233ac7a6895722ae2a0c0b2834722b236d45048a2510ba32d48049069167e2d046f58b3d222a429c8fa82a11b7a1b7427c874f243a39e42118f071d5e31b43428e070c0e260411f8e0d1bde1e3c3018ed900da3194792847f209d412e78b8d171ce93a566f88ceb179e483473b8d9709523cc473083831d2a34ac4378cf91d323ce47a6895722ae2a0c0b2834722b2282465a900920d2364c59f8b411bd6445485382a120ca44ec51291f50dba13e43a7921d1cf2108c7838eaf149e412c70d4e959e2e345c73a5259a446365c5fd8bf724b209dc32e8d531be221bc73b920d1d322ea4675895722ae3f3c8ac8a091cc2364c6f58d6b20ca380489d878907863b4c42e8fdf1c1a3e5480f8e33167a293c2458c251e4a31c4036823aa4b33c5c68b8e74a48f3b440658daea4af302492b92471da22c2c6f88cf91a0a33ac5e78d7d1cee483474c85c72376) (ReplayFast.packedGroup 6 0x41e463d8b4d16962c1c5db8d9f1c8e34942d391bd04ba12243f88f091cde2dfc1768cd9084648a25dbc0bb1e2242746e38f13176e097424489d50cca1fc4784903720d63bb46d2901f1b2625bc7228d2510da2dfc73782ed112a41c465b8efb1f3d31ee05d8def19ba39d46478c8b190630b46148cf91d9e38ec63d8d9f1c8e169c8de825d091219947848e6f19ea0bb43bd921d08462d7466c4c7ba13a3c4c67c8bb70cca1fc467a922f1b4633844dd8e84a28f41448a38be517c631ea828cbdd17b631ee70e8b26a36f197474a4bb7a37a39c47228d9306263de2759cb8f1d813e767ce8f9f1d6630c473d4ddd985a30a467a922f1b46084c0dc8ce11bba0abc06390271dae489c6ad8d591ee537766178c291dc61cf47798b711bb93da603c8fd2a0ff21bc66e8e751916320c6168c2b1c8a391c1c18d6912de41fc82384970eee1af42988f791e3e42747b48313176e37ec78950479926323c6168c291bde3fb40368e84a0ff25bc245847f1ed23de482e846ca4a733e43d18ab300a640cc7fd906324a53bae6da886f179a3e6c76784331d1e3a2c31c854919923bac3bf8af5001a237c7508e0d1d6a41e4301888318e23d947ae8c551be5395637d84331d1e3a443178cf915fe2d3c7cd8ecf244233ac6f88e5516462c745888ef11d3239fc5f48bed17e230a46158c2d185e3aa46f08c091c3a1acc593907f0df610cc7478e910c5e39547788b4f1f363b3c5918e9919ba2c7473f8be91d52378460490051d3a2fc45f68e1d164e19743598e751926323c6458c2f185a30ac6148b11165e33e457f8d9519d635c48238d710cba33e46ca8e950f120f0c7078e0d1d4246bc7238d25236e19946548f871b6a364c5048b5520f1411e89d90470d6633e4512903ea08f2c946548e711a4a364c7228e47235e383c7538ed7208e38fc9138f791ab6356462a904d18962b0c7b990bf19c236cc9178c7aa0ff3cb4695911720fe3df46548f8713a2222c6da8d931412475c7799079068e293c7b491b720a2023a63dc7b316312c9633287f11c3e4922758ce0f1d6243845db8bb31ed146de70f8cf51e0a368c8db4e558df610cc7478e910c5e2d3c7cd8ecf244237c472a86fb08663a3c748862f169e3e6c6f88b25172631ea592c6fb08663a3c748862f169e3e6c7678df1164a2e4c74c4e559e5a39545f08be919ae3bc473f91131d52302458590d89cab2e4c74c4ff99be2470e3d58a83238541fe6f889d50cca40d470f91c29e2b157478a8ee91be531ee6b88cf91b2a3b3c37d84331d322f845f48bed17e230a46168cdd19ae39d47788e7f22263aa46048e1d23922c2c2e38b271566014c7fd865d20c6368c8de8e451c8e46bc7078ea71dae438474a8bb32276489c9178d5b1ab23dcc67050dda1ba378292bcdb51bde3f847cd8ecf086641e461388df19c217147434b2599f236547cd8ecf08663a3c5f08be917da2fc46158c2d19ba335c73a8ef11cfe3a7475491131a5e38746048b2723922c2c2e387a31566014c82a90331ff6418c7228e4724a63cec7c38d691d1636d45048d93235e41e47588b54a443483474c8e2919b92d3e5a78ad310e239fc76e8f96981f3e5c5d68ba9221643f474e8e1d1812303c5934b4f98823b747cb8b4f24422c9467b8b2324ae2f9c5ef8d95175a2ea46758df1221643f473a8e1d164e31ec59292571dba442c73a8f97162234145a98df120fe35c46b48e9d21023814890816ca0ff2d3c5d48bad164a495c76e90fd1c3a2c9c437910b1cea3e5c5888d0519d62f345918f39244233dc5a98c8d182e307460c8d9520fe365c9108df1169e2ea45d68b2524ae3b7487e8e1d164e442c73a8b111a0a2d4c7fc8b2319d639548f4913a9ff34204702912102d941fe74e8d5304ee303c32e90151c0244ec84087890786383c75d8d971a4a3fa473e901b001a31c43228cc920fe364c7c3825d0cca1fc467a8b7f0ef6398c73d4c7b9da2287463d8a1d1a562c446828b5322423fe263dce9d04ee303c89d8f831ad642049158b9911622894831911e9f0709dc4378bcd1c02383c006895f19920d347c151e99a5e2c446828cf716a6448481f87f123d12d3e6208edd164a2c446828aff1cee2c8c74c922116a6495c5d68ba91be243f470e8c09164e1acc5a78f97221643f460490051d3a197473a8be717be30646ca8ceb1ae240548408d25235e383c8708bb3176231ea5a7ced11a56445c7be89d110fe475c1a38b6d169d415e76e90fca35f257c57791ae9fff32a448b90b2a2bf1b348af4c0f9aa615245e68c91182e325460e8ba110de19746648af5001a3fa47078c711c9a06ec7f64b259882495c5ef8edd1f2e39fc90a8e750df610cc7478be719a632446468c85183630649108e77175a2ea46f8913521fa2c9470e8b271a0a33e460790fd1f2e39fc89a8bdf242a39d437d84331d1e2f9c6698e991e7236546758df11ffe43f47cb8e7f226a2f7c37d84331d1e2f9c66992151cea3a6460d8c1919d637c482b8d2f19f22bfc74c8b0b0286171c8dd90550e661e8c55980532102401c80490331ff6418c1c18d69214a429c6d192531f0e32a41508dbd2276364c5a0890f1b6a2ebc6f590b10552220c922916ca0af30246cb886f1be233e47cb8e7f226a2f7c90a8e750df610cc7478be719a63ce460c8ceb20aa42041c18d691caa))) (q (q (ReplayFast.packedGroup 6 0x435466e8e751d2218bc7788b331aee35b474e8e451ef605c47024f7b9f363b3c71d8b5d1905480672e8f4f169a48025cccb991f2133ae6918cea97333c6484e4ceb93c633b2599d0d517e22fb45a78f9b1d9e2dfc37d84331d1e3a443178f651c3a2c9c7788cdd1cea2ccc6498c8f185e30b46148e55244238ec6758df117322f343e2886f1ef605c454180ef056a3cb48f48d29222a02b46cb90a0a3d33a7432e8e2b23aa1e241e18e0f1da6365c33b913b1c1a37bc788800d119e48ac6648e451b5a1c5480f8da523d240fc7768da3077a08ec6708c711a9a3dcc7f68d5b18b947a684692289ef73b3c71d8b5d19052e665a78f9b1d9e2dfc37d84331d1e43545f08be91d2218bc7b28c0917e22fb470e8b271de239fc6178c291caa33ac5cc89ad0cba38ac3c48e0d1ef6365c8f44f7b9f363b3c71d8b5d19052e6686a8cdd169e3e6c7678b7f0df610cc7478e910c5e3d947788c091d3a43545a78f9b1d9e2dfc37d84331d1e3a443178e551b2e2e6262ecc5d1ef53e9613d82f32265411e275845d226547a63d58b0b1be2493c7828ea91b5a335c7718cfd1b463eea83fcc6d096e381a6ddcce31e4132fe65f8f8aa40f36b42b8920697333e6c7678b7f17c22fa466e8e7517e22fb47b28e1d164e2d745858df11de239fc37d84331d1e2e643d58171249e3df47828e051d5236b47228cd70e2a0e0c6dd4b999f363b3c6418e3a9b7733f46dd8e8b030a357e6178c2b1b1e222c779813b205a06947c54c83991e322c6418b5917122e3c895d12b1f3942366478c8b1906108c5ae8cd91f3f2e245c7917096ff1bec2198e8f17e62f7c5f38cd31d31395662086fb08663a3c72a90d51d222f845f48b7ea45f391472390c1a01e3c4486051e1a3c2427281ecc731fd13cfe79f8baea31f032c8c74dfb995228247c34b7f8c5e3a0487d4dbb961637c43d581711f763c147be82130fde42e2893cdf102da2acc89350d5969e3e6c7678b931d31484e200921321a940fe6da8ecf08660e242e9907919c22a2c84ccd4d1ed53bae32e90969d633ac463dce910c5d39566cb86fb19d62d3c7cd8ecf2442395463d8b231d323bac5f88bed163a10cc7478e910c5e3bc473f8be91d52378470e8b2710de337473a8c93191e322c6418c2f18522f3484c913b207e36ec5bf8d1d1a5634bc6928f2d1d3a3914723865d04ee38046fd83c31cae383c534800d15de332484e8dad0e7a371c7898ef31846364c4b78e7120f240f4498809d1d052dfe66e8c2f185a30a45888b53179a33e46828ecf1c7632a412e89d50cca1fc48198cf5180a2dfc9178da30ef603446708f9f1cf631c465e823b055e031c72b8ed7211a3dcc6de8d5f1c02429c74e503f99f240fa7b2cde11eca2c8c58e8ef11d3239fc5f48ea89d67419c5b68b731fad308e7888f790626308a7cfcc831916323c7cf8eb31e15308e8098f11203e3de462e8c22a13321bc5888bcd19f22c0c2a4863919921dfc57a8e0d21323b8c6388da31be63fec90d87f11b2639c2775cbf117da2c742198e8f1d2218bc7788e7f17d23aa46f08e1d164e324c6478c2f185a30ac6148b031f363b3c6da8eeb07d22174512907919c2365c3178b9917e22fb458e8ef11cfe2fa47548de11c3a2c9c66e8b1120fe34948f4886f185a30a467c8d710cba09dc70087891d7637bc8238e850916368c7d28ffb1b261fc47c351e9a3d23a725cccb991e5931ee37d84331d1e3a443178b4f1f363b3c7b28d9719d6395437d84331d1e3a443178b4f1f363b3c9108df118f63cb46ee8f091a5634d467c8d05160636545f08be917da2fc466e8cd71c3a39d47788b271cfe3aa47a6895722ae0d1c2a288b11f9e11a442e906916fe434c7228d1b1f06429c36e8b891ee93c265c98e989bbb1bec2198e8f1d222d3c7cd8ecf244231ec7968e550c5e33e45818ceb1bba37c45f08be917da2fc46148c2b185a30bc6478c9319ae38747788b271cfe3bac8ab8ea89bbb2e4c74c4f6990de0e0c832c639179a25bc832517798e23fb27b2ceb11d322ca47788e7f21b93ac65f08e8122253e0e74e8d6b1f0531ee5c98ceb1caa2f3437d84331d1e3a443178cf91a0a2c0c5a78f9b1d9e38ec6f88e9917c22fa45f68bf1185230ac6178c831916323c6498cdd19ae387473a8ef1164e39fc4378ea918f62fc45f68e1d164e21bc2198e8f1d2218bc7788cdd1926323c6458c83185e30b46158c29183e2f3467c8b031f363b3c6f88db51dd60fa442e907919c241fc82a8e9d1aa635c432e8277212e3ac46fd878907860034577889d039637bc8238ea119923a142458a1f1eca3eb4284857d22ed31ee63d886f1de239d45e68ecf1be210cc31c854919921dfc57a800d1c063834707860318e237cc55c831f243643847c58d931d3a3bcc7388d2f20aa02ec4ea90631c8a40cc4b790a520f202b47b44c7ba27631ec66e8e75191e322c6418cf91a0a3b3c71d8df1086634bc82a8f3b1c8a391c12e848913aa19943f890631ad2402481990a5214e47d405682a10fde1b747ce8ddd1906322c784886f191e364c5d9896f1fa637ec83c8efb20de11545c38ec09bbb37745a58b7f1e162e247594c7b9d3a35c432e8277212e37ec3c483c31cae383c0e58f1114d200345778cc91b5a1cf477980bb18f637c405d890f00f209a47388489201239bc0d88e7898f7) (ReplayFast.packedGroup 6 0x13ac78b8d171ce93cce7948ce8a02b1e2481e8ec0a2db13ac9274bb792ae326627590a09e3734a44ab84eb21423c6c9274ffda0ae3b74920523f975a2ea45a78b131dba3e5c91f8e7f19f23dd47b48e1d18122c9c7fe8edd247e3da46048ba9175a38745938f7519f23e5c73f8b4f1626326475b8b4e9933326473a8bb71dba48fc7b48c0917522eb470e8b2719f23e5c73f8b4f162634bc81b8daf1832306c89a91c90b8e436402990551da2418c8408f871ad2364c8d78ea7244d2ede74e8bb718322f7c89a91c921b22acc7688ffb1ae216ac8d7913b1c1e46da5dbcedd1a2d32665d48bad1ed238745938e771dba3dd474c8cf9169e2c4c7e7864322163c5c90a91c90b8e43646be8ab300a63b447fd90631b4616ac00491bd22762cf47308d4f07060a3c6b48ff72446354c2ae91b70f120f0c72b8e0f1da62fec4078bf91fc237bc7ca8f11096a2bbc7199251213a3fbc7388c99121e3dbc3248dea9ffb37d47fe8bb71cea3a748b691350b8e40547688d35248a3efc833903500a63ccc5a18f7ca2db3b745db8d171ce949166fa8b131a0a44e48908ab2a02b2f7c60c865d19f22d3c5898d71202a46bc8408e0f237a412c332913b20d716ac67a4bb7969e3b747fe8df517522eb47b48e1d164e3dd473b910b1e2e485491185c70cba2e1c6a98bcf1afa3a6467c8b131566014c7fd90631b4616ac00491bd22762cf4730855d1432353c6b590970f123b4c7f08def1f2a38cc7f78d8d1ee53b063c48e0f1da63e547198fb8970f19742e38df519f23b745a78b131a0a42b48b48f7d227244ec2e58d8f16862cfc7df8cf522b2199476891bd1f0e46dc7308d0b07860a3c81d8e7d16920a0a7b9cf6f1ee619246134ffd9f2e39fc8379135246941be6978df519f22c4c2e3906f0b8e34bc67c8aff0e661e8c0298ffd2066418c84f90a4a0df3df489c8b3f19ea19947c3509fa37a427a81bcedd17be345a81ccf051efa0ecc3f78fd7197242927fbcd69051e0e0c74c8b1319f247245598ffb00122cf46a785ab22760f3c6d1805320c63fdc3d19039206e40cc2e38f391a5e42948538f3b1bf63e1c1508dbd1b6a37ac6c9888320de2c4c4e4808b1eb22dc45bc8cb7093209fa837d21d020a3c7c003877720a637347b38f6317623bfa7b4cedd20ae49027bacf971cfe2ca489a920c9f9f2e4c8468e991d9e3e6c7e78be717b23b7468b8e75242a3dd45a78f7b1a0a2c545a98f2e9eeb43545ec8be71726423474c8ecf1f363b7468b8e75242a34145a78b1516a63cba7e7cb93211a3a647678f9b1f9e3dd46468f7b246e3da476e83331b5d3dd67e78b93211a3a647678f9b21aa3c2491b8f691dba0ccc6d751578f562c548ab4f83a17e3de2869c7ab19fa2c543598fbb22af3f144838f049ed32a0c7b48fcf1bea2e4c8468e991d9e3e6c6dd923715a6437c76e8d171b5e39d478b8f4d01963b427e7cb93211a3a647678f9b1f9e32347bd8edd2482455c6044fcf9e1243545c9908d1d323b3c7cd8edd2482455c6044f459fde30cc7a250ad961e0a6459c51579726423474c8ecf1f363b7468b8e751e2e3da46fa87ab1b2e493a7b4cb93211a3a647678f9b169e3da46468edd1a2e39d46828b131ef6455c5ec921516a63cba6b0c1290a3a3b6a8abcb93211a3a647678f9b1ed2323476e8d171cea420c91b8cd722ae2d3c6f08d61191a345c73a8f171ef61eac5898d0522722ce47dd85cb1a262dcc7ea4d61866630227bdcf7b18fa15e45c48dce9ed33c2486a8b93211a3a647678f9b1dba345c73a8f6917b2358490a4f699726423474c8ecf1f363b7468b8e75210648dc66b91571e2e2d3c6f08f691626341486a87ab22722ce47dd85cb1a262dcc7ea4f69866630226b0ccfd169e2c4c7dd88551b2e3f1262ecf7d168642828f4c4eb22b943562118b8f1dce43528abcb4f1726423474c8ecf1f36455c6468edd1a2e39d48418b131a0a3fc46448f7b190e31f45b68b731712373c2bc9199227647a45ec921516a63f528f4c25d1d9e3e6c5d48bad2106378470e8cf9164e3b7458192371e2e335c5e791e9244619742ae8c5d181221bc2a48cc923aa2bd40068d1d1ae235ac75a8ed11cc23c5449c85a71b6a397a8abcf091726423474c8ecf1f363b7468b8e7521063fc48ab8d611cea2f6490a8b53169e2c4c6828b6d16e62e3c7ea8ee69ac32e4c8468e991d9e3e6c76e8d171cea420c91b8cd7179e3c5c5d48bad1bc238745938b4f171e3e7c7738c7308b22a0c8cc913b1ac22e4c8468e991d9e3e6c5d48bad1a2e39d48418de11c3a466489d825d0f563c5c67c8b13164e34bc7dd8aeb1b2e46f46fd8f871cc237ac59f8f691e4e30226b0d2230cba15746b087ab19f22c4c89c8fba9ac33024437854923aa33246b08d1d1ae235ac57a8d971da23984866821f1b8e42b28abd0d508453c266428f9f1ef5377667c8b130d663eec42a8fc498bb15748cc825d0f5633e458985c71f7646f46d18aeb1cc246546a18d6b1b6a147484b8f072252395c2b884b51ebd47a612e87ab179e3b3c7cd8ba9175a387467c8b13164e34bc7dd8f3b1b6a44e4604886f0c721524664800d1d6a48927bdd0d508452cce6b88e3e9cab33e43d58b0f1ca943565ae8ccd19b139567dd91c915d63c5c7828bd90d6648525a7cc41169e3e6c7678b7f1caa37c437d84331d1e)) (q (ReplayFast.packedGroup 6 0x306c60c8cf91f2e2d3c5898fcf20163ce46428c911836306467c90552102398c59a8ec4a0173a7413b8d71201635c479c8c95190a2d748858e751922306c60c8cf9169e2c4c7e78f290552001c78f92291b8642048de866519ea0f3c895500ba27616ac7fd87f1237a42040d590e10786383c7888aef1b863c7c91450ff9da234d487f8f4ca003357c91f4dc383562ebc6738d9312de370c6f58abd09c239c424487f12002402c8498cf31d353b1689d91f722552cd66b48d2f19f218e443783832495398e6428c9119f22c4c3328cf5079e44aa925cf871bf6364c6f58baf1106492a6afcedd1b5e2d3c5898d0501963b4469a8d5f224215126afcf4d1c523c5a87fcd052242151291fd23f21fe3e6c7678b231d323ce45ae8c82a1ff48fc91b905721fe357c91f923720ae43fc67e8d05169e2c545a98e63053216ac7fd8ab31e0a2cd47624e639dba3e5c91f8b1d1e2e48dc82b90ff1cc63a745d48bad1c3a2c9c6488c851836325460e8c19164639dc74c8e751e722d3c58a8fcf227615746fb8d951aee445c5d48bad246e415c70e8b271dba3e5c73f8c91192a30645918f39165e411c3e48ed12452413478f51178cba38847948e57055244dc88b8d9517522eb470e8b271dba1e8c5599035212648ac59e8c771da1445e9028f05225236b44e48ee9113e48a26fbccfd15fe2c746fb8b15165e437c359865d1ace3b4469591171e0a3df44e891d7068e151467a89071809357e6fa8b4f1b2e4792806cd05162a403275fcecf16fe1bec2198e8f1d2218bc7b28c091de239fc67e8b4f162a2cbc59190fb0d663afc5a78b1d1d9e2dfc37d84331d1e3a443178f6518123bc473f8b2f21f61acc5918e9917e22fb470e8b271e2e3db474e865d1926323c6178c2d185630a49108e7519fa2bfc58a855d1abe197437d84331d1e3a443178ecf16fe3bc473f90fb169e35c46b391b71e52391c279885b0786259c6928e0322b22acc02990931ff6418c6708da323b632a28acd205186e3bca6afcf2d1a56445c7828f7d1b5a27446af8d9322b13afe89d91c18b56470461cd06700a530de09d8c369acf35c474a8e0f235d479667e8b1523ca3c145598ffb10aa3012731cb231e7248dc6428b5d19222d3c73191f72255398e58e8edd1f2e39fc7548b4f1eda3fc45d48bad246e415c70e8b271cc6306c60c8b231cee3a6478b8e7519fa2c5489d81851ace2c7476e8f971cfe3aa47b68ff117522eb491b90571c3a2c9c7318f171cea2c5461c87a31d7e40cc6b692109873481478391290ae230e45d48bad246e415c70e8b27030a3b747cb8e7f1836305c5918f39162a2cbc6d18009079e2bac59e8cf11cf63c146a68cbd1ebe355482384b51da235cc8184c39962a33f48338d0516a630e42e58b731fad30e658a8b531e0a2cd47624d679ace33f458a87a3156640cc8498ffb1c0a2cf46788da3210235346b68c389acf48147839129052a359c7fd816d1c0a42046b6924c9acf34145918f39162a2cbc5a98da300120f3c59e8cf11cf6355465e8d671da211746948f7d10fe40e26b3cd4d190a306c60b8c191ae6359c7248aef06be3c7c6d44f6d99fa341458a8b530d6634bc7b68d2f15fe1e8c65a90331c093db67be87ef10fe4294801d0391ff605b28f2ccfd162a082457591e4a47f2e4c91f8f9b1d9e38ec74c8b5d190536ee6dd8ad2961337d45898aff1efa3c140948aeb1612400c7de4ca19c0a3282786cf9b19c23a3c7868e8aa0bb1c546b98f9b19c235347478e8b030a261c7b5819b06ea37bc82e8f6d1ab6391c881523f969e3ff491f8c091dba3e5c7ba8e7f1e722d0c6428c91226a497c7fe8edd1f2e39fc89a8b4f162634149308edd1f2e39fc89a8f75169e2c4c682912317522eb470e8edd1cee2c9c7e78b4f1b4e06146b98f971cfe44d40a1910b1cea32446428c1b192a307460c8f751d323ce46ca8d9713ce493c9148ab31c3e424c7e88b3d19e2353463b8f6b1d3a0dd487c905d24b5448e89d85ab215a2acc7fd8d13224149867688d3522da4484559525fa4be0a64930525f9e722d3c7e7913b17522eb470e8edd1f2e442c64a8c851cea32445ef8c1d183239fc6ca8b13164e497c6428c9124c227244f39228a4bf3b44823925f1d3a35dc32e8f2924720aa41e191371cfa348410f82832142363c891834696873ff46048b81247d497e69a8b131a0a34a492f8f7d168642848908544a4c32c4c59c925f96263414559925f079e44aa92fcffb1a264482774c4b51eba3ba492ec0251f613b6e4e48eda9e533b4c7948e3f004a311292dd103210141360038aef1da63ca471f802520993afe6d387a3156640cc8498b3d19e235341708c389fa3364c54587151bd64204270886d1fa144ae5c48b8f16ba44aa61cc1851b2a381484087151ed6233c1ba8dcd20ba44dc6cc8bc1217236f47b14b838cba48e472b84b507861e242b89119004e3c52806cd3522422aca8fbc5ab16262dec8fb4b819dba36bc7e78b4f14c62e04768900d1eea3ce45898b831a6a2c4c682912115652e0e78289c9245148d65a1923497031bac6d74e539b5e352c729916d1e2e345c73a4e539b4e1e8c5599035212633c47b58d970e2a48ac7305093962600246808ffa9e373c6c78b8d171ce948160949204a0fb1bac6d750f996062c04702899520662cb43d1924ea01b) (q (ReplayFast.packedGroup 6 0x3a2c92ec54924b945be6cb8df50c5e3d945f6922104ba1bec2198e8f22de365c6fa8bcd0c5e2c4c59590e7231e3bc48cc8f2d1d3a3a2c43786390a9233246f48c82a2df3a645f08c29185630b466e8ef11cfe3a7487d8d2f19f246648728f871bf632a47458d9320f236d45aa916f1d0d2c263178f65181237d458987ab16122f847788e7f21f633e46ee8fbb227239da584cd970f561bec2198e8f1d322ca48738cf916113dd67ba8b5722561bec2198e8f1d2248845a78b131a0a48fc15a8f2d1a6a3cba7d1cac313ae3fb2892cd2912ae428273bccd71d023aa2899d24f23ca44ca82eca8302e21eac8978d291efa1b548504b578df610cc7478e910c5e44ac7b28c0924423b745a78b13247e132c3d58eb716ae2d3c37d84331d1e3a44317912b1eca30247ba92211dba417491f4b579d160a642d590ad16ae3eec74c8cfd17c2335c7788e7f1d5141763178f6517da06146d38b9f173a3e6c5898a830f561bec2198d971c863bcc09d829520ba19748088e2b0e2a1e241e18e031cee3f9c6158c2f1f1636b4782505d9b2e48843178b1302e21eac37d84331d1e41746cb92210c5e05c43d58be10dd63a647968b2b1de23a74892912ea0bb334c74c8c29185a337473a8ef11d3a38148728f7d1c8a41743f7912f1e5939de6cb92210c5e2f843758e991e5a2cac9158ebf9c8a39d27bad12b1eea2e4c74c518596f246127bac6fb08663a3c748923f169e2c4c89592211a0a3dd437d923f169e2c4c2198e8f1d2218bc89592211dba3d945f68c29185a337473a8be11de239fc87d91991d163afc31c8eb710de39dc74e865d1b2e35c48db83c30f1237bc7d14f759e5a34d47974f839bde19744378639203e486c7f68cbd004a282c8458e851826218c6644fa3a03a3c4467c825d08663eec8878da31d0a3e8c6da86490c1634947388e451c8e364c90d8f829cef21bc31c8cf902e209742198d2f23e23eec8878d991b46365c7d1cf87195237ec6c98db520f23a144418def1f453afe9108edd1f361bec2198e8f1d2218bc7b287ab18123afc73b8be117263a6273bccd71de239fc87d91c91d5144ae7678f9b246e3b746d786fb08663a3c748862f1f323c84569912b21be0ccc7678f9b0df610cc7478e910c5e3e647908ad32256437c7b48c091cee3b3c7cd92371ed2302476e86fb08663a3c748862f1f323c84569912b21be3dd45d48bad1c3a2c9c5a7923f20fa3b4458987ab1b2e40543d58b131b2e390c7838a83245639846af922303561c548085015a13644ea73bcdf5246e3b746d78bcf1a9635f45d48bad1ed238745938e77169e2c4c682923f15061eac6cb86eb1da234d46af92231aa635dc32e9239202a2d247ea82f52469426e14c8f04a46b2a0c3d58f7d1f7648d468790a0a023061488c83c32471390e0948e429abf34a47be9235214144ae7678f9b246e3b747ba8f691b5e2d3c589923f1f9e466489d912b1812357c0658ecf1f363b446958df50a9248dc7b48edd17522eb470e8b270c7236bc5e5886f1992003475a8e0f15ea37bc3bf901b202239f467c8d7d1eea3ce412e8d9717f62fdc2548c832446197477d90ff1c9a426c2ed81bb004a288c6748fed1cda44646c98e5f1b6a044c76c8b3c990734ac67c825d223e36d49124d5f9d9e3e6c7b48b4f247e44ac60492371abd44ae7678f9b19f22c4c7dd8edd0f56365c8958df515d63c12895c7ab249e3c5c68b8e74a47f2d7491f8b231e7244ac6418e98a25748fc5918f391d9e3e6c8959236994332e4831906115fe34bc650523f972648fc7cd8ecf16ba38ec6418e9897db1bec2198e8f20a2334c74c8bed17e23ff670e8b269dab3b5481f525d999237e60068df91c1e39340dd925ca0d733e4589906aa47f48fc7ce8ffc9dcb319c63180889e17319c63184669f3b3b747ba8f39066644ac6d74ffd9dba3dd47fe912b1e713ff637d84331d1e3a443178f991e422b4c7fe90dea00321bc6fa8bcd1aa609dc32e82830ac639f47f4877f13623322737cd2b21493ff691f8edd1b5e032c76884a91b2e3ff47378f7517522eb470e8b2716ba3ce47e7923f1a0a2d3c5898df51a564004911827710de2d645c78ccd24523e747858d35224215148554efb98c6319c6a9865d1f2a158c2334f0b9e163b9c6c88dc710c213d477d8ee5042a38e2800ccf91626341457f8d171cea3c5c84fcd35224228f40b687f1213e4452737cedd1eea3ce4895923f1cde400259acb790cb232da737cedd066636ba731c1bb1cc52ef672b8e0f1dd200345de8cc89bd7169c72f4f8189823e027e9cd7122763ca4003909d0e860aa43348d971d323f4c5e681690982352432e86451bd642fc840886d0b4e397c2448e6f1e0e44a488d8f8b166a3ba27e9cd711b2e3e046648d711e520aa46c78bb9177a2eec1858baf1d2a3c1c8408e5705da21b42d38ee91fa636d48e94b358dae3c8a737c0bb05da39ba85fcbaf19ce2efc4b78c591dd2266485f4deb9b6a2af46f54e63804a376a7c0cd530a921c14262843f1c0219743c483c31c1e3fa473e901b1f0219146188e6ca25732446428b592255402e4378cc89bd737ac4418ee8a0031bec2198e8f1d2218bc7cc8f2115a6437c6cb9000a1ff06ac6b5904aa0033b747cb8e7f17522eb47fe8e1d164e3dd473b8b4f162648fc800913521fe442c73a8f3916ba) (ReplayFast.packedGroup 6 0x2f9c5f2912f247e2f9c677920f1dba48849068b4f162638ec8e08b5319fa345c7b685550c123b4422e900d240a426c783913b200640446ec51c1a47e2f9c76e8bd9242a345c73a512f964e38746f08e292105404632e9010a0072c4c7be887f0fde34146949003225d3db65f38edd1a2e39d48418bd91f9e2dfc7f88be71dba345c5a78f6d1bb2483467e91c12276157432e847724422c4c5f28bfd180630048948bfd17ce483432e8cfd08ee3ce49108b131132446c9028ab3180a3fec53383cf243944a6768900d240a3c1478391291b5a40b46588771034a35247c551c196264702731c983245138ee75b8b4e96ff420c90a86b31fe144ae5ec91e5242a482c73a523fa47e3f3c5a786fb08663a3c8958bdf16fe334c7678f391f3638ec6fa8e6316122dfc7678f9b17de2fac82b8e1d164e1bec2198e8f17be334c8858c911836305c64a8c1d183230246fa8ecf1f363b747cb8e75169e2c4c54181710f56365c7218f072002426c89d905d1ae60a546fa8edd1f2e39d409d924d2102381474e8b05172e354c32e90110b421e242c48fed16363fac6268fe8a0bb3b4482e922b1d3a33c48404e63a2562dfc7678f9b169e48fc5898d051cc6365c71d912b17de2fac5bf8ecf1f36415c70e8b27169e48fc76e8f971cfe37d437d84331d1e3a443178f991e422b4c86f8f65181221bc8858bdf19a6492c74e865d233244ec2ae8c91190a306c60b8c95183a30640e591b71ae21e241e18e571c1e3f8c8078e7d1e2240740068aef1b52191484e8f81217e44d48958b7f1d9e3e6c37d84331d1e3a443178f991e422b4c86f910b1cea3b745f78beb20ae38745938bdf19a62d3c91f919922763e5c71d8df524963a742ae8c19183632448db8e571ae20f0c788901d192a197460e8e7f1eca30244378e7d0c8a383c577909d182e32147c090bf210234940068e030f123f7c0e58cf91e722fcc7e78fd3245144d689a91ab167a3e0c80f8ee90c923c8a731ced11a6a3cba584cbef17d6415c70e8b271dba3e5c8858e7515062c2473191371d3933c632e87152021426e589909aa003061478282991d8d3e0e7f08bbf1106309c7c1513396f63f52925cb4f233244ec67c8b7f1d9e3e6c76e8f971cfe2fbc5f590571c3a2c9c8858e75183630645f981711a5e38148f890811b3202b47b28c090c7221bc6cb8a8304ba42849258d691da13d963d590d31ec938ee8958b7f1d9e3e6c76e8f971cfe2fbc5f590571c3a2c9c37d84331d1e2f7c6698f39221639d460b8c1d183248fc7e78b4f1c7644cc800912b16fe2d3c7e7923f0df610cc7478bdf19a638ec8998b7f1d9e3e6c76e8f9722162fbc5f590571c3a2c9c60e8c19169e2c4c3d58d9719e23a7432e8e21078639f41418d8f052a3c1c0948d42a00330248009233056a3a748408ed11a462a0c6cb86772142087c7ba4cf196fe3b3c7cd8bef17d6415c70e8b27183a30645a78b1302e21eac8728f051efa2cf46d6829902522bac6c7913b19e244a47dd818505c23d7c68784b5214a40946cc8282a2672fbc5f58ecf1f36415c70e8b271dba3e5c79c910b1cea2a0c8998b091d3a44dc731cd97056a48ac76851379aee3654840913703560aa47698e2ca26f42040d5913696133b747cb8e7f1506365c15a86771da244947bad13519fa45d491451339d9e3e6c82b8c091dba3e5c73f8bdf0f56365c8994e3ba2562fbc5f58b7f1d9e3e6c82b8e1d164e3b7437d84331d1e2f7c6698f39183a3064748862f1f323c845698b4f162648fc0b88fcf21be33e48cc913b1c763b3c7cd90571dba3e5c73f8f75181215245f78beb1c3a2c9c31c8cf9221639d46488c85182e325460e8c191506365c5848e9d1cc6365c2a48bef17d6415c70e8b270c722f3476e8c911836325460c8a8304ba3d3476881cb1ae23ca41548007067242749238bb91776425c5d78bbd210236d46f552479aa615245e68c85182e30746648e1515ea491c7894e63a26a45d48d58b3d05c2398c6a985490c722f340e58d711e663ca43c48bbd000e0ce47f4860b1e564272731ced1245642046b581ab1cc648a42148eca9c7738ec6c88bcd0c7215244378c0f19921dfc0068fbb1cfa3ad46d182831b322f045f691509c772dfc7678f9b1dba3e5c37d84331d1e3a443178f991e422b4c86f8cf91cfe415c5a78b130f5630246ee8fbb227244d25f6cdbd1d2537ae6928dea9613415c76e8f971cfe3dd4604854917de2fac70e8b270c7233e48858e75183630645898a8302e209746978e0523e23eec8538f87195242046cc8da310aa36f46c98db523063d8489a84b51e9a409c7688d69175d3dd63d58ddd1ecb472489a512b8df610cc7478e910c5e44ac7b28f7518122d3c91f922116120ad47968d35162634147974f7596123dd489592211dba1bec2198e8f1d222d3c91f8fcf1bea365c7cd862f1eca2fb471d8b130f561bec2198e8f1852365c58987ab1d1e334c5318f05139248a2614ce9917c230a46158c2d185e43948f28f7d1e0a39dc6c7851d1b5a0a647798e8b1e1a04ec65f896696133dd46fa8b4f247e1bec2198e8f1d2244ac9108edd16122f343178f6517da45bc13b8c8f04ee37d45e68b0319a6439c6be91991d1621bc32e85491df6332457a800d1c1e39340dd8025199a37ca647ce9917c2323c6498ef11cfe43ec437865d2332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fd47fd903320c6368c8538f87195237ec6de8b671b2636d485a8db1022630e44cb8dcb067e22947ef8e0d1fc23a8463c884d132e3b8c3c78c6518e230947569079082e2d52895ce29246e3b747688da72255437e6f88ecf1f36437c76e92531b4e3b3c7cd92371c523b748958ed0a4a73b1c9298f6d1a2e39d2929d2531a2e39d2929d2411e2e30245859253249d3db69208f170b8e3022895d12b1a2e39d2895cd971a5e37c49208daf1e2e30244078b0b249e33e489387a300a63fd47fd903320c6429c79d912996ce42d40898c399e6e41cc74ccc311959322e6a68feaa47f2c5467e915a99db3f541128ceca3a317ac5008dc723a246ca5ffc549179a2ffc664518b9b12436a8e8cb7d1d0647446e751939ad6464a83dcba520f637828a2cd21228941ee83d8b1d242938a66208e28a2af2c4c67e845d22ad491654187ab1a6a2c4c922918b18bb13ac62e5157a2ae3eea770cd771dc1484e69092129c5338a491f8c8b17263a6276aced5247138a691f8c8d1d9e3e6c7b48edd1c52302461c9129247e32347678f9b1ed23b748958b011c5230246fa8bcd1eda3b4461c8ba9175a38745938477241a3ce45a78b031662321c6448fcf20d636549068b3117b2345c73a9215228647dc907913b0c7211dc6fa8bcd0a9233243bf8f390a5a2ff4838921b20e941ae91182770cba4974763906b1f82479c2969228a25309048e04e299d9e3e6c7b68ed1187244ac6fa8b4f17b238a490a920b1ce93db67678f9b1ed230e47b6912b22523b3c7cd8c3917b248549058e749edb054c604512b9d9e3e6c7b48c39225630241208ecf1f3648fc6468f69187244ac6048edd241a3ce45a78bd91f9e47047b68ed11a56345c73a9215206a14b49144f6d9d9e3e6c7b4912b1812054c61c512b9d9e3e6c5d48bad247e32347b48e1d164e3b749068b4f162630e489585551eda3b4469a8e5319fa11748068e432006426c7839223202244ea729cecf1f3630e45ec9215241639d27b6cc390c1244ae8958ecf1f362ea45d68f691c3a2c9c61c8bd91eda48549058e74a25730e47678f9b247e323476e8b4f1f9e44ac8e08c8d1d9e3e6c76e920d1e72394c8f287c91cc5394e7678f9b17b248549058e749c5311748f252239a2e37628e0d1c11fe144ae7678f9b17b236548958b7f241639d261ccecf1f363da461c8c09244637d491f8c8d1dba48dc6d780cb1da234d45a78b131a0a36ec19990df1c5244842a24e299dba48dc6d780cb1da23d347148f16a44748fc6468ecf1f3648dc76e8daf1ed230e46048dbb190e32247e78b4f244640dc7295223a44632cc7678bcb1f362ea45d68f691c3a2c9c76e886f04ee197492e8ec701963b449068f3919f241ac332911e99670ccc86f511f9b2e12a488f8a252451394e91f8c8d1d9e3e6c7b48c3918123b7491b8daf1b76394c91f8c8d1d9e3e6c7b48c3918123b7491b8daf169e2c4c6828cb319f2032c7688d171cea3c5c49c909e9ca70ccc86f50379d6e2d3a61cd23f169e3b3c61c8ec71f36323476e90370b562c4c6828ab31ff6344c8905037a15a3c5c68b8e7498733b3c7cd8ba9175a48fc6468f691c3a2c9c91b8edd1b5e36ec6438c89169e30e46fa903721be0614729923f191a3b3c7cd92371dba36bc6dd8c39206e437c6fa8f1b0dd63b42729d2231aee1bac7948ed1119e394a81bd23f191a3b7481b92231fee2ea45d6923f191a3da470e8b270aba197467c8df5246e3b746d7920d169e2c4c6458fcf0c86171c86c91c91da22acc029856d236e35c47fd90630f120f0c72b8e0f237a2fdc5fd880f1fc237bc78884b515de3984928909d1ce232748dc4ff79e2e345c73a503799f237d45d48bad247e32347b48e1d164e48dc76e8daf241a2d3c5898c8b1f9e40dc73a8f170b8e436482a8ed11fee398261ccecf1f3648fc64692371b7630e45c090de98733b3c7cd923f191a3b7461c8d171ce930e678b8cf91d9e3e6c5d48bad247e32347b48e1d164e3b749068b4f16263adc8379223187219742e38c8d0ada46dc6b88cef0786383c6c78bb9052a3c445778f07213a32740948f791a8639840299063237930e67688d35248a30e45c34cef8cba15b48db8d710786383c73e8aef1446327c84e523fa47e33bc7cd8ecf17d22e4c74c4eb39b16422a910c8b91d3d3286650805299df48fc5f38edd19de33f45a992211d9e2d3c5898d051d6644bc91f8be71ed23b746018df5179a33bc68b8e7521062f945f18e1d164e14049069221169e3f3c31c85491992003470781531da2487428086391bea2f342a48cc9001a3ad457a8def0efe2cc4120901719fa3ce45898ff12286483c91492552262419c59e88151f9548766ec865d1c9a06ec0128dda9d673b1c2d58eb2a3ef3ce48fb91e70a5a4872907cd2919fa2c4c57f8a67241e4764830906319723e1c6fd8e6f142e2c628ecd1d92141479e589827b14ce479a601d12f169e48fc5f38edd19de345c73a90831f9e054c7688c031a5640d45f3920d1e7214b49144c0384823fc281accfd16a62c4c682827b14ce3f1c81a90a1026a2db481d520f8102299c7e54cefa47e2f9c76e8bd9242a345c73a52558b56002492a913aa25f48fc8978cef241e300c894cdf5169e365c8f24c03a47e2f9c76e8bd9242a345c73a51c19c52420a71dccf91f7544be76e923f17c6) (ReplayFast.packedGroup 6 0x38343c7823b0d063092652cca51a6d48f691e8f7b1f823a3c78b8e751a8e3a3c6048f3116022c0c78b8e75165e2cb47478b0b19f23f0c68b90671dba3a2c8d78d971be22c2c67c8f7d1c4621fc5b691dca35f1dec71490d519953cc67988e8f1d2218bc78b8e75161633e47148f031a2e3bc47228e471dba39fc74e8d69053646bc7cd8e8b1d5241047078ea720863b5c66b90e122aa2ecc5d78f791ab6356462a8ffb0d662c945858aff1e06368c3bd83bd19c2418c9248f050f66235c1fb8e71163241d461c8db321aa46449184ffb9f76435483a4f319a4a3a443178f171cea2c2c67c8d051be2345c7788edd1cfe3a2c7548cd716a61acc5928ca9144a21747988ffb1f7e33d455983d91f923df4859887f173640ea798cd250d662c945a98b0b1e62416c55950638f5643546654f31961633e47984b2d965a1cca91ecf7b18123f047478df11c5233e458591c90f562acc86a8ffb247a302467c85c71be24724029906316162acc7fd8e8f0f56435458e8e2920da33e48de8ffb0c863a3c7148be120a23d0486291771a0a342c8905177a2ee0a3c32e8be11b4633e47148f031f0e3cec6fd8d931b6a359c7638ecf20f2332c0fb907519c2122c6a78a191ecd45de7308edd1d161dec66550c599f23fec7478e2924463b74745877b199541b66d78edd1d161dec665523d9da23a2c3bd8ccaa08335c47228e47053646bc8208e0f2479359e714877b19953dee7bd8fc11d1e3c5c73a8d471d1e3a443178f1718122c2c67c8e291ace3a3c748862f1e2e41b469290c51f362f3c5809051165e307c5858cf9160637c47e18b2d1de2418c3998e9d240e354c6b891b70f12395c7698f95096a354c8288b031b2e2fdc6548e331b6a3c52862ce751dba345a836cb0120a23c5c73a8cf9160641b47cd8bcf165e2f7460f8e8f1d2218bc73a8b0b1be23f0c5968ef11c8a419c3998e9d1ad20a6c6d192071aa646dc8cd87891da62fdc5fd8fdf1c1a3e547199177218941b676e8d169acf359c692906d246e1acc7788f9b1d3a33dc6b88df1096a3ad472b8dba99ef33dc3598b531a4a2c2c67c8d051b4e37c47eb87ab04ba3f147be8f05195202fc43f89171faa2e6c5b590b49faf1acc5a98d25161633e46828df11e0643547eb8b531a0a44845594fd7a40e3df4445887f1de6332c6d18b6b20ea3f5c0dd896920c63d6c6da8ca899ef3fec67a8ab30fe23f247828ca9017e1acc5888d0519ee2d4c5b68b731712448481d87f104023f1c7ff8fbea0db3a443178cd71d523bc473f50b5a16642d483683d89b7746bc1f38e949acf3c5c73a8ef11ace3a727fad08b0b613dee6048e291be247243d590d516b2332a6b3ce451c8e0a6c6b3519b863e157474a81bb23353f067478fc11d1e38a47bd8ff51d1e36ec86f912b1f363a447508e8f1d2218bc6f08cdd1cea38a48028171206643548938d2f1b2e33e44ea8ca91b6a3e1c6c98dfb0c861e8c7478e910c5e2c0c6f88e291e062c748e490551de2391c7228eb11cfe3d04842911320f2378c5ee8bdb17ee2fec4078e1720e62c9c7a48383110633841708f6720e9449e7548ef11cfd40166f090051be234bc85287ef1c0a365c8938ca0a00b40145a38d2f19f237c470290a721a22c0c6cb8b1d1de2391c7228e7f210a444c6f18bdd17b62fdc5fd880f1c2e2c9c6b48df11a5e429415087ef1b32429c6de8e0519f23e1c6548dfb1b262d046da9129169a2d2c8138cf916062bfc6978da7168e36b480390091e92022c7ac8b5b16ca3f6c8678a530ec242c27acc6b50e9a35a47ac8b77196e42446e38fdb213a342479f5027a04e33840899008a25336d46de8aff1b4e44a4803902719c2044c5ac8c38a25333e435091291f7940167548ef11cfd3a8679692409ef73a4431791631fe6365c7f88c091d423dea7e0cfc11d1e40146f08db11bc23a3c7148f691d223a2c31791631dc63dea6d8cd471cea420a7e0cff11d2218bc8b18ff318123f047148df11b621eac6cb924e9b6343545ac8cca9f833aa47788e7e9dc733e46978b1d180e3b8c0b8903321aa27543218f3b144a203c8394ee399f234bc6f88b47214e381486886dd1e7628944078c38a00b2c046048b03200a3b8c6978df11c5233e45858fc11e2e47c48538e750fde36c46728fc31a2e419c76e82131d153b8e6f88e291b62472263ccd5518e24162750cdf102862c2c7be8db18f5643545ac8cca9a8f345c7488f2ca0d32efc73ccf6313423d727bdcea91de239fa68dc96919593d9e6b48c3b08fe3d9c24b8f78a1a32c0c12e84890cca1fc486a8ccb16b62d945b390d119ea2d2c68d50d59ef64352804cb591871409e1708dcb096a0cfc8138def175e356c7b750079b4e401c80490b1a16236b42b88e791de53fd65808dbb21be337473a8e8f181240147fa8e8f1c5241a46a38e910c5d351e6048b031b2e34bc6f88e05214a1fbc5858f7d0e66449c5964ff59d223cb468b4fc1932a40cc3d191c91659328667c8b0b19423df2834cb03206641a47e087a31812365c9278df0a24f391c7228d691be234bc8538dbd1b2e369c6cd8b0b249e33e489380531fea3fec8318da316ce32a485a8db5022630e44cb880f235e410475a8dcb1a8e3d8266ecd2f1b4e37c47148cdd21063c5c6f08b1d181248542e38bdd17b641445e78b0b249e33e489387a300a6)) (q (ReplayFast.packedGroup 6 0x3f260368fc8a29335c48a58de52291390649a8c2097933634635816f0d5a2f2472790c69ebb0c7c7ae4feb997a355460f8f1f000e1ddc7698def1fd63dbc5ea8c4b189e38fc7204f719eaa32747b84fc785823e3a8c9c685232542d653f855d1c6e3a7a7ebca0b211d36ee33b8a6322f933de6bc91489ecf35d48a5507987223a7a767c2a5096e3e3263dcc011a9636ba61fcd950c12337a5f9cc3f17e538a663d8e289bf330fc6fc525d987e497291ecc3f247936be61f8dae987330e47144e59987e39626a3cc3f1a8d3f0661f8fc09f4730fc7d14f69987e3da2794cc3f1e513ba661f8ee8a46f30fc91b520b987e482a8a7cc3f229d350661f8d409e6f3cdc7145049987e4122839d0731c513a4661f8e909f6330fc7d84f25987e3c927f6cc3f1fd9311661f8c449f4330fc7d04e739ce638a27f2cc3f1fc93b7661f8edc9da330fc7684ec798e643326b3cd171cea396a6fdd0cb1fd544866da8abd1ee20c4c6614cc5928a33128bbcde11fe20ccc604512d935a44b26f3c277054a386c6f38f02a18b15747264bff8c722ffa5f0ca0b21153ace639869f1d6541b60b78c6d0582381a7a2cf451a52429a82dcc4320f540ee6aa903aa4b337c442d83e724b23e327fdcc711b0e3fea78cc2c122963c647c6503b8eee3904859cbd117aa3faa83fc16f20fd3f266388cbd210d40ae61f902a99eb117487e4fbf97ca459c593519185e645ca815cbdd17b640aa5cacf45172948c66fa8df10f5644e471d4db390fe2db47ea4ead97263ab2877cb5d171e2e248774b199e5e43526eecdf51be2420c72d8de11fe23774604510999aa3fcc8284cd996ba33626ebcc3f1a8d2eae29684a920f543c68788e289c9730fc748517d981245f47258bab22ce375a5f5cbe317b62fac740ce8122f936ae3b881a518ca36aa733cb6f1cce4352883cc3f0f120f0c7f48f11178e3a647f250fda1ba414466b8ea918872f945f18ffc999f37d46f8885515d6333a5c6cb8d170a32046218dd2a3833bc419886071cae2e8c73a8e9d22aa39127a2c17121a93b9e6f08c089eb73fcc60450439d6a410c28b8f5aa1ab2d745ac8b89171e435463e8c7f1dce3362846cd3101163cea71bce371c9938c67188d4997162e448b8504f896e2ae4827500b8c72402a5e4cc6b03263a7a861cfdf1c1a30944494f7392ce0b747b94cff902a33fc77e4c3d987630f425b8fef18d6064c7c64ba59c0a39125c1c9ad16062e0a711cb0b1c45466e46d919a9e9736547a551ad86fa46b2916cb0b24592cb65868b2ca3f335dc8fc5147974a451a60dcc1b1a12430a605cc1b1815432e5ea8c1b219531966328bc91a9130966328bc91849308e6b78c229e2b2c0c78a4ecb9b363b2a671c7d319c5419e2c39066991735546454f099b0e3c22922d2451be131d663a908d1e8935865878d60a2bf02ec8af51958b8e4652596ccff16593fe631e8ff8a3fb33fc8fe506fa0de37c2902cb0f2409390e5878e42a2ff11748bf5105a20a470271dcb0b1c75473e3e991cea48343f4920507ba0f6441a7cfcf9f1ef539467288f3ca1eb1f247e251fba3f63daa8bed17d1bc13a665e98bd5175d3ab67a08e991d5945867148c331876458286ace290af243546e7864319b230d47394f979f2e43d474e8ba52212488a924d249242a3bc474e5249963a3bc474e8f169dc337047704e29987e38a2831c5db16012c965778f1d1ea9372669681b31b9145566b59154991b34b48514b0195222c02899cd0722653abe0d38e5ca43305bc90c504196f64102671cd8518d6436a718d08d1c613c868468e309d8342347604e4b9e42392a90bcce3242d3a5e8468b931d2d3ab68468eac99973abc6654bf5a11a2fd27d3d08d1f4d3ea68468fa8992f423464b4fb5a11a3ed27dcd08d1f713ede8468fb6a04742348114fefa11a3fba7d5d08d1f553f9e8468fe69e8342347a04cd999b2332a8adcb1322b52e5669490a6a2f3332c66c91b31d5e45e465551ef9a6247ba642cc85172a3bc4646917a990b3bbc6428ef0a11b30fc84650f395e243ca7fccb0b0f5638ec6958f0515d63fe27fdc69f2115454e65e91529daf3b4c76b511d9af2361c88e4d5996160dfc782522198da48828f5cd33135e47aa5d9c28f2139410669d8321079e33428d7cb67079e2dac6854ff59fea3d52833cd8718d2436a7e1c8750cce3cf2596c7c923f9322e65e8c8a960f33e47dd4d0b9be234140b890a721723444685822519a22c1c7ea4d3f9a7e2dd4489813d19a13d7631c886f1eba37a46644b019aee42528d4cd01001246a2798d1991d1546a669e89452351315638c9094981b30343224ec99d9231547aa4f998ef605c436e90a71a22343c6688b4d1f753aae0ed91fe9def42741f38d829e13161c6bd8f54a0eb06248d84f0384ee1974726508da11a38a47819075211a38a43218c3116b239ca87bcb751a7643da8c2c95d23093b5e3c38f54a087410c76b8c27984e3a1272ccde11a8e39d48414e319c623d0263dd073187a32b25f9cbcd179641dc6d7d2371dba36ba665c4231995338e5698f2198823c846718bf308663a3c63d8e5919c63c2477b4e5999c63aac72c4c7b98f63e625f9cf090c863aac5f98f409e1332347844f019ef62e245c78f009ef72d746668ccb19b2108a665cb59187e332c7144d3798e230cc5e78bdd1fbe) (ReplayFast.packedGroup 6 0x37d460491391f76344c7974e419fb6069c59c4c4b988243548418de11cb64854065923118113cc686a8f3120ed37b66368dec98a348fc86a4edf9b0e1d4476f4c4f989e314462591cd1c8201a47c24c87990e374279cd0d51a0a2d4c5888f2ea41b33348778cca998b33340039007034233147da524396a6490a740cc411d013e5e6208bdd17b63f92673c87519cd488e9118be71f2d35466208bd11aa22f747f24f6d9b0a3d5a920cc4121aa49048828e3b1811494e1e290d496ab247486a4ee3940243526d8c2d521a93ef641a90d49e7f132c86a509181de43525bbca8321a942c60b890d4a19f097486a4fdb8f5643525adcbd117a63daa82cc0cb1eb13d2e2a48bb09c63300484e4c0b83a62ae45115009973e2e74375860917e92ec65e6900a97bf11dc0d08a22a18b1974862505b9882416a7accf59199a310432e8b031ae22f645978bdb17be354c73e8bb1199a35c45ef8d7d1aa61e247698007200e40247f78bf91f292ec691d90e1221a412c5d890d51586275c7928c6718c232046448eff1e160a3c5d08c0b1cea345c76e8f9b1c6210cc7478e911d1618bc8b18e471de239fc7a58d7d1b12353c7d78bf920b13d2e670921f181244f486e8d251e953d661e1910d1586275c6ed50099afa2fdc81350078d76452a813ced3000e1e246c28cc5051e37ea894cd330116042472f4b41988235e44a78e15212a2f147f28788a1a3357484a4ca199f204248de4f499da63a5267acb530f563df443f8b6d1fa92cee62085c70d66396a90fcd011616487a757cb791d5d34f669388091a79480648e87ab06fe48025d4cc41175146066208d2d23022cec67a4dbb930636ea758c6851b5541567228d4708ba48aa893cbe717b2472c819cc411a0a43543d5921521062d4c5888de118122dfc7ea887f1ef931fe6208c6118fe31bc62250059f1a332a66ece910c5e472a794cc41173e2e746b88f291c6722647194dcf990232246e88dce994f2db47334fb39d2218ba643cc7d190e374a8b5d0d5123a45aa5aecc6d0e123a7a7bdcd351e5d45c68b88f7a9a9335247bd4e319c623dea8bccb5d22f132166428f7aa3a33dec046819323a143a65ae90e8a2f745ec7bd5187a30e3dea8e2cb5d238946ce8d98f7a9ba72d746e94eef9dde3dea6e7cdcf1ef53c3e5ae8f0ea1d743ac7bd4cab96ba32aa876d0ed1ef5469604091a49d73361463984e5218d38ce4078fa6998b191c84e4bb39ad22eca69ecd3d1989460669690aa9a7334e48c04ded979e3fa27b8cf671aea2bbc78e8f70974343543d58ba121063c5c6f08ded1fe13eb66a98fac9c5338a48788c3b1fdd427e74b8cc295ff33e46828aff1e9a24e46f88b13213d3ff658789c91e092eb65e38bc505052ea65d48bad1ed23ff259bcb37167e3df2896c9c91e4d3d8672b84b51ec148e6036908a9df748ec1998ed31d412cee59d90aa99b335ec0ac8f5496772cec851512b9c2e2c9a61acc01213937b68e48c089edf3d546f68f6ea0b7420c6f0905120b5467e147919e9fff425438c8f52a07f311c81d4edb961e214476d4f4da1aa2a0c7a64f3598e21dfc57a81fb1d123cd481189b9198138ae86a81712149472e73a90d502e2472a752ce91210618bc73a91cb9de2472a86fd0d502e234c48525171811a064c8b84ed599f203440408b111f8930866b7812b1ead3c2678486f102b2308266fcbc717863fa2667cd711d2a0f9c84e4ea1973a2e7c7d34feb9a9e353466a4cc19b1613948664e4198de08a4864908709ca3902773d08317563b9a681cef121aa05c473a8e9d19d63912915d0d5150648aa64ccd21043e32626c7cba117b23c5c58587ab1b1e365c8dd4d8f9b1e41cc5958f4108663a3c5d08bd91e2e420c5858bdf04ba1eac6f88df5248a340c4268a631fe233e471d85c7233246f41e78cc115d63c9c7458e73232a2cfc7688edd1b6a3e1c9118e611a3a0a3c7f54d8f96563d042198ba121062f6478b8b0b0f5637546f88df5248a43946818d8f143233046708e3b1f363a847f84d8f97422f6478b88510f562c2c6ea8df113923c9c5a2924516563d048418bdf1402363c6e38ccf1d0638ec7f88cdf08663a3c7488ed49b1f2c2c5958f4117422f6478b88510f5637549228df113923c9c5a28d8f1be243946fa8433140231cc22c90df1f76368c6678cc110aa371c6c68d4f1c123a946da8e2a9b1f147459f8d8f1bea10cc7478e9121062f7c500903f1ffe2cac7a084331d1e3a445d0908317be36d44658c3519f244aa61ace8f1f76465c6d183cf19823a2c7398ed11dba30d46388cbd244633647b78d71223a144c8bd8ef922953ffe6678e3b225540fe6fa8bcf1be243947478e911742420c5ef8d7d140203bc12e8e091ce221547f8903f1ffe3b447968f9b1d16488c6708ef31dda3a8c6a9865d1df635dc4d68da51b7a48e4896878907863b4c72b8ec11fc239f44678e331212009c75c8a231fda329c7d94ea18dd63b42681cd031a9e33047dd512b9fe23ffc76aced11e5a3e6c74592230cba35dc4d68ed49fff2f6466f503f9742420c7f88bd917be259c7698cdf1e5a48ec9114e2b826e3dba86fc4331d1e2e848418bdf19f23fc486f845908663a3c32e8d77135a1bac7158ed10f123b4c7cd8e8b119e338481f8d8d1ffe3a0a86fcdd90dd6351a7ffcdc71d8d379676980072139))) (q (q (ReplayFast.packedGroup 6 0x2fae6208bea9bbb43546208ddc974b42c47808ba4a20f31048835121a2423e6a661ccc31f3536c66d88cfea057310481551c198823c048e0508da19e423287ecc4121f9396e6208e5a9b932ddc6e44dd79e02375a8c8cb77232148c691890d4a26744cc86a4b07960e43528d4cdb123513e667cc90d4a3ff47fc86a5041a0824352879d0f321a943de87b90d4966b2d5459a4d3f9a7e43528afd0b123dd2fce6208f0117e548fe91f90d4965b2cb486a4df9999a31046fc525d9882333492e523d9e02310491e51afa35e43528bccccd22f1458e7808c4122c53aae75590d498bb2ddc7ed8c5c9ab33f6c6ac4d479e02351a7fccff921a9491692290d499d742c46754fa3999a31047d1518596aa4612909cb7724253e966208fa49e5f3cbc86a51fda3fa43525c1cccd170539be8588e6ea3e342c48f851eda16247b258fd0cf163d31d67808c7496ff31045bf522f9e0248ba92bd2571eb1456e8ad90d49d833c0476050479882411a5dbcb77176d35867ed8d60a2db3f6c8b651c99fb64722856cfdb215948267ed9208a40b3f6c90252079f363f6c9034f15999a3c5287dcc4121f539566208e5521a938ee71d90d4a1a7434c86a50dd98824372927cfdb249d390e7ed8e429c47388c86a512596ee44928e1d1c321a9426e7ed909a9c0b42c470251d796ee475a912d22521a946f686791bca3eb42c48fa51dda3ba43528cbd19721a947ce8f990d4a37f46fc86a5199a332435289ccfdb2271471666691c4a29f31048a74fbd9f7a457a8e3d1c721a946ee7ed91baa2d33f6c8b4517396ee45ca852cfdb22b92df65be90d4a2eb45d486a517fa2fe43528d5d1ab21a92e9e6668ba6a34f469c7ac4d41988235028cad19521a945968b290d4a3632ddc8d85183a306435288ad0b12229374e6668dd298f742c47025049988241227ddcfbb21a9331e87290d499a3334486a4ee39dc6331a7e2cfc521a93b0e7618f9aa3f733847cd5077a0ee3d628a1cf011de12fd67808bf49f4f3c047d34f1798823c5a7d4cf011f51325e6668f01192d3ed67808ccd1f693ee66668f011f713ede7808ccd1f6d408e6668f0120453fbe6668f011fdd3ec66668c411f613c966208ccd1e493fb66668c411fd931166668c4118893eae7808faa9f4331047d04fcd9f9a4352779cef31f353da67458f589fcf3c047f34fe598823f92754cc411d51420e6209082a10b31048424e6d9882444a871cc4121c539167808e449ccb3c047324f0f999a3c3a79dd0cf1e753f667ec90d49fab3f5486a4cab999a32aa887cf59221e435268bcf011a2d39ae8678e6a9bab3f6c6ea4b399fb62ce2705cfbd1c153e1e8678f86a17742c485d50b9a16242e285bd0b1216d38965bb8e24a1572ddc85550a996ee42a27becfdb1ef9424685890a69eef494c7bb50a396ee428a850cb7721413bf66d88efc9d073b8c7414e71a19e39c2654d0cf1951397e8678e5e9c133b8c7044ea3a1223a8a776d0911dd932de5aa8cb69cbb2d5472e4e699dc639a2782cfdb1e092ca679f84609e9f2d547a74e2f96aa38ba672cfdb19c9384679f8e109c7b3f6c71e507596ee43a483a51479652451a76bc9d719ee35e43ca8ed6a1df33348778cca99db43545988bd9030a3eec67c8cfd242d44166208ccd18c231a47f64ed19e02333463182c11f712da66668c6118d62e9a6f3c86f1bcd2dd686a8b750a32342a68acd111a2a2da276ecf3f16262bc45bd852f16e21f325d4c7511ff536be7969222a2af455c86a4edb9fb63b6a7cdcf9b1eb143a666690e910c2332a7accf591b5e3c045d48edd220a3b42888d0d51a6a44426b3cd6b1c013b4686a8d051b5e3b447808edd1b5e359c6764ed19be22c4c7bd4ced96ee36bc6cb90a096d343548588b6916ca33b26b3cf391acd44166208d2b1a52441491182411df536be7808daf1da1406e80d921b223239b27e7ca41187936be7ac815318823d640658dae9a73333486a8dc7199645e469c8dd29eb33d646208d971e023b745d48fcf1ed2488c6bb923b0cba26b48a183c31da63c4446791fb18823c047e786090dd636ba8fdced12456398438a91fb18f63daa7b4cc411fb642c486a8ccd1e023da46048d9716162ea47e78f051efa36b43f7887f214a437c85c911523ba36f47688b5115d245e480483311d3e48328a1cc411fb643547808f691812365c5858ba91a0a3f3c8a1864d1f9d450e8a18b53246e33f48198db30c123df47dd8f371da2274443f8da3167e3f545a8911ca28731047ed8f011ed230246cb8b0b1dba345c73a91bb1cb5359e62089571acd2cfe5bb90a11a5a2d3a7accc411e023da476e8d171cea31046048b0b1a0a3e1472d8b53163140ce7ed90d5161634145a98cfd1f763df45b5887f1fa93f3e7808fce9e4f1acc8354fcf98823f6c86790d517523da47e78edd1812488c882924119f2345c73a8b3b1e4e310486a8edd1a2e39d45ec8b311bba2db48194f279e2e36bc5d08df11bea49145758ed11e4e3d6459f8f871a662d3a835d0d51616341467a4fcfa162433c7ed8c4121aa3da476e8c09220a2c2c6978cf923e2345c73a8b3b1f0e3df459b87ef1bb936ce7ed90d5162234145a990f50f9237c46d98f7c969f2e245c790ea965331045918b2921b947ae8678cf923d543d686a8b0b14ce33f487a4f859fb643546f88b131a0a) (ReplayFast.packedGroup 6 0x2cc490a90831bc2416c8378d5d18122cac7a18f41086636547fc909f1bb93d0e8418f4324823d0c5b88d95199a41bc8418de120b62bfc837905b0aba3d0c666899719f2365474890831bc22c4c72a8bab1e8539566048e551ff22cec71d8ddd1e5a368c5758e41232a46f49068db51cc219742ed8d6b1d952bfe6f88d5d15fe2e846048bd9167638ec90a8b6b0866427a5b8cf6917563ab2920cff114c6260c83d4eada33237c468290831bc2302458591c9167633d472d4d5d90de3572666cf4320de3b9c83b8df52106434c7f88f171ed231448568e5a9e2f227c4c1905b247637d48418de11e2e333483d50d3a392434c72d4f43a0de420c6f0905b1e863ab46fa90770cba49042ae90f518123cfc90a8b711afa2f2c6d68e0520152dc6756905b210637847a18df520ee43d4604886f20de49042ae8b130cba3a4472d92151afa0ccc5e58ff115fe381480581091e5a10fc2628bfb241a2de45b88da3001232847308e671ace36f43c483c31cae3f846f78f631b6a218c80f8d931ce13d8e25a8f631b4a220c7de8c269e7f420c58e91a51e2e09047f84b7196f22dc479f8640a1eb2c4c87a89c91eb9490683b8b131bea420c6f08f691eb211f47f8924116260ccc90a8a671c2149066048db31ebb429472d50659da23e32756cf4320de416c8418ead20ca41ec7ae833310de35747f891991ed13d76837905b0cba419478b8b131d2234148418de1181227247ae8f2d2482419478b885120f6416c6bb89ad1a9648ec7698e57119e12d46b08dc720d20cc46368ecf195941a69068d59230e3da4378894f20d23daa6b0d05b2476395c25a8ed3119e354c832907b1afa2f3c3c48f951bde3f846a589ad1aee272478b8851210637848568d611db63da45a28e831dc636d46db80f31ed63c545c18a8b08be309a920cff1248246648f591951b463da45a78e411b6a15746bc894f241a05bc7654ead9e86420c6f08df11d5a2f6490a8e01048236cc6044e0197b2485482d847720de3a448418de11fe22bfc7968e011aba36cc6044e0197b24854040905b19fa11dc32e90831bc23da45128db3195239c46048d1d1a4a34cc6c98277179a38047308b4f0786383c600800d18461cf46644eada0de416c32e8df11e863a448418f1720f635f45e78ead1e2e420c6f0905b19fe302442892229d5b3fc457f8ba102123cb413b886f1d5a3da45128ca11ce239846c98d670786383c80f800d1b4a386c6648efb241a1cf42198fbd1de5309e6138ec29ebb34d47975065a10637845ec921521ea469460482411fe1357632e8bcd23aa3574756c2770cba38147a552239be22c2c8dd4f4396b230e2702cd5315ea3e546fc4affa1063fc457f8f4d1e2d2ec61208cfe95ff2f6479c9214a0df41bc5ec8f39242941be8418de120de302478b8aff1b2e493a57fd0831bc241bc7c28f169bb31c543788f6aa0df41ec199906e982b35546388c14a2d725748b59185071e2d3a837d06f21063fc478b8dd91a8e3d346f88d0516263dea837d07b1d2241bc5e590831fe233e478b8d2f1e762bfc7968bb11c0a39847a18dbd2446416c6978e2b1b3233e479d8db50fde3ab482d886f1b4e36d459585491e9641947ae8af5001a32b475a8f411b96495c1708f9a9d5b41dc5898b07079e3ab42198de91b5a10fc0748ef31c1630e26f4c639201637a491252239b223da47cc8a251dce30e27a1cf4d1e5a3d0c9114bb19be246647b4905b0c7237d42a48df1162636d46978cf91762003475a9224a0df420c7f88f171bc2416c6048ba120de49146d74f439a5e40226ffcdff18fa3d0a895ccf722921e245f1ce57066230f25f2c8d90b623d547ab885f1de92e661478685173144ee89d8be517c644aa71ece3d18a243f289dd17d17ba2f6c895520f9f462cca764cd890f2a3b228fbcb9f173a35c40a980cb1c023aec7d54d498d76191c6a450339b0e40ea91bccf91a6611a479d4cd1969a334274bc62f228639fa709d22b1cc93c2600282291b0e161c6348f09210d3dc635d8f709d1b2c2c4d78f04a28304ec8a08e8d1d252f8665e8be0a0d70f3c8ff4b7f832602347f750a590a2429284fcb2f163a3a3c6a38e751e2e427c5bf906aa13f11dc91d8555078636cc774898321e12dae5858b531a0a3df443f8fd516d63ab2670cdf11a0a351c22e8cf496ef30247a690dca19f35fc6a98d791b0a37ea921cd351e5a3c049214ee98aba486a8aecfa717be3f9276bcd891dad41fe3fc907e9b070a946c14efb96b23ab2798c3211a6240227e7cf011f9d39867808e609eb33cc47ac4ccd9e023f6c6668c410aba35f45988ed3119e395c3c48d531aee3bec6a58c091ed6365c5fc8b0b177e3e548ae8dad1dd133167808cc49d033c047405129a19e44a2650d0cf194133d667a90d499332ddc64c4b55a43e4352757cb551d5d47be85891eea403480486a50e5a1ca43528c0cb7723014156780905499bb3c0466e4f299e0233347944e339e0238ca76aced521a93dee7bd90d4a3d33f6c8f44ee798823b9a646cb7719193e6e7cd8ce10226237c84f4ce199c210cc7098abd1d2d3cd66668f011e6938a67808e289d433c0475050a7a162429a8d2d1a521a9340e7808d02a01342c4853512d9fb644b27fecfdb1ff9472e78091ca99ff3c0477d4c3d9e0230f2924cf01188249228a2cb772289)) (q (ReplayFast.packedGroup 6 0x47ec2ba83bd1d4533be84e8e5b19de2d3468590d4a36734748044e5b9d1e2cac0d08d9b1d2218bc84e8007077233bc5af8f99235e3da46768d032437414c23b8383081e3bfc90d8c4499df3a3c5958aef1d4e0684748862f1a060e0c2078f7924822da68b08ef90772001c43a812b1bb643bc7db8b690b0e473278bce8f16563a443178f1716563a3c748862f19de47dc8a18e9c99df2cac7478b9f173a3a443178cef1d6e46cc72d4cef99de2ec49204cef9d1e3684748862f19de312c6b881a1213a37749204c4b9d423b4c91d8cf5228639fa78bcf1723ee450c74e4f179d1e41dc78b8c4b176249026fccc611889434e0038ea11c6335c47184f179d1e2cac748862f22863a72625ce8f0cba35c4748862f18963a847408ed31812412c7b48d972135396e7478e910c5e396c7478b2b1d2218bc8a18e9c97631aec3238f9ea4832e245c790ea99df3a3c5958e910c5e450c74e51b39b8e46cc8bc8eaf18123a0423b91431cfe3a748428d710cba18247f991991ed2412c677855d0f120f0c7698e7d22ba2ff480d4e5b9ae219746258ea122c63b4c91d904b1cb63da2625ce8f0cba35c4748862f0342182484e80071bba3b4c642904b1cfe3da48428e5ba33248fc66a4b3b9d422cec924508f8ea2423a59dced3247533d67478b311d2218bc740923d21f5377632e8b9f173a001c3bb8ed320a63f9c907847703423bfa747ce8f16633bec2194c479b0e2f963bb8d7517663d9c5f251e198da22e48f04c4f815a37c28d8cf4d18d246c2822c4eb08ba43f2901c997085217148214dab9b8e478c8744e8da10a378c581913b163a27247464c35a29e1ddc61a4db7960642146f18db6a1673e5c66f90b31fcd346e2d08969204136de89d81a7161e3c1459c8db69b7f36fc68d8daa999f3be472b8ccf1be9431658090c5163931a650e90fca0df3f8c83750c79b16431a833d0671af2361c6349155212a468c0cc908aa0cf35e46c38c691eaa3fd483387870c96480a847cd8718e21a7c2998ff4a0cb218459a4db78d6643f2843cc6907223b4c72b8e0f06623e3483c8ed11b16431c8438da31b6d345e68b8c3e99cf339c77d84331d1e3a42673c62f2285477e6b580250536477c8255239997a48e28d1c60723462f9258ed08522123fcc7f88b1d18863aa26b7c745184235bc39a8d5b19cd473e3c48e571c1e473c1989064a39b191c6ba81a1213a2bbc78e8777239a3f8c5ec8d851eaa3d5c847885f00d241142998eb31e8d41163238d750342427457790451df21ddc3048c4e98af425462b90969f572e747d54d559aaa37f43bb8c47207e337c7d5cb9f1f5531262b68d6920f540fe624903ea0f72bbc753800720a637f40e987451bbe3a647d54f219f6642126f0ce910c5e450c73f9084a107378c84191430c5e3a447478efb0865420e73f90849d8335c44e5904a9f673ecc73f51b5978a2f0c8da4bbf96b63e847d58bbf1a963daa75eca9116023af473c4f619ec24252813cc1f204e3b0261fce7516553ece7d9914296572cac61f8d05210637847f88f2120f648545988b111bba3c8483d8153165537766048ddd167633d2790cf2121063fc45978e5b23922cac5978c4a9e43420c6f08c0901962caa8e2ca9f238a332a87bcf3721ee2d3a82dc56508d63fba734c6591cd12ca63a08e8c9b6f36b46db863f16512cae595905b1d1e3c842194f4399fa3eea837cf47239d45d667e9174a0b7420c6f0905b20de3d0c9208df520ee2ec47b4855d1e2e3fc48698c0910de37e476e80251e063b4c8418de118122cac7a084331b2e3b9c83991a51cb648545e58bfb17ee33246d6843f1de60bb48bd91fb0226382276ed05b20de3d0c920907717623da48418de11bea3c5c7f890d3181237e44378cf90aba2c4c5958f410866354c7488e73079e2dec6cb8ee720e6469476e8e5b242a47ec7a68d7d17962fec5fb8f2d199236b421f8b291de61bbc17680bb1b2636f44a78287037647fc68f8d3b1ee63bbc6408c449b273c0c3c483c31da63e543c38f252436364c8948fcd147221b409a90eb1cc247746bc8d892242397a704c52f1c1145ee65e8a0b1ee537e62ae865d001a37e47078c331902322478191011ce636f48bd8d3b20d53c5e6fa90831bc23c5c83990f518120ccc79f92149763366c8418de123323fc45d88da7066630225d8cc51242949068378b2b1e863d04219905b210649048398bb11fe233e4756908320de3d0c9208bb11fe2378482d8d5d213e30245978bd91cb62e849184ead9ed2289475682771daa416c4378bcd04ee46645128cf90cba10cc6a98d7d165e396c0848f3b1ce234746c9890f1dd6330c3c483c317f63e5480f8da5149e122c8d38fed1dda368c69b4ed5a42a2c440408ed51f763f148fe8ca91b461dec6db91fb1a3a34cc7398cbd1dd631c471a87891da6447419c8dff1d8e3bba5d8d07316563d042198d9b2106378482d8bb1181236cc90a8da71ed2416c8418de1176230246d99215179e354c91d87891afa3e5472d8851161637546f8912d170614747794da7a0b6369c6c790d4a483420c9208f6916e241ec66692411ed22dc483d852d1d5933364c18ff096e3416c8418bd914c63fc48cc8df109522e82920d06f20b6420c6f08d5d181249045978bd914c6396c5d092311fe14906841907b213e260c7f8509fa0f6) (ReplayFast.packedGroup 6 0x368460f8ebb1bf247ec8798df11f5635d470a871909e6379484a4f539ed23d4c5e68b211ece427415a914d163a46646f84f539d1e354c748862f1aea30d48b18e81183e30248da8e8f16623a443178d75186a3a046048d531b42307c7d58bbf16aa47ea6fdd07721e647ec5df8df91eb22c7292ed14f034249743bb8f1f20e549765819085188618240a98ff3165244ea5f9ce8f0e3237c483b8bf309e64972692ce8f1d2218bc7408c091b423eac4f390f111ae2c2c7824df99aa636243058f550f0e16c476990b319ee37e272fce5f1a4a37ec4eb8ac3195a39ca6fdce8f179a35d460f8b211ece427415a914d1be22f447b491991639349669289d7158632b47394d259d1e3af47b48e910c5e35d461a8e811812354c8b18c1f233e46d46fe4e5f9cbe275c5618d249cbf3a3c5999027056a3d6458e4d25995a39ca813ce8f187e2ccc6ba919f20ee354c748862f186a307c38c8ccf212a00143c48ed3000e3d9c15a81cb1b2e2c748138f37234a450c7228cd71cfe349475485a718be33e472f4c5f966236d40898c5ea04f30cc6c38fb718de42ca599ce8f1aea467c83b8d531d2218bc61a91631d02307c6048b331aea467c6fa8d53186a307c6678005204e354c00387771da62c5c7ca8cf71602311479e8d870c1635446fd50279ece42741f3904b0f123b4c58d812d204e32ec7aa86f10a663d4a599d1b51ed12c767478e910c5e2ccc58e4bd1979a354c6ba8719212a2d045e89026a29b354c1f3857d1f724532590cd53000e1ddc8198ed31f2a33dc6224c5f9eaa36248fd51b596622d548cc8c5123f62efc66a4dfd9d1e2cc46ba919f1d7a3da4748862f186a3a046048d531b42307c7d58bbf16aa47ea7dcc7891c1e3e547f48c731f7140ce6389032977f36246a68cd91bf616c275ecd75186a368475d8fab1d7a3a3c748862f1d023024587894f1da633dc6cb8c471c7e069c7824ebd825a001c7b38f531d7245847da4c479752311a75dc94f1aa635d460f8b010de22a443c48ed31d763af44678bbf13ce337c6388dfd18e631c46308a9103f646d45ee850b1fda3fbc0dd8c5b18be2c041e18e7d1bbe15b45904dfd8f122c040dd8dda9f573a3c748862f19ea2cce8a18e7e9e2f3c5c8d98b32971b3c3c6448b8d1ba136c65988db50de2182c6d88cd4a3673de48d98fab02a646ca7d5d2411d1e3eac6fe8bb3056a3a847138dbd1d2218bc6ba8f671b2e417c7cc91af1ed23d2c83b8b13160e450c73f90faa0bf3a3c61f905f1d2218bc8b091431c8a325c73f8d231b0a43ec7aa8cf91b6a32a28d9ce8f16622e7c5ce8e910c5e46cc6768f7916d246cc772924099db3eac7408fe720be302466391fb19da371c8bc8b79034e48fa676cdbd248217bc6ba8d8917ca33647648f52a47f2dbc65b4ee59d1e2cc40d08dbd1aea3b9484e8f6915de466478e8cc7247e3c848fd8cd516f7362466c4b69a3663de49208e8f1d2218bc58991431cfe06846cd8d75213a001c1dc8b6916be3e648d78b7b1ed233b490d8609224d2da67478b2b034235d484e8aef1e3a3a9c3bb80071d6e366c6de91611e7a47d47b48cdd091a2da279ecf551e7a36146c38fef0bda31128facb310c16443a8d9ce8f187e3a443178df11ef246cc8fa8d75248147d67478b2b034237c46cd8e910c5e4274003877715de3a9c8fa8e8f1b9a414c72790771b7a38bc5af8b7516c64864747847720ee37c46cd8bc1165637c46cd8ab919892f067f68eff17820e0c5da91270de239e290cccab2432332a717ce8f165641dc6f88d9b22c249045d48c45157233128facf69091a1b749208b69239546ce7d58dfd17662e927bcd2410d76191c7cf4b698706103c5b48f78998b472c20788751ef138fe7278c4518c631847c6920c96673c5c6de8b3316563a3c78b8dbd1d2218bc23b81a122863a746b8865d1c7e0f0c7698e7d1dfe33149204b339d1e3a443178ea124923b4c59950c990ea017c7bc4db19b6247ea78bcf17219233ac8bc91b31d1e3a443178ceb228639fc8bc907702a63a847138f4b1ed247d415a90faa1933c5c8648ba71b8e45e45bc8b6f1c5d46ce6e38b7916de38ba675ce8f1d2218bc67591431cfd33ae7478ceb23662cac7478d9b1d2218bc0a98fab1bfa2ecc68151b39bea054c7508e271e960ad47b4919921f533ae5cf8b9d1be233ac8d98e7f1cca2ecc3bb81531fcd46ce8d990a71a3a33ba8d9c2b521f634bc8534ba79d1e3a443178ba7228639fa5d3ce8f187e4324748862f174e2cac74790c91626366c5cf8b9d1d2218bc8d9906b1a0649045d980070eee2bbc1dc8fe71d4e396c8e691c6974f2f7c7b48ba7248235d47724ba79f5637f45d990911a4639125efd15b1a1e429a772c4770342427400390531dca2bbc78e83b90eee37d45d48c451572199c6058bdf174e31647b651c79ed22de43f291c6a0d72c4c6828d1520d547367478b2b03423a4431791611a060e0c2078f7910ea04ac6ed8ba70ea231fc8e650c9a192489c92050c99d1e3a4431790c9228639fa864cdf1236633bc8be8b0b2172365c3f78f7ca44f1aec3238f9e99df37c46cd81a119de3a3c59581a120ee37c46cd8e910c5e2dd46818383176635a4207877715de3be475392271ef2356c9208efb1d1e2cc48b0887502560c4c6ed8fb7198631c45d490c919823da43568c390712)))) (q (q (q (ReplayFast.packedGroup 6 0x35ec378894f23113fd66388d871af61bc43a88ff4987f3da46bd8d9516162d5461f91fb1fd605647b54dd79d02458c6eb8c091f762e2e6809076a1db2c4c6828b331cbe490c7974fbb9626455c66a8d2b0c7a470a680cff9161630fc66a508b9b0e31c47e4908b23f6368c7488d0116223eea669c65d1af2253c82587891ff6376c32e8d792096395c25a894f0f123fec1e1855d08ee0c7c7748e79081e14cc72292131e6d397e599862f1cbe450c66990ed17162e446e78d4916463ecc6218e311d3a46cc6758ba69c63434c7188ed3241e1dda72fce5f248131265d98c49000e1ddc7278c3c9feb1a7c7fa4e5f9cbe1aec3238f9e9cbf35d472f8f171d4e40cc5958b6516ce0ad458e8d2f212237c2595d0331e2e397c7538dbd1b362cac8198f171cbe3a9c6de8b330c5e0ad458e8c47168e450c73f91f11b32414c3058cc723f5414e8298b1319f22c645a990fd1b2e46f2595cf69091a2cac15a8f6923322c72595cdf120ee2cac7ed8bb2a1232c4c8484d2f966618bc61a8b1d1a5e2d1c6cd8c7b1c56366467c8b0716962c447ec8cd71a1242c491783b917653f6e0038e4f16ba4832623cd2f166618bc6f89077188e3f6c6da853319f2450c6548f3b1e6e39fc8cbc08121f940ce78b8e5f1d4e2ccc3178d75186a3a0460490331cbe2ccc3178f171aea30d47408c091d4e36f48b1919716be2d945b385191f0e450c73f8d23163a36c46228b371bea2c3c6ba8c1f1b3a331c7a191fb21fa36245df8cdb167233647b88c111b5a16c47f790db217131166ba8e471c8a414c84e8745000e393c6228c6320093e1e6ba8c351b4237c483b8fc10de22cda8cbce5f166618bc78b8d75186a3a046048ea71b7a307c8cb8f87163a1bc45d28b330c5e450c73f8eb718122c3c5a38f8521fa2d4c58c4ba59bea2e945d980070eee2bbc58b8f1d1eaa3cf46b28f94a32f397c599862f1e2e35d461a8ea71b7a36846f890771f8231ec62386f11ce6465c5d250339ed212348198b0f0532365c7825033966618bc6ba8c351d4e36f460f8df120ee31ec5d28e471766001c3bb90331c9e38fc83d8c3d241942e65c68cca9a472c3c8484b37966618bc63d8ea70a322d7c6de8ba520a62ecc3a28943000e393c622900598c22e348024fdb98f638ac6cc90529f0f2c3c5a38b330c5e34bc8a18e7f1e5e344c5a990fd0b8e3e1c7ed8b36a32f414c3a28caca1230f3c5834ea79d4e4242623cc31188d3a9e68782b51639343e6979008a1232ccc3178d75186a3a0460490911a1e3a9c599862f1aea30d47408c092122343c8cb8b330c5e35d461a90911a5e2c7469190b91b32307c3788e4720a642746aa8667195a39ca8cbcf69232e424469190b91aea2ccc3178df1044a1fbc7238b0b213a48248ee8ce5000e3bcc5a88dad06fe393c89f920c9d4f2c2c8d78fbaa0a735d47238e45213a001c3bb8aef20a63a9c78e8e991e7a3f945e28efe9d1f3a3c7904de19d1e37827d9ce8f1f6639b289dcb03227530fe7478ce1187d415661f8e8f20a92cae5958e8f19b93a467478c4121aa3a443178be71de239fc5ec9215222639d4604920b243e3a2a7acce8f1eb1472e8e58b2aa1633a3c78090b118823a92725ce8f1c952e965d28c3e99873bec6614dd7987e3a3c6eb523d966248f272cce8f18823c0472c4d479d1e351c61f4fc1966231047808fc0a45f48bc61f52079662481a89ecb03227947ee59891faa0ef3a3c83b4e179606385a599ce8f1d213a7674e8b2a99a73a3c6694ef396623bca7b4ce8f1ed139167228c3ea21f2cc48874e479c8e30fa75ecc51215a43f2924ce8f16563a4431791431d39397e9208e5f1e2e492435d86471f3d49267478d751b7a3a443178c3524923af45af8b6516ce2ccc6c28e8f1aea307c5e68b211ece427415a8bd1229a2c747b491991be136166c28e8f166241dc6ba919f186a307c38c8df9199e42548fd80050f123b4c0038f67056a072c58e8d5119f6433c714852f18be3bf2599ce8f1d7a2d9c6de8d75233e3a443178c351d0230245998cf71aea30d475d8e3b163933de7b48cf71d1e3a443178d75186a3a046048d5322c6307c6cb91b51a49361674782b51eb22c7267bcd531aea30d460f8c3b19ee45243c48fef1b0a31cc8594ebd9d1e36f475e912b204e3da46fd8d75183e2f34590909d056a483458e8c6d233249626fdc2b51eb22c72895cebd1b7a2ccc84d8e73241a44ac656509b9aa635d461a8c1f1b0e31c4859909a9d7b36f475e90271d1e45847b48dfb1f3e3a3c6a98d75186a307c6c2909b216631cc15a8f5916393af67478b311d7a36f46ba919f1aa63a443178c351d02307c6048b331bfa2ca458e8bbf21ca47ea84dc78919ee2f926fdce8f1aea307c7b39149000e3114769903323f241dc8cc8b1ca04f35d460f902717a22f345908f669d7b3af40e58c389d7b3a3c6de8d75233e354c748862f186a458c7408c1f18122ccc6fe8ebd236a3da272fce5f24821aec3238f9e9cbf3c5c9208e8f1d2218bc6ba8c352492397c6fd894f13ae3da46cb909b056a072c58e90f1144a33e43bd8ca91f763444668509b9d1e3a443178e811812426c7478e910c5e3a046048d251d56076c5878d191f75426e84d90769bf72cc47478e5f16be354c6ba8c35183e467c6fd8e8f1aea467c60f8f531662397c5af8d75186a) (ReplayFast.packedGroup 6 0x31046738e7e9883492462089d71586376a620d0771be24924599862f18822ccc317924916c235e483b8df11c2a1c642e884f3212a2d041e18d9717a62f54788922b175e39125b0cf691be22d8471e8b1d23f21e24769914f0f0e3e945bd867723f634fc61c4b61a49237c4599862f245639145b08f6c9883332c5ae83310c0e395c8fc8c41163a38f49154c4198823c0488691551d7e2e8a843cd7923f2425458e871923323da2634c93918d13c2678489d71586376a784ce5f1e12421c73f8b330c5e450a843cd911666397c68b8f2d2486421c71e8b1d23f21e248a78fa50cee341a843d087166618bc9158e451b8235e414d91550f120f0c769914f0f0e38946ca8f4d20ea475c87e8d9f026a2c548d590c1226647ec6ad8c390f2a3d52712cb1d16f647ec8d590fd12ae389433b8b591871421e8438cca9e133c246738e7e9e1337d47848e570662464c7848ed30f0e0f0c80e8e7d0f12453c6fa8bcd1af2354c5998d171e5a37048328c6718c630ec64490991f2a358c7aa8f5710be3bd414d87d11b3e43a48518fa51a56341c19d8b1ca0cb3c24769878707863c4472b87891bea2ccc68b8f2d16de41946838eb91fde365c5b790651a0e37046bc8b330c5e43a47648b330c5e30847e48e4523f6087c8374ec99bb63b248fd8d6f23563b5c722519396ba332a76bc21f21f941be8d590fc9e1335e48fc9095163a1c648cc8f68a1d342a48eb90e9163a19dc6835087966618bc72f8d171e5a48ac72291551cae0cc48438c6318c23e32843cb330c5e397c68b8f2d245639148aa8eb7210e4554769878707863c4472b87891e1236ec5bd8fed20de35bc7f75087963a3d3487e8b6d16b22c548d591a5210e376c61c8ed723f5341e5ac8c389c7b3d346344bffa4823a445f58b331cbe345c79692490c5e2ffc6f88b131c7a450c73f8b391ed2253c5998e912492397c68b8f2d1a0e2ccc31791431cfe37d46f891931b5a069c4e4812904123bcc7fd8ce3241a39146368ee1230538f69248e3d13ae2b0c6ed4e3d9d22420c9248bff1be22c4c5998e5f1a2e3cb43178e3d166618bc89d91431cfd44ee748908324922ffc6f88b131666397c68b8f2d2276411c8c94e3d9ed238f48a18e7e9c7b37c49248b330c5e44ec14c8e3d19963dec6fa8c6d1be236748aa91c1239e18fc74f4f7b9c8a32647bd90fc96730a6459c82991ef52ce659c90fc984335e46a991550f123b4c3c38c209ff730c47fd878920ce48325f5d083166618bc6048e8117d63efa7bdc45d1e09341e6838f7aa08f37d46f89249166618bc0d381290412332c7798c6d23c63b848e09183963a326431e918321f9464e599862f232645543c4914f208e3c128c9ce45193243f422e8f0497ff420c5998e5f1a2e3cb43178bff2326253c7b48b4f228639fa8c9d0831666345c796862f228639fc89d905523d236b40d381291de6464c8774bff96b2420c5998e5f0c5e2ffc5c691431cfe41547b689d71586376a5ffcbff13ae2b0c6ed4bffa1062ccc72f8d171e5a18bc5ff8b331cbe345c7968feb20ee31c46c38c311af23fec847869f1fea477c8d18c3920ea2c727f5cf691b0e41dc6bc9083166618bc7f58a5b0f1216c484a8f551a8a05648a191fb1cfe2d5489d4bffa286378473f913b20aa4554769878717fe455472b83311da61e1c599862f228639fc83b91e31996376c7e1860b0a661bc48fd8c39210a218483a91911fe6438c5968c0899c73c3c6bc8f37241a14cc6718dd3170a37440958e511f8d390e8418b331a2e3cb473f913b20aa2d3c7b48eb722aa1e2472b914f0662411c7218ef322ae2c3c5bc81a7237d455e665868500ba3e3a8f4cb0f23d2455c87e4b4fa2760a6458791e922ae43f27b6d0771af2354c8aa878907863b4c788878718423fb443a8d6f1ed930868a78d8718e230848598d7f1fdd2ffe7b48bff171541565998d171e5a18bc89d8e4520aa326487e4feb98e22ccc317914f24723a048fd8b5518114266470909897ff2dec5aa91fa9edb3db47f75101a202383c0068b9d173e1e247f383c304ee19745ff4e919d223fac7dd8b4e9d2349045cf8b9d1cbe3a445ac8b330c5e375c59d8b330c5e35ec72f8eb70aaa2ccc31791431a8e3a3c74e89ad2476334c76988cf187e302479c8fb29af735ec83b4dd79cbe2ccc3178dd71cbe43b475b8b330c5e450c6a38e8f1d3a334c7b48d0118123fcc7d98b1f143a48aa876d0ed20ed3a466f88e9116e619744d6923b0f120f0c7698fe71cfa233c3c384770aaa3c2c8c48fa31ed22dec8fd8b55181244447d94fbb9bea2f346f8886f173e2e747dd865d220209dc3c483c31cae383c7f38e7d001a2ff46008f0b1992407c51189b108be316c88e8fb09f772ccc31791431d393fae9208e5f1fd64404707800d07862e745cf87891fce09dc32e8d051666490c5ff907716263cba5ffc86f166618bc5ff8bcd1992365c5fe8c010e7a308c6a3922b1c893fae599862f22863a72628d19918a23352888d23b1da61e1c5bd91fb1b2e46aa5b9cb330c5e450c74e4e919d2219746f88b131a0a351c7478b731ed2466466a8ff322ae30225b9cd791bea37c48258e570662478c9068b7322213a46599862f22863a7284cc2111b9d35ee2aa8d7b22863a744d6923b1da6233c3c3918921323a446cb91aaa13347ec0ac9098a313)) (q (ReplayFast.packedGroup 6 0x371c5bc81a716de32da6dbcdb7166618bc8a18e7f1ed23af45f582b523322c72667d1150fca29446534db79ae236dc6678719241a176c26290951da6395c0038331213a216c7c74ccf9b6e2fac6678025166618bc8a18e7f1d6e3bdc8e490ca999f48342ed8c1f1aa63adc77b914916363e547f64db7966618bc8a18e7f1b6e39cc5bc8d71222a371475b8ccf195a3b047698007213a365c2798c8b03963cdc8b589490cb23bcc65b843f1b7d322e5f58b13034e3c126dbc025186635c461a8c1f1aa63adc77b90cb1b6e1c6484a8fef9da6001c8a58fef18df31bc6c590b2a1973d248658fe3004a30cc60f8d71163a43146458ed3000e452c4f38fef1e8e31bc6c590cc9eef3fb457a51f3a22a365c8f94e0d995a39ca8cbd1a1166618bc8a18e7f1a2e3cb48cb91a1166618bc8a18e7f1a2e3cb47068beb1eee420c5998d171e5a383483b802518e230cc6e3862f228639fc8a38c1f1ae2354c88a925d186232b292ed25d1f562c04548878907863b4c72b905b1d66337c85992391e22233c8398fb71fca356c8fd8c9d19462f4c5ad8f7f1546330c7224f77a39200946198b330c5e450c73f90c50f122dfc87751979ed2465c6e3911514a248045f582b5163a34cc2348f771a32365c735519798ea47148399115232e30cc83b8c1f1ae22ccc31791c9163a18247408e1d16aa47ec6a68cbd1aa62f548188fc9072243ba70ece1d164e2f1c5e18c7919fa43ba8cbcbeb056a2c7491b91971e4948069009114a393472479390fc98eb30c46564e0da0ee1a7c0128c71186635c42a48bcd0e3242543c48e0d1fc6416c7599239215e1e3a8d0cb331a2e3cb48d08f6918ea349c9069149195a39ca8a4cd71054a45246ac8be31ded35664e58d829a4f3da488a8b330c5e35c461a8e811a4e29441bf8ca69a4f302488a82b51b2e2c74792ccf91e4931d688a8b330c5e40fc7228c75222a349c599862f1ae230d47408d97222a356460482b5163a33e46544c7598ea0e448774c75a0ee31c46b88c35183e354c6e28ef7216648e46c58c751e3243ba77bcd710f121ddc77b503f983e35c45d9903f233d46865998d171e5a35c461a862f228639fc8a39077234241dc6b8802519ea30cc83b87891da6395c759800722963eda67ad09516021c6467a51a19e9239148d08e731666345c7968d71186a41dc60f8d53222a32b461d81bb13963b048a487891da6383c7f788cf000e31cc84e8cdf21662fcc7d48cbb1b1a3eac5e989e723f62a447b58f371546252466151a1a41a31b48f185db066249648d04cc39986494c69e4f4997660a6c7a48006a33b1a7c01285490e3246728d4d1a923f533f60c9808d1f6943266b890c899ab351c66a8dc7166618bc8a18e8f1b2e39fc74e90d323ee3b4c8db8f6919fa301c6048cd723ee44549278ea90c12485c6998e2299ab3354599862f2286351c7478e9d1dd23da48fb91151e72301c6049201241a064c0468f9ea40329449004cfd962233f45a98d05222a3c947ea91f7181245f43048ff29e4b34cc6544ee98cba35c483b8b9f173a15748db878907863b4c72b8fdf1c1a3f8c7f38e7d000e068423b8f1f1dfe2ff477491191e4a3094638869f004a48e475990af1f6e08ec64f8c0c99ab365c66a4e239cda388c90b4cd5966618bc8a18d471d1e39fc74e90d323ee197476990e1236e48ec7b4911519aa34cc89e8b0b1efa2db443f91dc99ab445466a8d0516a633f45888ca91faa44f266ace6d19aa388e6048cf91c453f567be8b6d10fe3f52654c4691951445688a8b331d22397c9218b47228944567488b331cbe345c7968d29222a313c6cb90a09af32d1c7974b399a5239bc6348c4f214145165898f2ea1172d1c6048b0b1e5d3a465998e5f24863a448459249228a2ce49208b330c5e450c73f8d171e5a371c6bc90871b8e2c52843cbad210d2ce68a28b331cbe422c68b8f2d24923a446e3924317d62c4c599862f228639fc8228b39215642a47b48d1d1a42367c72291b1208a42ac68690a922e647a487e917f003232128d8c29b20961e248d883c2975b0f0c73e8f110f122ccc3178d97215642a46908d9f1c8a0a6c5d64e5d9a5631a48555087a10e02546e38e5d24192c566cb90ab22e6343487e8b151e5d46c67888e7d175b3a645d68fe4990b04d47ea51459666397c8458d171e5a49247488dc70c5e37c48a28c851666345c7968d792362371c6f88b330c5e450c73f904522e642a487e89d1161a3df28d8d1b117d532166428e7f1c8a35ac8d88beb208a45cc85590a921fa04d40918b0d22fe43ac5cd91dca36341dc5e68dc71be245146a98b330c5e450c7228e7f053646c458e8e2d0f120f0c7888e7d1b2e42a46cf8e991fca2f146ef8eff193e3fbc6bf8c9b220d422e8458b9f173a3a446e38e5f166618bc6f8907717fe443413b886f2202351c8a28e451ace1e247698e0f1fce0ce4006852d1bfd4436886924097ff2ccc31791431d39422e72f8b33248634145898f2e9cbb2de46de894f1cba1f947b450c98cba48ec8258c511ed137fe70d8dfea21b44344eb8ac31bb544366e38df11cbe2ccc6a3914520ee2e7c5ce862f221a1e247f38477221a0f0c73e8f111cae1e246bc865d1c8a0dec2078eff21923fb45d4908a9d233a449248bff188249046578f08988332bc5ff8e5f1d2249045998d171e5a) (ReplayFast.packedGroup 6 0x31ec8d091431cfe3af47b492051de601746cd91cb1ad23df45c48b8f22e22ecc5cc8c350eee31248824bdfa2e2468488a8df518da2e7c5ce8d3117be3da47be816f1d3e0cc48128bf52176331c0d084771b3247ec5118bc905823e7a77ccd471d6e2ccc31791a1222a450c73f91ed1ed2366c5c48b8f1e7245c47368c09239648145d98ef31df20a5409d805d1d613df63fc88e91bb5391e8f78c7b1a8d402677c8bb3239531ee599862f234244546f891431cfe41dc6988d9b17122e3c79c91711cda302486f8c7b2396402458587ef1c8e35a46de8f7d19ca47841bc8d06a3df44548d091ef21dd318e6a98c6718c6381c1988e5721a240ba71bc5db139638dc83f51a1a3422c34599862f22863a726f3c2771bce38d47bb8e1a961b34145868df1162634d47974b0d961a420c6c891151b9234b4855811709ea007c7878ccb1a0e354c599862f228639fc6dd8b1d18d242849158d9f1c8a35ac14d91550f120f0c707914f1e2239f48608e991ab6355c7f290b31bbe31ac76851559ad60a6c8aa8d830722376a855d1151a5a365c8554b0d9a0a34d48418b0d16263cba586d1151b9241dc5868117003e3c3c6658de71c6a376a586d1151a5a365c8555083a22a420c5f58d2d176e339c73f4bb7976e43f48228b0d2385420e69a8d0521062c4c7975083a10644546e490772302445469681171b2e42aa8c0d1811b8e13d400f8f0f1b9e332c683907924763a3c7b48da1222a2e2c6048c071fe628747925079917231b43c48e57066241e49108f9118a63fb28c0d1151a5a365c8555083a22a37246d09083166618bc8c08d351a0a3cd45898f2ea3032fac8c08dc7022e007c7878ccb0bb6478c8a18e42a3c7176c6d0907723c60cc472b906322aa2c7482a863d1c2639fa8c0d115166618bc8c091431cfd3cd688a8dc920ee197479a811709ea007c7878ccb1a0e31b42ed8dc721693cd688a8d2d1b2e42aa8a0d14115ea3cd48618fe31d662f8485751a196b246828a4d149199547168e28d069e1f321c78750f1a1e2452490651a1a34240a48d08eaf1a8e434c76990c89d5f2ccc31791431d3940a69248b331a2e3cb46fa8df12052371c75790131ae22ccc31791431cfe457462a8e730e32354c8f98549179a371c60f91150f12383c7ca800d20b6332479b8d97056a028432c9175163a3bcc87e808b05da3a0a8f9cec11959404e9068193011a3e7a757cf691d5e2fac80991f3056a2c72814cb331a2e3cb46fa8df120523da46ac82b523322c726accdf11bea2ccc68b8f2d20523da488a8beb1ab237c46fa8b331a2e3cb48148f691fde37c45f58299222a29446534fef9fde0e448774fef9aa635c47f79095207e30cc5f58f691ae2307c6a991652296454c5aa91faa297001c8a589511f6a362c7d78bd5183545966388d4522ca3bdc52d4d599ce6356414c8a51194d35669068d59054a32b26acd20d18da35643c48e5706623b3c7c68c631fd93566739920d1ae235646564eaf9b8e44547579013a41a064c0468f9e9ec343bc8cec193011a3e7a757ca511d5d315638c8549179a30c4012869f18aa46747b083c31c1e2394809800d231a42f28aecbeb22ba2fac619802518ea2fac6e38b79034e2dbc65b4c75a38a31d483990c50f122dfc906515da2ba2fac6e38b79034e2dbc65b515da38a483479b8c6d0bb605bc0c990c51cae383c1988ed11c0d431688a91eb21893fbe6198c35183e3fba814cd711aa640a42a4871922ba39cc7db8ec1195940a66b88c35183e354c8148beb034e2c4c6cb8f04a05340a46b88c35183e30cc63880250d3e4574548916523f632f48a9923920764224096914b2046431c3c484e51ffd40a69068c6d0bb6478c19886071cae40a46f78cdf1d822c047ff8fe51fda45945eb8f9523f6107454a84291d093ede5e68c1f0f123b4c72b8e0f1f2a001c006909d229633247db89cf207945766b88c35183e354c6198025212a3fbe7f78788a1a7434c7508b9f173a37c474790c90f120f0c32e8609034211dc73e915d18a23bfc64f8f6917fa33f42ae901aa19337c474790c8a3432ccc8d08d4719aa2ccc31791431d1e3a746db8dc71aa6307c5cf8b9d1d6e47dc32e90c90f120f0c58d8fe71f2a18245bf8c5117fa3da42ae91191de646149064db79d1e434c76990c8a343345c9248f2d234236dc59a8e731f1e333c6e38d7121961c648c28cad1de606ec62b843f12d21e2472b8fdd096a3b347498eb702f23602865d20d032602347cf4ccf9ed2333c9068193011a3e7a7c7cdb717d63e3c9068193011a3e7a8d0cb331a2e3cb48d090cb23422ccc68b8f2d2402465c73991a11b8e41dc5998d171e5a307c6b88d531c1a2f3465689cb1d8247543c480a1070e10147798fe91e6e1e6c5a886cd196d38368cb91a11666345c7968beb166618bc8a18e7f1616383461d8ec10f12416c79b87411b66429487e5201a41a064c0468f9ea1973da48658dc724022fac8f982b51639432e9068193011a3e7a59acdb71ae22cd43c490cb18aa3da48cc82b51639432e599862f228639fc5f590cb166618bc8a18e7f1b6e2c4c5f580251866307c6b88d531d1a365c6454e8da38a31d48398e8d139242943048b0121fa1e245338b7f18de34e2865cebd1ed131560128c54966b30cc6e3905b16fe483461c8b6f16693bde91c91fa9f1f))) (q (q (ReplayFast.packedGroup 6 0x376c18f8fcf209d376e7be8ddb220a32f47eb519da33a43ba920d2411b8a2de46fa8d750cce32b46de875120d639ca6bacd751bea2ccc3178d9b23ea443c8e58d89164a2eca5bccb791a9e46845ec831f15722f3c66391fb14320b848778f7d18da05bc83f84b70c0e260411f90212186410c9018e0320320a547c4831b1949353e6a79241a2be49026a7cdc523422de43338d75198e353c8fd4dc59b8a3de26a7ca191a9e0b843058d891edd2de65bc90ef22a646840b78c6d195a28646a790411aea0db41fc860b2315410692090411ce63df48bd5153998e47ea8bdd15322f52de65898b79175245848d785191c314586656916118e12ea68af924098e339cc34f8c711aea2ea46c387510eee2f9484490070c8e408a6b8c0cb0dd63f025fbcbf7249239648d08d711f2e1e248f78ec11a8a315a8f7cbdb17ba46848f78f970f12350400390491f4240ac60a8bdb17ba46846b88f970f1241248158d4121c2306c74a8d45212d30566fa8c1518ce3ec48288c671f6232b46b88edf2096009492084851f923c7c84e91fb20e6365c6e38f610a5e251473450519ed241448d08d711a82001c8038ac31f6a191c84d5051a48241447b08dc70fca29445b78f4ea0a346846b88f970f123504003909d1a8a121484b4d45a3423e5c52d80cb0dd6351272cd1a11cb241428f7cbdb17ba468483b8df11f2e1e2452d90491f4240ac6b890e1182a3b048f78c5697ef351c8d08bd9166618bc5fb8fed165e2fdc69b8eb71eb22ccc31791429eb339fc7ac91a11d6e46dc3c48fdf18ca0f0c2ae8b130cba032c82c8b330c5e458c8bc8c3b03763ca488c8ef322d6452490291c50bd6429460490f10bd60bb45be808b021244a47418ccb13a63c3a878c6eb1fe547168e290f0a40b2cbc86e9205181145e68d091b71da61e242ae8b13019641646b88b330c5e458c656924122f238ec86b91a120b22de491f8bdd17b63b4c719523fa0e619648c3923ea1af43bc88290d71de647ac2f59129214a3d6a8f5cbdd17b638cc8394e3ba3422cbc6569059248245e406590dd1812438c71d91eb079e41cc8b08f289eb33da47ac913d215a438c5cf923aa27b46840658d71166618bc8b18c09227a3fcc5cf8eea9a6f46845fb8d371ed21bac0659059166618bc920923d166618bc8b192371fe630245858d97237548f691e91431cfd3fb66f88df50dd63fb47b491991fe230c48d08fed1ed2032c599862f22c61bac8cc8ff3215a3022618cea9228639fa7f6d1a11afa1bac5e780cb20b2354c599862f0aba46dc3c48e571f2a12d41988f291fda30c40dd831f20fe39e46da920d1652450c73f4b29966618bc8b18b29227233e49208d331e7544e67f98c09034e44e487b91871db621445a28e8296532cbc86e90e3181238ec59483cf18713fb665692411fda41cc0128fc923512e7e7698b9f173a18243758fa6a2332f6480c8e03052a168488c8d1b186e1d246525129966618bc67c808b021244a47a491d121a93d262d38f491c8945e637591a0a29332ac8bc9148a47b2cbc5ec907721ba438c5c9923c9a6f468483b9059166618bc69b8da31956450c8d08e7f236e06ec6cb855d063e395c25a8e791b6a1bac0658b330c5e458c5fd8b2f240e493c8714bfb98122fec7f98cf91a663cea6d1cd3720ee2ccc3178da3228639fa6d1d1a1165e368c8d08c3b1e52341c2ae8e37199606ec18f91b71cae12d473c8ed3075a0f0c70186eb0cba41646d686cd2335368e2ae8e371996416461d8f291a0e461c0dd831f236e395c25a8e791b6a0f0c70186eb01962ccc31791631b46302486e8ff302123a0c6dc82ed1de615c414a85a11f11466e8cd8ef305c20a542d08d1b22323e243a48f929b472cbc585920721c61d048525207961638ec9038da323352fde599862f22863a7260dcbdb234235f46b88d530536306c5fb8bf91f5e3eb46308c4d1f6143868d08f970f12296c3308e9521c247be06586eb1a8930568d08d7d179e30547d68c611f612fee59791a11cfe43740658c089a6f35f48d091b70f12354c83b8bcf1f2a3fb434f8bfb1a6d2f665ec91a0965f2cbc8d04bdb97b646826becd7d23412f765ee91a1a34247bc69a8b47222a2c4c7975115a22a47bc7a28d792342323427a8d070cee2c7459c8ce71cfd32368d091ef222a323462790de9e8b46848f791151e8a47bc8d08f311a6a2d1c5898f2e9e63468488a8f3120ee2e546bc8f4b03f63a2483f8cad22c22f347394b95a34247bc8a08b949af346848f78d351af23a3c5888c0721153d167b487f51e8947be59991ef1a2e47bc8f690fa9a2f345c7968d311a1e468488a9041166618bc8a182b51cfe2c740e58cf91872469484690fc9a1f2ccc3179077234237c46cd8d0f1b7a46745ae9009066134c688a91a11a6242dc8a0d1a1222a02c48774d0fa342343c15a8b1c979b1c246368bcd0c723d2c474869f228147b68d0911523da3da46a38f7d233a13140a98ea11c4e393c8058c131d3d43ee8d0911523de351c87780b1166618bc8d091431cfe343c0a982b521f547be59991ef17d647bc8d08e471df237d46369115173e2e746a38b89171e45c45ef8dbd0fea3da40b78e9f0662181c663902517ea47ec0d0847717922f847cf8c0b1bb52fae68b8f2d17d62ccc31791431cfe3ce487e8e6d1f092fae5f58b330c5e) (ReplayFast.packedGroup 4 0x26b46bb8d4b166618bc5e78c6d199546466578d7d2342351c4ab8b330c5e341c665921323220bcc6f68e451b8e2cfc2be83870e2a46b461150dda1ba302469a8d0516163cba636cc6d1a5a34846558dd91c8931b66a38d972141332e6a38d07199621848c84bcfa3422f3c6368e370bb605bc7268c630f120f0c72b8fb106623acc8369022a2db2cbc6a3916d1bea37c4599862f22c6450c73f8e9d1fe62cbc6a38da117b22ccc31791431cfe331c8fd8ff9233233e46048f6921ba157449c91bd1c8a43fc3c48ed31cae3f846f7812d096a44c47a84ff39fe6438c9228c08a2db351c5978b330c5e458c8b68b2f1a8e2ddc5898b330c5e3d348e18c0921ba450c73f516d9fe630248b690e3228639fa8e1cd471a5618f48e14b77a0ee2ccc3178b77228639fa5bbcb2f1a8e2ccc317916316ee3fcc871916d18112dde6a38b2f1ff22dda69acd351a8d36866d08d47a342351c72c86eb2342351c72c80cb2342351c72c8d97101e2fdc6f08de297ef2f745ed8bf71a8e2c9c58e91671a463ff461c4bf7a342351c72c86eb2342351c72c80cb17b22fdc83b8b931f81351e6a38bf71ae249047b4915b1a262c4c5a38f2e9ae346845ec8bf720ee2e4c6b85241a48246745bc8df524822ccc3178d9b221e472c5d980070eee2bbc72790ef1efa)) (q (ReplayFast.packedGroup 3 0x2ccc31791431cfe341c8cc8f691b5639725edc4a923413a5e5978e9697bb0ccc8d04d059a6a2c4c6828f2ea2db45b49248bdd165e351c599862f17b62c9c6f08e4b2286442431e8e7f1a5643f45db916918ba37c449e8df497b72f745ed8b2f1a8e4684599862f1aee3e5c3c48b271bc2450c6f18e7f22ce43f48228c991c8a0a6c8258f6922d2235c5318d069d2f2ccc74b90fc9c972f6c7258e170c5e458c6f1516da2da34d46f88b131a0a3cba8b6cd3522da34145898f2ea2db2cbc83b916d166618bc8a18e7f1d3a43748d0923b1cae0cc46a987890786197453189ad232246846a3895724763b4c467865d14c6) (q (ReplayFast.packedGroup 2 0x2c4c5a38d351e5d34a68b68d291a8d2d1e5a3916da2da49248b68b330c5e3a748d0833322d93a7674e8caf234235f46a38b2f1a0a41dc2548df1166618bc8a18e7f1aa621bc5e58d07242639146b387891f2a379c665907521c53a768a18e9ca49349248d08d471f2e2f7458e8e9717b63d346fa8df10c0e) (ReplayFast.packedGroup 1 0x2d1c69a8d291be22c4c7974d299a522f648d08d4722da41dc599862f228639fc75b8d97245a44948508ea9015a39bc8bb5077a0ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180020000000000000840000000040401000400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180020000000000000840000000040401000400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [5,8,34,48,58,66,102,107,161,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b24,b29,b33,b51,b53,b80,b87,b88]) rfl
