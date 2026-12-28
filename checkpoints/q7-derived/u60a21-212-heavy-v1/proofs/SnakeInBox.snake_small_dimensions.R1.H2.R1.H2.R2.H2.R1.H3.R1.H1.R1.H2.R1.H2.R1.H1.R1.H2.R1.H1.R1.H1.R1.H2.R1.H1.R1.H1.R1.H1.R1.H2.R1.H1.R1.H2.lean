import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53286355050)) (leaf 4391279)) (.fork (leaf 47834058006599) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 53420589164) (leaf 1129071441495734758279226654792)) (leaf 69823350956087)) (.fork (leaf 1188499817268455153417153937504) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 58384737)) (leaf 629)) (.fork (leaf 139103322218653) (leaf 4505999))) (.fork (.fork (leaf 450892194535) (leaf 1168690358751333830316596461656)) (.fork (leaf 52883652708) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 16084304263614980227)) (leaf 70926621139049)) (.fork (leaf 4522423) (leaf 442032743119))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 140204577906811)) (leaf 132505178595473)) (.fork (leaf 130) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 66524279119897)) (leaf 30238650343447)) (.fork (leaf 132503030833297) (leaf 4473271))) (.fork (.fork (leaf 50599947) (leaf 62128917192783)) (.fork (leaf 4309361) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(endC h 47 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 70926084087889)) (leaf 40669405231)) (.fork (leaf 106115691372719) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4424173) (leaf 871577492225609516479219892256)) (leaf 106113677910169)) (.fork (leaf 53959077) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 68726792429613)) (leaf 931005867666333555936184696888)) (.fork (leaf 58022805) (leaf 141304224751857))) (.fork (.fork (leaf 138003407790235) (leaf 4424117)) (.fork (leaf 792339658304644129070137081888) (leaf 70926084202577))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 30239724216359)) (leaf 53332555767885)) (.fork (leaf 990414902064898750246514917392) (leaf 70925010083873))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 106115691372703)) (.fork (leaf 121506572230797) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 137997098901595)) (leaf 4571537)) (.fork (leaf 70927023825015) (leaf 4243755))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 99513654485043)) (.fork (leaf 141304358985975) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 97318390276241)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 470893077275) (leaf 931005867666333557036501762104)) (leaf 69827243728959)) (.fork (leaf 70927023611969) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 121510330736797)) (leaf 141304224555201)) (.fork (leaf 35737416622125) (leaf 41743278143))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 990414902064898750246649135120)) (.fork (leaf 57449295) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140204578889967)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1168683104938148213610415063128) (leaf 4456897))) (.fork (.fork (leaf 141304224686273) (leaf 121510062301261)) (.fork (leaf 57729259741193) (leaf 4489709)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4465183)) (leaf 250)) (.fork (leaf 4522431) (leaf 472235418401))) (.fork (.fork (leaf 4424177) (leaf 66524279119913)) (.fork (leaf 1010224360840251973481320841240) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 130306155323469)) (leaf 105015105675311)) (.fork (leaf 58203051) (leaf 51140685))) (.fork (.fork (.fork (leaf 58384681) (leaf 585)) (leaf 139104127393965)) (.fork (leaf 4424129) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 58039191)) (leaf 653)) (.fork (leaf 25840603750407) (leaf 62127843418185))) (.fork (.fork (leaf 44964896879) (leaf 698225385127853240133640929290)) (.fork (leaf 55401045) (leaf 48722395174))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 64328745918563)) (leaf 141303956283625)) (.fork (leaf 4522451) (leaf 89619526868995))) (.fork (.fork (leaf 4407775) (leaf 15976151900248694787)) (.fork (leaf 665) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 402433680099) (leaf 437468783299)) (leaf 4210991)) (.fork (leaf 4506031) (leaf 4473299))) (.fork (.fork (leaf 123709085573265) (leaf 47245819920)) (.fork (leaf 4506061) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140202833862863)) (leaf 54876693)) (.fork (leaf 623) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1188490447982663666200514658400)) (leaf 4440493)) (.fork (leaf 4473335) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 117110136348821)) (leaf 130306960629957)) (.fork (leaf 4571549) (leaf 4243757))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1109271653573446052925511303232)) (.fork (leaf 437603017411) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 445120127705)) (leaf 4587989)) (.fork (leaf 4587981) (leaf 4587979))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4268551)) (.fork (leaf 4555201) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 123705863938201)) (leaf 129207851311203)) (.fork (leaf 4456905) (leaf 4538829))) (.fork (.fork (leaf 31339772813353) (leaf 4235779)) (.fork (leaf 66526426767385) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 454113813233)) (leaf 911196408632676376074215096368)) (.fork (leaf 404044489449) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4563499) (leaf 4473333)) (leaf 67626341195803)) (.fork (leaf 4210975) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4366867)) (leaf 140204578889919)) (.fork (leaf 693292364427837485998026178580) (leaf 56335047))) (.fork (.fork (leaf 70926889525313) (leaf 53002939)) (.fork (leaf 138004481663099) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 34636696870927)) (leaf 46843117578)) (.fork (leaf 58384725) (leaf 470624609051))) (.fork (.fork (leaf 118211661586583) (leaf 62128917192781)) (.fork (leaf 48933703852101) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 1158785629363652716749034913876)) (leaf 911196409186092209084383756336)) (.fork (leaf 110511187435657) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4473289)) (.fork (leaf 457066963705) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 7 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1218209169838954549289179250796)) (leaf 4440531)) (.fork (leaf 62125695672361) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1262776220732490710621275799678)) (leaf 31339772813337)) (.fork (leaf 458543538941) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 141304358904033)) (leaf 140200686117039)) (.fork (leaf 45636067449) (leaf 4334095))) (.fork (.fork (leaf 4391269) (leaf 172)) (.fork (leaf 132507057627309) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 15971647750865510403)) (leaf 439079592649)) (.fork (leaf 140203907735727) (leaf 139105066262651))) (.fork (.fork (leaf 4456857) (leaf 35737416605713)) (.fork (leaf 138003407855771) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4374849)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4309329) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 67626206978075) (leaf 138005152948451)) (.fork (leaf 4407759) (leaf 130306960629963))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 469148033815)) (leaf 56171187)) (.fork (leaf 1124119076801860423673539772486) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4325757) (leaf 4489665)) (leaf 792339655980340863884071403552)) (.fork (leaf 935920755438411884356153589818) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 50780193)) (leaf 99513654485013)) (.fork (leaf 439213826761) (leaf 96210421866511))) (.fork (.fork (leaf 4424109) (leaf 4342113)) (.fork (leaf 615) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 55040553)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99516339658901) (leaf 463107498759))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 827006209390692394298373619726)) (.fork (leaf 1059748007188411278803332268172) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4571567)) (leaf 56138415)) (.fork (leaf 76425118900227) (leaf 50467438656))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224768245)) (.fork (leaf 40134925950981) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 25 8 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 5218508)) (leaf 46732801122309)) (.fork (leaf 42334217707533) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 455724622579) (leaf 56515293)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 138005018534011)) (leaf 436126442177)) (.fork (leaf 53330676293663) (leaf 136905775554793))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 47415999)) (.fork (leaf 635) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 673482905652448238364382052364)) (leaf 4555181)) (.fork (leaf 53795217) (leaf 39192829977))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4473257)) (leaf 72018749874179)) (.fork (leaf 140204713140347) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 69827109511223)) (leaf 64328209031237)) (.fork (leaf 136904298930329) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 17043571204103) (leaf 475322802985)) (.fork (leaf 132507192074449) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(incC false 3 6 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4440571)) (leaf 52822711)) (.fork (leaf 70927023349823) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 53975463)) (leaf 40133315338247)) (.fork (leaf 583) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1010224360840251973481320742936)) (leaf 4407799)) (.fork (leaf 4489725) (leaf 4456937))) (.fork (.fork (leaf 57056031) (leaf 5021748)) (.fork (leaf 114912858284177) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 99509359386645)) (leaf 906244044492244896076461097006)) (.fork (leaf 1247920940039705221736103870584) (leaf 64328208916533))) (.fork (.fork (leaf 140204578889951) (leaf 54335955)) (.fork (leaf 70926889525345) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 58384705)) (leaf 4358453)) (.fork (leaf 95117218521101) (leaf 49878963))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 52074687)) (.fork (leaf 54494462076) (leaf 4522495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC false 16 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 119311307448473)) (leaf 98)) (.fork (leaf 851768033450251791294590943256) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 831958574674898568059785117712)) (leaf 455590388467)) (.fork (leaf 16079734143533146123) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 48158433)) (leaf 138004616012003)) (.fork (leaf 1208302022488926717672722595944) (leaf 53188935))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1247920940039705221737177612408)) (.fork (leaf 80823433846787) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 70927023808609)) (leaf 35737953542169)) (.fork (leaf 52254933) (leaf 4424081))) (.fork (.fork (leaf 16079800114231795843) (leaf 1064700371882249584611865968782)) (.fork (leaf 4325725) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4309347)) (leaf 139105067163771)) (.fork (leaf 4325697) (leaf 38521659407))) (.fork (.fork (leaf 22541129293831) (leaf 69827109511255)) (.fork (leaf 5014110) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 822053844696854088489839919116)) (leaf 123710025179351)) (.fork (leaf 96214716899367) (leaf 55990941))) (.fork (.fork (.fork (leaf 4374829) (leaf 112705378295877)) (leaf 125909315919971)) (.fork (leaf 46734143692805) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4555261)) (leaf 111610833232003)) (.fork (leaf 31339638497305) (leaf 476665144109))) (.fork (.fork (leaf 44535523156041) (leaf 1208304440598833875863278518376)) (.fork (leaf 4522421) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 133606435217507)) (leaf 130304007577645)) (.fork (leaf 117111747322053) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 139104664330421) (leaf 4555191)) (.fork (leaf 141302345244833) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 66528305913909)) (leaf 85218258313243)) (.fork (leaf 141303956250817) (leaf 50239455))) (.fork (.fork (leaf 136905775554777) (leaf 132505178579089)) (.fork (leaf 123705863938193) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC false 18 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4489713)) (leaf 132505178546321)) (.fork (leaf 4358513) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 53598585) (leaf 54499815)) (leaf 139105067180253)) (.fork (leaf 11545476112387) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4440501)) (leaf 469282267927)) (.fork (leaf 66526426865689) (leaf 55417431))) (.fork (.fork (leaf 122) (leaf 48185458718)) (.fork (leaf 397601252055) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 58219437)) (leaf 53554823278)) (.fork (leaf 57662313) (leaf 121506840682651))) (.fork (.fork (leaf 122606218076303) (leaf 41877512257)) (.fork (leaf 55530505150469) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 22541666164741)) (leaf 4456953)) (.fork (leaf 464449839883) (leaf 139104933028021))) (.fork (.fork (leaf 53565813) (leaf 55777923)) (.fork (leaf 35737416605737) (leaf 802244385921482852506127581188))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 625)) (leaf 4522397)) (.fork (leaf 1242966761957119472988094644342) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 44535120011273)) (leaf 89620063739907)) (.fork (leaf 56908557) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 69823216607263)) (leaf 55958169)) (.fork (leaf 53823291506) (leaf 54319569))) (.fork (.fork (leaf 136901614280873) (leaf 141304358969537)) (.fork (leaf 940910596906454227163330347068) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 56875785)) (leaf 4588001)) (.fork (leaf 140204578660475) (leaf 97318524526737))) (.fork (.fork (leaf 106115288719541) (leaf 141304358985919)) (.fork (leaf 101716973658265) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 633)) (leaf 96218475782191)) (.fork (leaf 68727597867061) (leaf 226))) (.fork (.fork (leaf 54663675) (leaf 56711925)) (.fork (leaf 53778831) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4538849)) (leaf 124808194449539)) (.fork (leaf 1010214688548219814063071363096) (leaf 54483429))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 458677773053)) (leaf 1138976170883411369896696709196)) (.fork (leaf 655) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 86322064891931)) (leaf 985462536780692576485103419406)) (.fork (leaf 136905775308983) (leaf 57252663))) (.fork (.fork (leaf 4538769) (leaf 68727732084845)) (.fork (leaf 56531679) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 649)) (leaf 40134925950983)) (.fork (leaf 64328477483107) (leaf 4456873))) (.fork (.fork (leaf 4587983) (leaf 4506089)) (.fork (leaf 47797941) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 737863646672391243276268879882)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 47782756376))) (.fork (.fork (leaf 123709622493337) (leaf 40133315338245)) (.fork (leaf 99517413531813) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 141304224686305)) (leaf 69823350956063)) (.fork (leaf 4473239) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4456849)) (leaf 4571535)) (.fork (leaf 4424105) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 43433863536647)) (leaf 52435179)) (.fork (leaf 88521223381137) (leaf 54628696190))) (.fork (.fork (leaf 4440533) (leaf 123709890961617)) (.fork (leaf 139103053652125) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1247920940039705221737177874552)) (leaf 51944013910)) (.fork (leaf 1079557465668652625655670014100) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 129207851573347) (leaf 472369652513)) (.fork (leaf 69827243729007) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 119311441666201)) (leaf 871577492225609516479488393296)) (.fork (leaf 138004481728715) (leaf 452637237995))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 70927023825007)) (.fork (leaf 569) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1084509830141125496230477217846)) (leaf 464718308107)) (.fork (leaf 453979579121) (leaf 53401953))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 87421711769627)) (leaf 54122937)) (.fork (leaf 132505178595533) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 72018481422339)) (leaf 4210999)) (.fork (leaf 53008689) (leaf 132506252353743))) (.fork (.fork (leaf 4374827) (leaf 114912858317003)) (.fork (leaf 455456154355) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 461630923525)) (leaf 58006419)) (.fork (leaf 647) (leaf 57826173))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 841863304062557166928214392852)) (leaf 4301323)) (.fork (leaf 4555177) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53762445)) (leaf 1109271653573455062324326301760)) (.fork (leaf 99509359501333) (leaf 43354087511))) (.fork (.fork (leaf 53017886822) (leaf 124805778268291)) (.fork (leaf 822053845287203943693542785036) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 72019286745091)) (leaf 139103322218701)) (.fork (leaf 42686259806) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 657)) (leaf 470758843163)) (.fork (leaf 4424181) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1208304440598833875863278780520)) (leaf 62128917192777)) (.fork (leaf 4235779) (leaf 120406925860891))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 69825498701855)) (.fork (leaf 4424161) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 577)) (leaf 136904298930377)) (.fork (leaf 137997233119323) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 476933612333) (leaf 5218911)) (.fork (leaf 4432411) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 836910939368709853920291733522)) (leaf 452368769771)) (.fork (leaf 52212482138) (leaf 132506252353681))) (.fork (.fork (leaf 120407060602907) (leaf 136903761928345)) (.fork (leaf 62129453998121) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 67626072694811)) (leaf 58384717)) (.fork (leaf 1064685864255900868649226977326) (leaf 56498907))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 405655298797)) (leaf 118211393167559)) (.fork (leaf 122609976598727) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 131403519221807) (leaf 53025075)) (leaf 4342043)) (.fork (leaf 68727060930605) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 139105067229307) (leaf 55024167)) (.fork (leaf 106114751783085) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 96211495673871)) (leaf 639)) (.fork (leaf 4530727) (leaf 48990863402))) (.fork (.fork (leaf 62125695672337) (leaf 57269049)) (.fork (leaf 101716973494325) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 464584073995)) (leaf 841863303177095435342177665044)) (.fork (leaf 47111585806) (leaf 22541666230281))) (.fork (.fork (leaf 57465681) (leaf 53746059)) (.fork (leaf 139100905971885) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(incC false 14 29 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 48338679)) (leaf 4588031)) (.fork (leaf 4342103) (leaf 4407751))) (.fork (.fork (.fork (leaf 4489723) (leaf 138003542139035)) (leaf 14844816416771)) (.fork (leaf 48856629288) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4268551)) (leaf 4456927)) (.fork (leaf 641) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 35738356211743) (leaf 62129722466349)) (.fork (leaf 24740152582149) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 46734412161093)) (leaf 58384685)) (.fork (leaf 70926889607261) (leaf 51129237069837))) (.fork (.fork (leaf 400822870753) (leaf 4522391)) (.fork (leaf 35738356211759) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 112713163448397)) (leaf 70926889394241)) (.fork (leaf 4227417) (leaf 70926889607277))) (.fork (.fork (leaf 4276601) (leaf 4358465)) (.fork (leaf 138005018599603) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC false 8 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 438945358537)) (leaf 4210987)) (.fork (leaf 53205321) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4407695)) (leaf 846815668756404478836625424406)) (.fork (leaf 58399683) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 23641312026627)) (leaf 122608365592731)) (.fork (leaf 131403384741935) (leaf 51272843340))) (.fork (.fork (leaf 58384741) (leaf 57731139264581)) (.fork (leaf 68727329169461) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 53331750395921)) (leaf 62129454227497)) (.fork (leaf 106113677861009) (leaf 390084141765))) (.fork (.fork (leaf 132507057856721) (leaf 55433817)) (.fork (leaf 49527799858) (leaf 99509359501349)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 57629541)) (leaf 55056939)) (.fork (leaf 4506093) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 140202833862871) (leaf 57731139051561)) (.fork (leaf 141304358772929) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 42334217674757)) (leaf 47978187)) (.fork (leaf 44535388905489) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 54696447) (leaf 473711993635)) (leaf 136903762026697)) (.fork (leaf 88521223397517) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 46173003905)) (leaf 70927023743073)) (.fork (leaf 66527500738601) (leaf 5014111))) (.fork (.fork (leaf 136905372803241) (leaf 66526963769417)) (.fork (leaf 134705007239381) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4407755)) (leaf 4260161)) (.fork (leaf 44) (leaf 13745036271623))) (.fork (.fork (leaf 70927023808577) (leaf 476799378221)) (.fork (leaf 136905372803273) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 70927023824991)) (leaf 4424093)) (.fork (leaf 437334549187) (leaf 58384719))) (.fork (.fork (leaf 4538767) (leaf 4588013)) (.fork (leaf 645) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 431159780145) (leaf 46574649350)) (leaf 70926889607285)) (.fork (leaf 4473321) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 70926889590881)) (leaf 53582199)) (.fork (leaf 136901614297269) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 62125695688749)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1143928535577249675705230868558) (leaf 87421577519247))) (.fork (.fork (leaf 49796268086) (leaf 742796666782183246296282071052)) (.fork (leaf 86322065793051) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4571575)) (leaf 4530727)) (.fork (leaf 99515801968661) (leaf 4522489))) (.fork (.fork (leaf 106115691307167) (leaf 119311441764553)) (.fork (leaf 6425) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 54843921)) (leaf 4325755)) (.fork (leaf 136905641238745) (leaf 59930430972003))) (.fork (.fork (leaf 4325683) (leaf 106113677893785)) (.fork (leaf 53331750395977) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC false 31 63 11 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 21442020302851)) (leaf 45501833335)) (.fork (leaf 54762930304) (leaf 44025258081))) (.fork (.fork (.fork (leaf 50419701) (leaf 55531042086981)) (leaf 4522465)) (.fork (leaf 4497955) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 119311441272983)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 96210421899303) (leaf 681)) (.fork (leaf 767577834835439090877182820374) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4358443)) (leaf 18143619768329)) (.fork (leaf 14844279480323) (leaf 734096635537178628))) (.fork (.fork (leaf 55530505183301) (leaf 136905641074869)) (.fork (leaf 139105067245805) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 99517815234611)) (leaf 136901614280857)) (.fork (leaf 423508435741) (leaf 116008879808643))) (.fork (.fork (leaf 4243837) (leaf 1158778375661147563935220793428)) (.fork (leaf 68725718556749) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66524279136309)) (leaf 129208120270947)) (.fork (leaf 4571573) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1105924)) (leaf 473980461859)) (.fork (leaf 62127843385361) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 97318389293101)) (leaf 53330676293649)) (.fork (leaf 911196409186092210184164016208) (leaf 58384657))) (.fork (.fork (leaf 4424185) (leaf 132507191861423)) (.fork (leaf 35737953558581) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4260159)) (leaf 4440573)) (.fork (leaf 55528894341157) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 58384767)) (leaf 4407803)) (.fork (leaf 50059209) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 138005287166179)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 29140078338053))) (.fork (.fork (leaf 42682916941) (leaf 4522493)) (.fork (leaf 1064700371365736244199323451438) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 43435608825863)) (leaf 35736342749201)) (.fork (leaf 444985893593) (leaf 4522487))) (.fork (.fork (.fork (leaf 4227393) (leaf 30239724199943)) (leaf 106114751766697)) (.fork (leaf 101716972740661) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 106115557138605)) (leaf 58383297)) (.fork (leaf 96214716899371) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 139103053717709)) (.fork (leaf 72019286728707) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4563499)) (leaf 45631544647683)) (.fork (leaf 1049843277800734667185862017064) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 96214717030447) (leaf 4506063)) (.fork (leaf 85214231748619) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 130304812884013)) (leaf 18144022437905)) (.fork (leaf 631) (leaf 4211027))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 18144022454295)) (.fork (leaf 4407703) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 425119245087)) (leaf 140204578857083)) (.fork (leaf 141304224751841) (leaf 133))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 7129)) (leaf 5218380)) (.fork (leaf 119307280507029) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 53332287234073)) (leaf 4473241)) (.fork (leaf 44531361882121) (leaf 130306960662733))) (.fork (.fork (leaf 4571585) (leaf 58384727)) (.fork (leaf 69826572574767) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 50960439)) (leaf 140202833862815)) (.fork (leaf 1134023806189555049689116655690) (leaf 95110776053773))) (.fork (.fork (leaf 62129454063689) (leaf 141304224751809)) (.fork (leaf 593) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 47380054034)) (leaf 95115071070253)) (.fork (leaf 123709085556881) (leaf 99513654517813))) (.fork (.fork (leaf 132503030849709) (leaf 399212061403)) (.fork (leaf 54303183) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(incC false 10 20 4 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 105014032031887)) (leaf 51320931)) (.fork (leaf 4276505) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 86322065875085)) (leaf 46440415236)) (.fork (leaf 133605897822307) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 135804250415303)) (leaf 53942691)) (.fork (leaf 128106594902153) (leaf 141304358985967))) (.fork (.fork (leaf 4588021) (leaf 1010224360840251973481186525208)) (.fork (leaf 69825364418591) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 990414902064898750246649167888)) (leaf 4522491)) (.fork (leaf 50601672770) (leaf 62129856700463))) (.fork (.fork (leaf 17044108140551) (leaf 43488321625)) (.fork (leaf 473846227747) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 1228113899115955198962762645616)) (leaf 132506789159081)) (.fork (leaf 123709622509721) (leaf 124808731320451))) (.fork (.fork (leaf 58384665) (leaf 58384695)) (.fork (leaf 57645927) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(endC h 26 true (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 22541666164743)) (leaf 48934106603603)) (.fork (leaf 822053845287203943693542834188) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506097) (leaf 123709085573321)) (leaf 4473301)) (.fork (leaf 140204578824383) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 5021876)) (leaf 4456879)) (.fork (leaf 141304358969569) (leaf 4555189))) (.fork (.fork (leaf 4571561) (leaf 127008828055651)) (.fork (leaf 1228113899115955198964373258352) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53332287348821)) (leaf 43432789811215)) (.fork (leaf 575) (leaf 466194883345))) (.fork (.fork (leaf 4407727) (leaf 35736342700049)) (.fork (leaf 4506001) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 99509896421429)) (leaf 1049843277800734667185996464168)) (.fork (leaf 29138736029701) (leaf 123708011454621))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 43085619283)) (.fork (leaf 68726792233005) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53221707)) (leaf 57088803)) (.fork (leaf 100617059377319) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 49698717) (leaf 103916265447477)) (leaf 1129071441495734758279361364040)) (.fork (leaf 30238247673863) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 124806046703747)) (leaf 101717107974313)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456911))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 26941189365777)) (.fork (leaf 4309317) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1109271653573455062323789299776)) (leaf 114912724066449)) (.fork (leaf 95115071037453) (leaf 136904298930389))) (.fork (.fork (leaf 43756789853) (leaf 70927023808625)) (.fork (leaf 871577492225609516479488393248) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 110512261243017)) (leaf 53332287332425)) (.fork (leaf 1228113899115946189564484649072) (leaf 140204578791547))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 46732801155093)) (.fork (leaf 29140078370853) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 123709085556937)) (leaf 53332690001951)) (.fork (leaf 461496689413) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 106115288703129)) (leaf 4456945)) (.fork (leaf 112711552868493) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 128107668906183)) (leaf 57727112241161)) (.fork (leaf 124805644050563) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 134702591025205) (leaf 117110136316053)) (.fork (leaf 4309265) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 85221748859011)) (leaf 106114751766673)) (.fork (leaf 127008828317795) (leaf 58384765))) (.fork (.fork (leaf 62127843418129) (leaf 56351433)) (.fork (leaf 51132727140365) (leaf 141303956283609)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 132506252353737)) (leaf 49930502200)) (.fork (leaf 4588027) (leaf 133606166782051))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 68725987057741)) (.fork (leaf 58186665) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 62126769446957)) (leaf 1143928535060736335292688089166)) (.fork (leaf 457201197817) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4506065)) (leaf 54680061)) (.fork (leaf 58384761) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 643)) (leaf 56892171)) (.fork (leaf 22541129293829) (leaf 55810695))) (.fork (.fork (leaf 69827243728991) (leaf 96217938927759)) (.fork (leaf 434515632827) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1049843277800703140339202981928)) (leaf 47833655336967)) (.fork (leaf 53332689936415) (leaf 4456929))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 38655893521)) (.fork (leaf 4538821) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 89619258433539)) (leaf 671)) (.fork (leaf 105015642808479) (leaf 134702322327605))) (.fork (.fork (leaf 51407077454) (leaf 42414448713)) (.fork (leaf 52229017165851) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b440cf8ace96932b441a98ace968f2b444978ace968b2b441ee8598968722245684b418b3e2b4259fc27915a12cf63328ace96770e2c5674b39808a2b3a59bc8f5159d2cd63038ace96670bb45674b31959e00b41354b2f959e18f41354b2d91822b3a595c5d1159d2ca615a8ace964f1d045674b2588aa2b3a591c10b159d2c864038ace963f14645674b1d83922b3a58dc387159d2c665688647159d2c5e5688327159d2c563cc8ace96272b3c25c8ad096232b3c4328ad0961f2b3c36b8ad0961b2b3c0588ad096172b3c4678ad096132b3c2f08ad0960f2b3c1618ad0960b2b3c3a58ad096072b3c47d8ad096032b3c123826a95ff2b3c363826a932326445674afd959e096c5684afb880a2b3a57cc5ef159d2bde1678ace95eb173425684f90d52087c3f4813d0f0e20541f4806695e72b540864af1801e2bbe19d849695832b0428382ac95bf2b7c25b878f1186146c4788aca95b30e0456c81c295db0694538821103852bae5388ae98fc220e40e14ae5957a245c4ec89d70462058c3148ac495cf25ec5738979142a2864572858c95cf285c46b4ae5929e190410588c30a3623c2571c97907da00bc4fe495f92be07ba4a4c8630afe09824a7c893129e25244a5881b08d201bc212494f95761f5406b870700de206c4a7846893f32af448b823102c618a456449fd942a163256fc5d3039a27de3b6820b11262b844fb894b129e2b7a4fbc9f705061a543b682eb0416235c03789fd08d127de06b84250faa2aec4a4881b13ee27e423488d70b520bac34a4ae1929a254456fc9071576206c56ec7070fa92b6e150837707ed2b66246871095af07a437c4ad587da0c8407686ad121a14fc05e887901a21f2a569c3bf08d12b464478acc959f1694566c6ab07a92b2e5658975142e235a565ca150b192b265488a97158f0f944ea86bc958b0f9454786bc95870ab45398800958322c455fc84d157b245c1854abb8c2e14da55cc62d09a12ade18784d0956b1e042684ab389521342558c16509a12abe42884d0955b15b42684aab8d6e1342554c3e109a12a9e28684d0954b0dec2684aa38bf21342550c1f909a12a7e26883a903192a76268888503192a6e268826d03192a6626886ef03192a5e268841703192a5626887c503192a4e26884d503192a46268819303192a3e268834503192a3626883f30dd92a2e26880a90dd92a2626888c70dd92a1e26885d90dd92a16298859895070e642cc4a81809a166253fc6ed0c22134253ec6ed05fa134253dc6ed092a134253cc6ed066e105253bc6ed0992105253ac6ed02fa1052539c6ed10ea1052538c6ed0b1e1052537c6ed04be1052536c6ed0dbe1052535c6ed080e1052534c6ed01761052533c4d103420312532c4d106b20312531c4d1002e0312530c4d11266031252fc6ed0dee0d0252ec6ed083a0d0252dc6ed01960d0252cc6ed0f920d0252bc8a70b312956160859894a71d1c2cc4a5188be1662527c1150b31293640885989497149c2cc4a4983ae1662523c66d0b3129161c98598948701242cc4a4186f2166251fc599006a09aa51ec59911ce09aa51dc59908ea09aa51cc341011e1bb251bc341115e1bb251ac3410b861bb2519c341053e1bb2518c48b018928be0a680c4945b20dc0624a2b8d360312514c0710189289e1b080c4944b00740624a23926e0312510c64d0189287e19580c4943b1e9c0624a1b818a078c3e04a19818a0e6c3e04a17818a013c3e04a15818a240c3e04a13818a1bec1a04a11818a033c1a04a0f8c7e1662506c31f0b31282e3c6859894130d0425a80c4940f0d0442f80c4940b00641a04a03868204740004a01868214b400049ff868219c400049fd86820e5400049fb868223fc00049f98682183c00049f786820be400049f581fa06324f9c511031927c60df818c93df0df40c649ed91d606324f5c5fd031927a6170818c93cf16740c649e584e606324f1c6f30319278620d818c93bf06344a084d093bb063432c84d093b70ce40c649d9831a098c26849d7831a238426849d5831a1d7426849d3879e09aa4e8c07d04d5273e450826a939b16cc13549cb852609aa4e4c72104d5271e2628414938b21c420a49c38b1610524e0c25d082926fe36d8414937b105429a86ec9377079c20a49b9831a045c3e049b7831a204c3e049b5831a14a43e049b3831a07643e049b182a609aa4d7c83f04d526b62ac826a9357086413549a9879a09aa4d3c89b04d526962d7826a93470a4413549a18e3209aa4cfc26b00ca16624cec26b110e16624cdc59b04d52666135826f0b31265e13584d70b31265613586570b31264e13580bf0b3126461f7826a931f21a43e0498d87fe1f024c5c0b30f8126262f387c0930f19cc3e049858f821a8c06249838f8201ec06249818f822274062497f8b621f024bec7c10e3e03124bdc7c101ca03124bcc7c109ea03124bbc7c106ce03124bac7c1004a03124b9c7c108ce00024b8c7c1024600024b7c7c10a6600024b6c26b05ca16624b5c82b04d525a6102826a92cf0ecc13549658002222c3e04963800209ec3e04961907600024afc0730001257600f800092b718ac0004959861a00024abc77d0001255600087f50681254e00087610681254600088230681253e00085450681253600083a70681252e00080630681252600088830681) (ReplayFast.packedGroup 6 0x32960208485028a2b841c488d6994710e425f855f0bda0e725d7cbaf19432b6c5d84ae9940629c462a8277065a041435f86350872157c1ce85ed080612fc1718a9f15d1327e34c839e993b280c6498277193714541014ae5888626cc4db89d713b22b9456285c504d2026c59b8190982330442b24c99918619044fe4bdf8a2a24343468bde992f295c5c187ac97672b945d982ac992b01845878778980f03446034c9397f21f2a648c45b069d323e12c869e991b0b1c485814f191728dc51a89fb1432285434f82130c362dcc24e4c8980a616fc1094c87977e1ef2642c76b17a5320e2088b4b10f932065be876b057a31ea63ecb83165e31f263fcba31506096444c88f698fb1f5c592853898f72d143de8bbf12912f3e3818bce98f320a437c4c778462171263aca570b1204943d64c73948a2e0c52b8939101a130c38988f698e32e0c52b87ad06ea130a637c33b0f752b6e5478a9715320f9456d82ac98db0e7c34c82d498d72fb40054be997d22d3a606c81516820cf432e800306860b1c468825310ce031c0de8773016a304c03f81df172205a452f4a9d97ea27545d74a9f953e200454e8523181a0fda4fcc40913f20cca62bcb7f18ad31a61b180a0981b2a6c6064bab968220542db4c0d981a275435e82ad1756319e1bb823105412a563a98a9510d9319659d8942958f110c1ef856b0ef62b1a631cb8b03c13186557855498bf19a41084c5d8d52039a62dc2a30012276a62cc7e1097d2f0e28b8bc29893295c6244c578eca1cf2624cb830a421eb25ebc05f17ad2fd656483f70722148c4658bf5100231241564c5594e210bc56181c298a72e4c4a14c518976065a5ebca43168a161c27b8bd7008d313e5d286b2989b157c39281fe984b30944004c038f961bf42654abd81360f9455e85c498731a3c5a74a9594ee2bb44008a9513aa2b2461c83f705c6148c6014c4b95d612fa54ac75310da2bb42538a95175e0b8c601caeb180530e654d8a9d153e1af415688010ef619a41ef8c38989324ac54c8c4788861af43bd83de9593129c11882a10c860ddc22182ad07be15ac3bd8ac897f3138c5fc4bf783022fda560cac10af92b7e1138ade95872b0c2464bd797ae099a562c4a7158930d661a87f2988b232c49582ac988709dc28a868c98832d9c5428b6f0ff62f641528c3f8676143a61ec7731877116c0014a95952a2a7454f83e5055a20042b586691873110c49588ca95b32b0c5348a7115b130de3c383e8986b1af43bd86b498672e4452f4c318842158c0e34c2f867617a2614c443158b0f7c2b5877b15892ebe5d782ad15222fd42918c2907c930b63688738981b2a7460682ac983318d460c4c2b90920cca614c56b07ee110c3214c278cd21a72612c3f70a452f7656f8227121a14fc5ee80bc97b72f6c43c4c2396ce1fea5e9cb4517a52ff6560857d17f927e6095805d10912b3e5bf8ace95a3234c4824acf87761a4c567811915a12b0e561824d158300cc56089f90541308622c86dc982b027c3c38c150fd1307e31a86be983b157c21c4c1b95d21ea401c4c19847e019a60bc377157e026a60ac55f108610e409e8635182608fc13a8066982723a45a685fa98231024095805c981f0d8c0a74c0d952a2a7c1f28adb90022af456d852294bf284c52f8a6515160652605c0df10d930260a7836303a1301e43c8c058d5a02f429f890c980712fc4694c018e2212fa561c1d302222b0c1fb4bff837229025fec3910a462b0c3684bfb974610a25fcc59317ef236c0f6861d07ae2b7a5faca7310012fce3f4878697e32e5c38288910b012fbe25d818e97db116c0874beb968a06225f4c68f025203ea5f3c7cb03361bf43db4be593ba0eb24cbc7db132e0a1a5f1cbb911ad2f8635687cb121a2f7e068853f10f202f25eec87917b703443e54bbf977e25125eccb9304ea20545a0813697af2f344064bd5974620f42c388f697a72d7c3de4ad396e22522570c95315a62b825e8cb2f050a1c741d04acb8c060e2428d88c30c822b2a5e7c80515992f3619d89449797068c3ef88d10cfe126a5e4c36307b12f1e4338348978b12ec2704bc38e062b325e0c73103792efe19d800e977b251419d89389777230c28d4bb991e2082a56fc50315be082c5dbc9fb13fe253a561c80114e62a4c54c8ac317561af44ea8bb4958708c4150837715852ed61f282ad157a2ece150837697632eac35e4baf84620a841bb83f70722148c465880112562a4c5d6c4430ad60f925d5c9170c512af655e8162957f2afc04849f7901627da566c22315992ea604388aa974f16ec14c4ba58e4e10ea5d1c0e90fd52e8627f81b0973f0dc40154b9d924618ea5cdc31d0f152e66258816e972f21742bb4b9584861b0a5c9c3eb01492e4645f85ce971f0acc39f4b8d88a604225c5c385007d2e2647685fe970f0b9c3b34b85890204fa5c1c82d0a992e06104869096ff0ee40354b7d81a61f425bdc35700252de6498864496ef0c943cb4b7590c615fa5b9c24f0da92dc61fe80ae96df05d45684b6d8af62b425b5c6cd15a12da630b81fc96cf2b441e9859896cb2b44042859894af295c5684b6389f62b425b0c1ad15a12d7e1b68ad096bb009c5684b5b923e2b425acc63715a12d5e18d8ad096ab1e245684b53895e2b425a8c16d15a12d3e13e8ad0969b2b4437f8ace9697)) (q (ReplayFast.packedGroup 6 0xf0a660cb8300ae089429c4ca9973e1c8a65acb7f0e792b6652a85f5141a2522615cb7f08a12bae52a8b75078a0a2c2c84c5598aa0cb42f68403097e0b8c54f8aea99730cec3604abf8fda268c63e4acd88fa1fa433c86a899632e340774bf997f21f2a64cc613129702044aac4f9177312b4649c5cd15772aec1d88c9295770e0c501827695bb2b7455d4ca793fa329c28d49fd93fa2ee44aa894b180d27f64a989fd11ad301e483894e93fb27f460380c510820d02603cc070f821e140624c07800221641a049fd93fa301c00085710681301e3e08315018927f6062815506812f7e5d3826495c72cdc14684a095db2e7c4514bdd97061622643cb7d168a2dd464387b495ab27ec4ff894f0416280446b88f1146a2b545ee845906662f4c36e4cab93b2275c5d74c2196f20872570cb2f01d6268c0f44acb81da0c841f6810d159620bc4fd89ff1402253c57088d7041623c42ed8c2097fb203c466867a99470e5c2144ae9940609dc574810513ae276435f8ca3175e2baa651cca30c69329651a8a3303562d842674bf781a22fda64eca0304ee27fc4fd894f1402145464e868d0df22b54528810d194a17c252fcb910f8e297a573c6a71692229254dc9cb0c5e1ffc2744cc382be27341074ad791661a244cd4a959486291c54a8ad71986291c50089ff13f6253c65285f10416290c3e58bdd01a20ccc43c80bd0a7e243435680ed159620bc57088d711e2146c6538cb29987291c50089ff13f6253c56b8ca50be2330c2a58a4315361f2c37e84cb081204ac02e8ae7140609dc3468515013e1e1c3f486a9120a291466188290df2292446984bf15d62ff439c8cab0352292450182770d1a145404f87870fd21aa448288d3097e2bac5fe87391956272c62a832d08060e742af8725133a290c52288e5148e28044ff89fb129e2e7456b8ca50be22bb4661854b140609dc3468515013e1e1c3f486a9120a1f2c37e84cb081204ac02e85650e5620a437c8b2f15360fb45718321005e0b8c0768bdf10920ccc5918057084e27f2576ccc30a961f2c37e84cb081204ac02e88290df22cbc32f87bf15da082c51c8a35180e2e9c64c8aeb17fa1ce45978b2300ae020c65884e899330ccc56f8849121a03b429f8acb017a20bc3db8ae111ae23c428d845919320e8402b8b81161e2c5c5928b1b17ca1b740cd8b99058a03d422880a1058e0e8c0c38c83173e13a45c7808d00b220240ff4ae785c625ec4be8ae701da2124659833299572bac4ef8bae95af330c2a58a0304ee29145248a9b021a2b543468515013e1e1c3f486a9120a1f2c37e84cb081204ac02e85650e562b8c1718bdf021a0fb419080ed11ca330c2a58a45148626743e58ad50dfa20a426586f908122cbc095805d0aca21243958333005e2c8c02b8ad7131628542c64bdf9986277c4698ad5097e20a457586f917fa1ce40d48bae95db330c2a589fb13fe253c5008a451486291c4ce8ba9051e2a544728c070be21f2c65286fd021a132c1f68ad508120c84414812b01da1be402e8b2f0aca21243958333005e2c8c02b8ad7131628542c64a95940609dc4fd89ff129e28045628a9515da2a6c4ef8bdf17ea2baa5efc4bf13fe280c13b8a0117be235c4fd894f041623c428d8cab152a241435487e90f0e027c50182770a2a1a345ee8cb306652bb648285f10d5232943f4810d0f0e027c28a868d15a92b1654b82ad140609dc4fd8a99197e2b1434684430a2a24ac04f88cb0f0e2bb43f4886d0d5232be3a98904980f330c2a58a45148629244ce8a9b05ba23943df8c07195e1efc524899d15322a5c4ef8aeb17fa200439c852302be0fdc28b8acd0e062afc04d8cb9185629245758bfd0e7232e45228a43133a059c11a8ad916022ebc5988cb515d22bac4eb89d9175d30ae38589c915b132be25f8a0304ee17b41ce855f087218d435f81050a962a6c4ff8a0117be235c4fd894f041623c428d8cab11ca2914521899d0f961bf4265840902560174657884919660cca657c0ed195d301e3e586fd09961024095805d180e27ec5738cbf01da30ac6548991140609dc4ff8a99152e2cbc5918cc117be331425f8aeb15b620044f38cad0a4533164b78971162932a637c882915d225ec6604c0785c6301c25f8a99152e2bac5fe8adb10021ce429189cb1959301e50182771952301a661ca0304ee2ba408289d70d7e2b6c31a8aeb194532b665683f699832a6454b8cc1097e2bac5fe88010e72148c1fb8cad13962b6a660c9fb13fe253c1058a0111ae23c428d8a0304ee2a6c6558cb2980f27ec4ff894f04162804501827717be235c478851b15361f2c6038a0304ee27ec6574cbf95ce1f2c603cc0701d932be57382e311a6241435487e90f0e027c28a8c9d0d1a1be45ee8caf066532f635487e8997726440f74cb591ca04c465b81ef066632d456b4cb98ffe2b6265bcb2b164e0ccc37c8cb590522f7255fcabf06ee0ab2659c1d5057e19ea658c44b15b132be5978b2300ae32662138c98995b2bac5fe873909d22b643ff8c17982e0ab2655c97d194e0b8c654c68d11a614544828bf3813e1aa45f94bdf953625d44bd8ae10f960b8c41788d30c06241428d86a919321fa407687870d5a027c5ef4aed95da19a44004ac593ae27645624c8596fa3212653c977193203b4356890d0a7e02f443c80d10f95) (q (ReplayFast.packedGroup 6 0x2e245c98c0c979726045b28bca98f729345be8c7a97af2e8c5eb4d4380aa11a440d88d70712350a56ec05508d2206c2f8804115b932065268b5f190138ce5978b8306e614e25eaca8114922f52611c9dd025222d46114d2794f6116c1658d269c632a1c19d892919d5264e4c980b903062372717c993115221ec46e4d17930213741448d1696072c0c2e4804b0c1938b64c985c908162372715c9930a921b8446e4e2993ba1cc42238c229c4f260439887df1a2d26f6580819913793896580818b1379388e58181db0c1938864ee82a51845387e4ee8095184538764ee85c71845386e54381b719d53866543803119d5385e53d81211a4d385653d87511a4d384e53d85eb1a4d38464c084eb1a2d383e4c0870f1a2d38364c080dd1a2d382e4c0842d1a2d2b8e5968ae298ff1d6c5248c7e988327742d38c40942328445bb82ae9c1328445bb81029c0f2a245d2822c989f2a246274a5b95122e940b04b87970e296c11c4e05970e296c35d4e03974211924afc99116fa257a5e8c9af17062f42531cb9b14c6029a700cb850f99318e4dc8c629bff26cc5cc87949bfb2e040444dfb965e2e0c33e4df9965e2e0c02b4df7965e2e0c1d04df5965e2e0c0f44a65965e2e0c29c4b919722299426c4df39706295c2614df19706295c4374def970207926f6cb8314ae05e2503cb73140e12726f5cb4516fa1ef25f5cb7d17d537a65a28b7d10fd299e5be8b45099d2e2e5cc8a610285297652e8b8b14ce1b626f3ca5d1716299c12b4de5972225cc4714a5980aa11a440d86031a8532965be8a4f19492da65c28a5916d1378e06684df122608a25fcc6530f62175c1c64bf78f962fdc0cd4adf86662b7c05e853e98cf319c1564c5d870200e438887a8980330041c04c0b98160e024a5c2e308fa252c469805095a32b441714c9999320b34171495592aa087c09e4bb983fe31745dc4c9b84ee1be464d8bf8983f09dc60f81049bc3163407686409bbf00bc2c64c35986a0f9263bcc770135377633c847c9bb71a2c0338abb123a0fa26ecc68b123a027a649cc9306321a2a61bc067186e2aea6ebc0b70c9610ac1ae4c5f9002317c0e14ac190021ce45608522984f309c4004dd59072070a561cac30385374e01c842f0c9d374601c87e10f51373e2c282d293771a6446a89ba9b9b1a6416c4dcb8d321d3a6e4c699075d371e34c83c09b8b1a643ac4dc38a8607ca6e0c543046d30e60948c38948304a42228a409b7f04a42ba4dbd88b603dc5204dbb88b615726dcc45b127d36de22d879e9b6b116c1784db388b61a026d8c45b07e12d3e19d8069169d36be19d83089b5b0cec10d4dab86761e6a6d4c33b0de1369e19d823c933702e409a899a9b4b02e446c4b159152139458a4da3915208326d0c8a90be5367e26e8207169d367626e872f1481366e26e853c9b33137442d4d9789ba23e2668c36300423342550c3630a8e2a826cac3630949364e1b181709b230d8c4354d8f86c618ca6c6c36307cd362e2e48755137533762e4832919b936262e486e69b0f17242414d858b9213c26c1c549002a2c525f2c54903f62f926c0c6dd048a0ae26bfc6dd07da11624fbc6dd118627da6bec8d70be20e240a24d7b8e6220945504d798e6222345a74d778e6214245204d758e621da26b9c7310831336e4a38cda9ae31d8c5f24d6f82722f926b6c65f17c9276e06489da9ad7136c4ed4d6985ba2c526b3c473133525fe249897e9acb10cc6684d638fca33426b0c1331541357e16f8aa09abb11dc5504d5b8b422d3a6acc3b5169d355e3fb8a409aab1e4c4654d53834a21b26a8c787013d353e07683209a9b0fb40864d4b80f210dc3184d4990ae22e26a3c1c10275351637a834695bf243456f4add890a2b726a1c82f15bb0efc56e4be997262fa409b4bd796fa2f5a639cba318e52b8e5d38ae295372e8c54d4bab96f22eaa632cb9318c92e565ca87f89a832e542854d3f9726001269ecba311ed34ee5d186669a732e8c3044d3797460e3a69acb9d06012e365c6829a9a672e3421f4d31971a1fba697cb9704a134b65ba88769a572dd42c84d2996ea1ed2693c99f103134965c781849a472e7c2da4d21971e245268fcb9f052934765cb821496ff2dfc4014d1b974e128268ccb9308f1345e5b281a29a2b2e9c3744d13972604da688cb9d0c31343e5ce87749a1b2de41e84d0b973a126a684cb9d1211341e5c489009a0b2de42db4d03971214ba680cba7122133fe5bf814099fb2e9c2ca4cfb974e030a67ccb9d124133de5bc82a899eb2e740d74cf3973a13f2678cb9d06dd33be5d3830499db2e9c3114ceb96321e42674cba301b5339e5d184e899cb2e7431c4ce3973a00a2670cba30e1526f64de87ae99bf2dd44224cdd93061e7266dc9df0e6933665c686ca99af2e2433a4cd59746011a669cb7502fd33464ef891899832cbc6604bdd94ae2f72667ca6317361b12570cb8315c132de5748cb695cb2e4c5724cbb96fa32ea624cb5b189131d65c18c7497a72df45e94c139726304a641cba719052b9e5bc8ae697cb2cc45f24c95974e3252589cb930f862c4c26949979746265a642ca4d190933365c989b3136e2cf43d987c295f72e4c4d989b7066a2bec2694ccb94ae2d6c5ee4cc997460bba663cb8d117a209c0da8578995b04f442187e893cf116c2b34cc590e6) (ReplayFast.packedGroup 6 0x2fdc5308d7f187228e451a8b810eca32d41208c3b146a290c5b88dea987337843f68b71191933366fb8e4517b6301261ecc3d1a092f9613a8b929d132e7c5334ad3973e3402747cbdb180a2eec6a78a151bc225d465e8a791c8e32647348ac9188a39142538ca7165e31dc7478975197a39a45648a77184a329c5978ad312ea329c7438d7f1d122d845b28a39146628d459f8be5119239b43a4895516da290c6bc865d19992f9659f8b61173232f451a8be5167e2d845b28a39146629a45b6811b17d235e461c815906fe383c6828a0f11de2da25f2c95507f6324c5218a0f1c1630ec6664e8999662982569cad3020e07145e18e2d0cf625a44e98e8895a725d45b28a39146628d46538ad313322f9459c8d8a95a7337c5b88cb31d0a24b45308d7f186e2d845698b3f0fce2f946f48b191af21972747cbad16d63a3c5b5897516ca28cc51b8107038a2f3c5e18e2d0cf6283c54283bd12d22bfc56b89cd185a1a845248e8a9d1f3a3c4b6896919262a147488a791cd231142538c7716ca28cc51b8b6114863a32748ccb314c13a3e5b28a39146628d46538cdf16e232cc742892d14c235fc61b8b61167e1f9c6bc865d1bd13a366bb8cce9d1736f470e4e8995fe2b5a743c9751d0b19ac3a2867a999f28d432e8b711bd533365b88dea95a72d945198a37133e272c4e98c2d192629246528a0f1d0135be6528e81979a355a5facd79099a2f7a722cbbb084e391256dc94d12a2241c52c4c9994363262681c7ff1c493a0e47289d30bbe121c6b68b0f1bf129865ed8ade958b2cf47124c558bda31546558c4a9cef28945108aa7147a28ec51c8a3316ba39dc5ee86511aea35e45b68ac514ee2a9c53c8a6114422d7451d8e7717ba19446bd8a39144a28f45198d7916da002c61d8c91142a2e4451f899f1cce39245dd8bb71402280c51a8a830e0a1a5c7418cab184a2b0456487bf1a0629dc7418c2515922a0c5608b5d154e29e45308a21147639dc5ee86511af628e45128a3d146635e458c899f173239ec56d4d039ba639d465e89551aa2310c7378bdb1a9a30146f089751a062b7c6f58a67056e2e7c61b8bf50e5a0c1c7404bf59ba2269c5388a6919ce2b0c62e87b313be29c46ea8bf515b627847124ac597162d745538a25144228ec50a8b65143629e451c8a3314ee28d451b89fb14d2182c3828ac516ba2a9c5108a3f147629a4305870517ba002c6488d270dc639ca562cbdd001619446288bed1b6636d46938d7b1af2096424c8555140e1a0c4048d390d0a3592741c6970e0a2a0c53c8a6114422d7451d8e7717ba002c61d8c91142a28fc7338e691c922eec5018a35189639b47418a7914c2399c7348c4518962d745108a3b1cee2f743288a39144a28f45198d7916da002c61d8c91147e2b141348c4b0bda0e7460e8e6714e228d44fd8a691ade32fc72e8d51195a2b4c6f58a67056e30642778ccd1cf135be50a8a0315a232f46a88c431cde35345018ad1197a35446218e49177628d45ed8c051bc2340c56f8b711bd52b165c889a714ee2a9c53c8a6114422d7451d8e7717ba19446bd8a39144a28f45198d791632002c61d8c91142a28fc4cf8b991c922eec5018a35094e2b145d68ad106ca32f46b78d511b8e310c7378bdb1a9a30146f08d0315be37ac53382b7173e333c61b4e83985a2ecc5688cbd1aa2310c7378bdb1a9a30146f08d0315be2dc46f54e819afa2ee473fc08b1a592b4e4bd8ad3142a2ba42a58c031cbe25f45008c111c6a32cc4fc4e7d947228d407a8c2a9cf70d946b64ccf8946339a681c97514062b4465e8d511886329c5db8a0119662b4c6be4e7796ba28945108a15154e2e4451e8a3b133e29847338e69173229e451c8a3314ee29a45d482f50c1616b46bd8aa10ca20b2435784b31c2e356c64b84890fb21a5c58c875f08e210c43898e77184a30b46258e6d188a2b1c5c889a7154e267c5cc8a610f7e35b45d68bb113b20e5c5688ce119d232f40ab85c1186e2ee46818cb10a26333a563c4a7158d39e66ea8c0a9cef2b246b68bb49ceb399c7368dd319562b42739cb71129139c606c8de09ba729c45618dd29cdf353c5ed8c049c9327ec4fe8e49129a254452c4e6d9ba229c46ea4e6b94f229dc56d8c250046305a734cd5314e229dc62f4e6793f632bc64c8cbd197e354472e4e6591ca129c6d28bad18ee008c5998d70986b003c57786551b1a355659f8a15184238fc72d4b91979e010c5e14c8d946a290c6f58c8d067938de5388a771aa638dc62f4a8b95162e4271bce3713b2275c6aa8c4515222a5c61a4e639c9e25ec4bc8e491cc335fc50a8dde9c7b26e44d98e3d1bb1397e4bd8e471c9139765018c429cb72cfc6824e599ca62ed272bcbcd001e282c4a44e5593b2275c55ecc77157a394e5478bb09c9328047244e519c8e30145ed8ae918f127de2ed8a1513ee39446088c0315d2152a728ca1712f237846028bdb1c6a2ba40558c789c9f1cac6088e4d95d2152c6014e4b967e29345078bd3190219742a88e269c932f8c5db4e47977625e4722ca151bc1390e5ac8dea9c8328546ef8d7f167e30846828e3f9176382271ec149133220d271dcb59148608bc1108deb177a325a71cc97d12f619ea71bc9d913ae129c6144c079432285c5f18c069c6b1cac4bc8ddf1a9a25ec6be8bb6981b283431089489727)))) (q (q (ReplayFast.packedGroup 6 0x2cfc5b28a79147228cc53b89fb14d2195449e800f186a31a45508e271af2185473e8f369e8f310c7a2ce491cde35fa79eca1514363ca46668f3d148a35ce53c8a39146629dc51b8a6916b6295c59f8a0f0bb62f0463a8f431abe358468b8d9d1ae6367a7a1ca0f077a2a14609ca411c1d2f065078a39146628dc5348a570016194449c8dbd1c4e35e45428d739cee3cde4488e30999b35346218e6e9e7b3cf46218ca719362f0c4d28a1b140227fc7948ccd1e562ea464c8d1d16e227ec4a78be31e7e3cdc79888e51e5e3d045218a0f167e2d9453c8a39146629dc51a8a3714d22d7c5e9865d067a2fbc61d8d73178235dc6bc8c69150a357c5fb8615196a39f401d8e1918662054448827518253d065dd8ca717b629846028cb312ea3782546ca87151a3562789ca831e253cfe50788c90e0a207c5e54f3d9886329c50085dd0a4a241c52c8d43177625d479dcbdb1e7330146f04f3797c2391253dcd770a3d29fe53f8a7b1aed3cd64778e429e672d040ee8d049e6339a453c8a77159230947368c3918893cbe58d8e3298af28e451a8c569cd729dc6128a7918ce305c735816b176131765388a7714d239b46128ac902623174796c95f07f219ea56dc6611be92f8e56d8be29e572f8472f4f298bda0e7460e8c931bb232f450d8ad11cbe30146218bda9cc3393c4bc8e6097972e743a68b3f17953c9e39b8f2593a23892791c87313a60fec1e14f2196b6282c528876b1e3a38ec64b8c35001630ec78b4ac593a22b12760cec11cf13c7e64889489e3b2d6c5058a510862088461a8d289e3730c434f4ee796a23b9a78ccf091975298e6858a631a693c5e3b58c8509da34a278ace3b1c813c4e09684f719913c46255839719d13c3e2488d7a9e1b18bc5da4b0b961a2c2c6b34e9d95923a745da4d7193a635c2785cb2514c93c262258e789e0f226441e8e8c94c710d45314f058ed631ea614c4a703521e0c6144f0393a63a22780c8e51bf237dc5878b2701d635b455e4eff8ed6392a77ec4a7135e37e466081a918513bee38a88731625316e0d4878318b53be63ab8dc119ed3aee5e78b2f0d0e239466f88530e663aea77bcb9905022eb44e98e649deb282c6404ef398ce0c442798e589de32cfc1628bca9ddf26a45918cc098bb2b0c2e58c5c9ddb1c145078bca9dd7319c0a880771d2d3ba65a48e269dcf088464b4ee598ce16b42ab8e969dc72bbc72d4ee196d638a276fcb4b17b93b767138b4319593b6e68b84489db31cec66f4ed78bbe274c48d8ed69da73b4c6334ed7966635b2764cb331d913b565e2846c9da70a3c10b8e969d9f3b3c6334ed1806e2dbc70f4ecf907a226474b4ecd95da299a765c7ff18bd336e45683b719b53b263178d6c98cb21cc6324ab19562343a763cb4301aa2f2a75ecebd18cd3b166288d171d872d245ee4ec1939203fc5fd4ebf948a2f7275ec3cb09223a5a75dca65161a359a75ccb5917b93ade38e8c2c9d6b05745e28cd29d67049c6d085b919f233942d185df18b53ac64d7871d1bf13abe4d18b251bf13ab65418de499eb26d44d98cf498db29d46368e92977b37cc5de8e2c9d5729043644ea999562a7c5684ea79aa22b4465e4ea58cee33a2751c0eb1bed3a8663f8dd89d3f0fec74ecb3b1ad93a6e4e98d6c9d3337e44d48c0313f13a5e5da89d517613a5621e8bd09d27268c3f68df69d1b2ec45d64e918cee2fea5b4c5dd0a4a350a61cc4a709e60c446144be59c52133467d4ad79afa25344a8895315b9317e5618c0094eb26940838cde94df26ac1f18ce69aa7354c5378a7518bd38b61178a66987b397c6028be715d2152a603ce4f12f625e46038a151bbd3a262ef84f31ad9362e5b08a6692c3249c67f4ad3893237ca603cd7f180d36161b98df49d0f2aac55a8d34932b2ae45568d34954b2b7c5af876b146a31ea747ca4103392aee7248bbb142a37826c4ca491bcb161c69e4ca18f0606a46504d1d986e32f450d8ad098a7314c69f8d1d081e0bcc6c48de49a3b314c69f840f1a392bd657a8aba999b310c64d8ccd1c91327e17f8cb49c8f31146134cf18b4633c2666ca1b140233344728ac917b630147238a77184a312c5688cbd177623945ed8c0514f2391c64c8e69159231147228d4f05aa327c2358127194e2cbc50a8de112ea3a3c5d38aa511ca049c23582d5193e1d5c7478b27174e2f6c6028bbb1a9e28546f0897516ca32f45798a791c8e32647348ac914ee30946228a33146a28dc4fd8e451b86371c2538ca7133226544b6896912ce2f0c6498d430fda041c6598a6114863a1c6c28ac9151e2a146238d571aee2f3428f8ad312c2249c6c58cdd17ee2cd44f88b531d123402569c1a7023e0e5c5698bb9060630b2569cba113de0e5c6c58c2d166a2b4c66a4e87975a39945cc8e871afe2cfc61e865d1c4e35dc4648a831cda30b43128a9b1b1530f65218b7115a92a965528c3d020e0714716867b15fe2b5c4e88d8a987b29dc6128e69146a329c66f8b7119663a14496815f109629846bf8c37185a39b45af8b3f149e23243a68c3d1bd52a964ba8b65147228cc51a8a3714d20b5464f8ca71786324c0838a0f19be2dc46598e85171e24b45308d7f186e290c5af8b3f17a6197461d8d791aee267c5528e651c322e645f24ccd999a2eec5ba8b8117b630146a78e451bf22c5c58d8b23164a) (ReplayFast.packedGroup 6 0x2f4c32e8bef1876001c3b98eb7165e269453c8e370f7e2ecc7348a33146e2d9450788c91aee39b44cf8a831ace30b4153871d0c4a33a275bceb7175639b465684871a7e2c4c7978b0f16322cdc5cb884f17ce37e472a8ddd175238ca78ace3916e2075429289f91832290c5e98f351e2a197419e8c7918d23cbc61e8b65141e35dc5f1899f150635ec61686151cfa39540718f009d8338d45238ec1057a3d3c642876b1cad3d3e574854b1aa232f46018e5f195e27e47a78ae90a96300c6088e3516e2291c50682bd129224f472f89f9134229e471b8131180a2ecc7348a3314e228dc4fd8a6913ee2c8c61a8b4716aa35dc5f38a831e3130d65068a471e6e24f45f18c3493ef291c5bc8c7913ee3c747a64f4f98320fe422e8e389e33218478c8c2c9d83354465e8caf183a2e3c2fa862108de30b46268c19134e19dc7604f1596f639245748a3513f63cd475b8f1518f13c1e4ec89d71e0d357e5b28b3f141e304a776cb3f1dd93ade477874d1dc53c562438e6c9e6b2914727897916f23cd4477833d187636343b985db1e29301e4308cba95f7335c7948bc315f6286c6034a2b92ea25dc5fe4eab9d561472617cd8d18d230ba603cb711aa232f46578e6914f23aa46228ae90a9628cc51b8cdd0bda0e7460e8ad112f625f472f8e37180e38e45d98c0317fa3a1460288e5022630444fc8e351832290c5068a2b08de31e459289a31d6e2d1c5a98b6117ce39541b98f2f1bea2dec0718949185a357c49e4eb794f238dc4728bb31d6d2f8e5198a3716ce285e5428d76981b2d945198a37150a3d0c6de8b4d1c393ade5b28a0d1cd228cc51a8a370c0211bc6c18c7b0cba2dec1fa8d771d5e39b45418eb694572834574854b1806397c40789f9146a30740558d230226306264fca39146a28dc6078c69193e30ac5158c6095f72f0c50d8aff1aa232f46578e6914f23114574854b1c9228cc51a8a3719ba17b41ce8c1d15a2397c71b8e611766300c60288e518222dc405689570e8a233460c8e3513f211bc5238a0d15f631e459289a3181a268c5978a0d148e239472f8c0516f63c2c79780f917ce359c5a9899f1bd619745b28d76981b252463d819d168e2d4c5b08a4117ce39545418373181938ce14e8bde95f728345218d51197a32bc71b8269146a30745ac80ab1a2e32b457d8d2318312bee38a8afa9c6b280450a8e349e1f2f7463a8f0e95b70dcc56d8e329dc7283c3828e0d967e3b8c7064a199432285c5f1894e99bb3cac50d8ad09afb2d9c5428dbc9a8724e464b4f3d946a30ec5b88e4296072d645814a9d894e2a7266bcc43142a335c79e8ccd194e27ec5008e4917763cec6a18f29141e28d47958bdb180a37846be880f15be33745bd87d71936348c0898d1c99bb291c7248bbb17b630146f0817717860ac47948a0f1e5632647348a7914ee28d450d8cdd141e28d479580ab1a46044c68e4cdd99362afc3f688e5024e2b2466e8c25188a2dc40898d1d08de3d3c5cd8a4715a209fc20f85a31772252c623808b0f4a144c75a8d309e9f2ae47364d7d994e27ec5008e4917763cec4ff894f1d0a35f24b0cb1f065e258255cc70507ea3ba2581cb031c8538166ce82bb18fd335e50a8f3d199a335a64fca39146a327a6c1cdeb16070adc5334ee9929231ec774893c9abf2a0c6bb4d2388de348a66bce49129a2eec4ff89fb129e3cac5008f2917b630146f087451afa335c6af8b7b0fae326c5818a0f129a28d4653846f1a462ff45304b03815a34726afcf291e56286c5688d5f148e39245dd8bdb180a37845078af7129a3cac64c8e6914f228e45198a77146a329c5e1846f160628d40558d23119a2982581cc9b165e2afc472812708d61d5c2538ac91b8230946228b0309822dc45fe8cf715be341c5b08c7700ea0a34736895507ea2b7449e894896072f6c5b28af715fe25345fb8b031b062c644668adf0c022d4c6f58c7b0cba28746bc4d5f815a347268bca0f16ca29e45198a77146e2d0c4488bc11a2e3d0c63a8d5e99af291c5bc8b25163e326c5fb80ab1b59341e53c8e69188a2d9451c8a33146a37ac63d865d143a0fd46bc8e6d01c201d44aa8b6d18ed348e5ac860118f536b651c8a3513f608845a88ee71272369c65c8c2f985632d404e8a10981b30b40718df495bb283c5a188911c4d3cf650a8f471e7a28044ff8ccd1886329c4fd894f15ba291c7248bbb188627ec65f8a1b14f228cc5388a77146a28dc5348a011e522f0c6b98c9b181a2d7c5b18a611e7630bc4fd8ca71e9130be68e82e916ca291c59f82bd1e86283c2378f370caa24f40078c0f1b1e2f245508e271aee30bc6d68a8309121f646918d0719ae23f4702808b0f4a155455c8cb0981b2dc44d18b65148e28dc5198b3f057a3d0c50789fb197e2b446538c351e6e25246948c0d15b22e3c16b843117723d3c5e68f171646264468e8b2f141e2cfc5b28e671cd228e45198a35146e27ec6d38aef197236ac5a78c211a0a2c645bb88bb172e38fc4a58c2b04022e940fa8bf11c1e29044cf8c5d12e62e544b7897116292e561198b9498bb31743e78d410b2e08cc5648f311b4629bc6164f179e2e29827a7ca0f16ca383434b8d569e9b28341258f3719222d6c0058c969e972eb40118c769e9311741fc8d429e7725d479d4add9afa25344a88adc9e6f11bc4a44c35941e)) (q (ReplayFast.packedGroup 6 0x326c67188e516e239245dd8d87149a282c63e8e691c922eec51a846f157239b40a38bd117c237826c3cbcf157e37845ed8c0499c726947808bb916b2337465e8d5119362d845a98b17168e34744a78a4d16e232647348e49177629e451a8f29094e2b2454e8a0b17b62fdc6228c051bc21f5c2608ce31b0e1f5c53c8c991cd22a746228a0b1592129c5268a3508de3a0455c8c2d1cda3cc477e85691a863aca6c3cbcf157e049c16a87571b0e371c6e08c5b15ee33dc6a18e6d07ea3bdc7744af7960e2bdc4b08ea8977334745dc8c431aa232f450d8ad0977326947808b71177226947808b711932341c472894f08de28d45068c7b16f629346c1865d17c6337465e8d51187639a453c8a39146628dc7948b65157202ac50e8d591d0235dc64d8b19133e2c9463e8e6d1d122ed47588c2c9a0f253c2378a35141a31ec5bd8cdd197a35445268c991cd239245dd8a791e52129c5648a9d1a0e2d9455c80ab17b631147408e6d193630146168c390ad22c946f08eb31df92ee65e78bb911ca337465e8d51129e39245dd8a351a46326c55f8de117b630125dcccdd197a35444a78a4d146a360c5e6800f193239a47248bbb1e52129c5648a9d14162f6c6028de11a46326c55f812705aa371c62d8cd31292341c04583f5177239b479885050fae3aca691ca0b0156348a4d2ce491776286c5688cbd1aa2310c6538f3b17f93a9e7a38a1b1d4d330e5cb80e118293a065198a35146e3a0253dca39146a27ec30a8c2e97a329e45198a3719c637ec5e88ba91de629ec6164c7d9c922eec5ed8c051bc22afc5e787d7164a28cc53b8a3719c631f46fd89af175229ec5604ce3947228d44fd8b8103662fdc79acb53185e0cf46c14e8189ee2a0c7408bea9a8729e47348c4514162934683807516c231da55cca0b149a2ae2691cb59149a18046918b03190e2f3c5e684311a85303e6078bfe9e03298450d8ea71885398661781d09c6b19745e689391e1d253e574854b1e5217b41ce894f1806304471a8a151cc1253e50a894e9b0b2c6c6c24e619c9225f44bd8e851cc2397c574854b180632cc4fc8b5f14f226147338e37110239a462289fb197e39746a88cbd1766393c65589b9136625e44da8b71140228d460e8ddf1a9a2da460c8f0116be392451a89fb1e693c067288a4317a63c045af8881082632f47338e6914f229dc51a8bd30cba2fbc61d82bb0ee6338c6618c2d134a2dec2438bd71cb53c0632e8ce3179d2f5e3a68e6c934b13dc4d289690d0e3b64626805f17ae161c4cf8a811a7235ec5d487171e01338e5b28e671cd228cc51b8a0f1dc635dc73a8a831096121c6718c2c929f253c6a88cbd14362b424a7c9ff13f6253c5008ccd15ae37b45bc8b711c922eec51c8a33146e29a47948a1b1886329c79d8f4116d232cc5b28b3f16be34746468ded1436310c7248f4114022eec79d8ccd13f6329c5b48d1d17e62d7c59f8b6514f228e45198a77146a176c5258b030cba2f346bc893914da332c5518d7a97e7326c5b88cb317e62b445bc8f2912d2326453b8c6d0d0e23945218ad517de0aec5638a43134a25a45dd8bdb180a37847228a7515f63a4c5c7815f17722ea4560858709ee34e2563ce6d1096121c53a8de117b63012636cc431cd239245dd8a791e522f6c6228c0518da2d7c59f8b65147228cc51a85db14962c0c32e8bcd1af224e45368ac7199531b66f08c9b084e2a744b48e6d1e62212c6364c8d979e32345078a4315aa19745f78c3b14fe35e45f18d77000e2ab45598b91106218145c98e190bc61f9c6414bf396be2de4464874d1cb6290c3b98c3b15a92b1e5518ac6999b286c5688bf3199937b650a8a1b15a22fcc7248bbb18863d1c6538f3b1d09330e4b48cc298932fb469e4c5796b614847348a7914ee158462b8c69066231246f68a53185a2b0475e8e6c9d5325d44bb867a98672d0c5b68d589e1f286c53c8a770d9e3c3a68ccb65147228cc5b7815100da367c70f4ce38e3a338a614cb1b15b529b65228cd69ba30dcc060840d134637d456d8ac91ba229b46148c2c9dbf314476f8e28942f2e7c65d4a6d942e29b26e8ca17184e37426b0c9d11acd2a364d18f2e9e27268459187ed14c93a964e689a71d493b664d280f31db1391e5be8b231d3129b66e88a6d1c8d306e4e6856919d129b65368c1a942f29ac60d4c5b93462e3c20683a5185a2ee44e68c5b1d492f665218dea9db7283c59f88911db62f6257aca0f15e93b8e4648ee294ff197450b8a7e9dc71d347714af592aa2bd47894a7f8cba2f3461d8a7f151a3582689cd131a32156c6194afb81e6113c66f4cd796b631d2789c8911c1929ee5418a7b1e25297e68c8a5f1a253ca67948cd715f6286c7544e919d22313258ecc071cf30aac73c4c07963a301a754cd51197a3aa4574854b195e39a453c8a71146a29a466e8bc30bda0e7460e8ad11c6e2ecc60187bf18223b0472f8ae90a96300c4be897b1e2a2d7c65989f89e2b2f0c4d28a791aa232f46578e3711ca2ba42a58c031766397c4d98e69188a39245198a77146a28dc4fd839d183a3c545e189a514f2354465e8caf1c6e09a44728e5f180a2ba42a58c03136626dc7348c45146a0e7460e8aff12ce3adc574854b1806397c7248a3513f6307415f85dd13f23cd460c4eb798f22dc44ad8959057e17744fc8c191486) (q (ReplayFast.packedGroup 6 0x392458d8b2517ce35fc6028d4e975f2ebc6254ad3948a2b4a63aca4b16b2389c3288c74984f0e446138a6b195e354c7948dd518b1309e6578d531e52309c62c4c11924a39363958e4d182132be6578cbd1aa2326472e8f2a92a325444a6890712a629624a7cc4b14ee3092625ca0318963ca26e4cdc906a9307e5ed8c1f18f13ca62f6839d1e52253c7538a1513093a9e50a8ea69e0b3c144fc498595d2152c6018a79130a399c71b86eb082639a44fd8cbf1cba35445d98e5f1c9e26e44be897b12f226d47248a71146a29a460e8ddf141635344d98e511cc60af46058b3f057a2ba42a58c0313f632fc72e8e5f12fa25ec5198a35146e3bfc4fc8ccd18320ba45238f3698172f3c6058a47167e282c5b28ae90a96300c72f8a33146a28dc5348c8105d2291c5e789a3167e2cbc5058b6514f226147338e3711ca39a462289fb197e39746a88cbd1cbe30145d98ae90a9628cc5388a77146e29a45918cab185a10344a4893d001e32446ba8e271aee2bbc5538d5d1cea0ba4505840d12922f14236800f15de19546c6874d15e23c1c5738d0f16aa3c2273ace7517162b6c5d58b5517cd32064fc8c851c2a3202605cc19199a302c4fc8c2d190215045c78c4d1c7a331c2638e389cc739244d98e51183a282c574854b180629e44c28e671c6e1bac2098e6913f632fc72e8d511766397c4dc89b514e229dc4ff8a691cc6348c4fc8a4d1a6630744fd8cbf1cba354453c89851cce38dc5d98cbd11ca39244d98e511cbe2ba42a58c031a4627e47408c19015a044c71c4d33979e34cc5268ae90a96398c5058a79130a399c71b88e51cd231144fd8cbf1cba354465e8e5f180a28e451a86011e162dec0a38e7501823ba463d80d516c232b472a8af9051a2b92699cc19015a38e46638c4d011634cc4c28e671c6e22044fd8cbf1cba354465e8b7b07ea39d41ed889719e934ce6058c2d0a82161c69686551b1e36445e48de71a6632c41898b869e13072c7044cab826232ac7848cdd12be25ac71c4c0b99561ac471e8dd502f6302a785c9a31e163cbc5c08f3517cd3ac64048d349d0329345928a0b16ca399c7348a3508de180455c8e811cea30b40a38eb09a4725f44bd8bfc936725e47278ddf1a9a3074574854b180627ec65f8e5d1cbe25f44bd8a01015626cc5e78d231e3a3c8460c8f4913f1348e60e8ae90a96300c4fd8cbf1cba397c4be897b146a398c5fe89f91a46306405681131c7126ce52880ab16ca29e44c28e671cd231144ec89d7146628dc4d98b3f16b62f047a18cd71d1926ce5288c1d01562ba42a58c03130a399c71b826913f632fc72e8d511cbe26cc4db8a351cc6345c731897d12f62ff268bc9f91a462d6460c8d171df632b2568c36b19913a3e5428b67141a29547478ad89d4f3a9c6218d51197a286c5684e9f93a63a7a66ec991026227347848d67037632ea666ca0113f63d22753cea7199a253c51c8a33146a28dc5b28b3f14160af466e8d1d1c96291c7808e4917763cec6538a0113f63d22780cf0116be32143b58c810cba30ec6ba8e271aee35e43b98aa71a0a0eac2de8b8a9c97337468e8e4917763cec753894f194e33345008a3513f63ca477f8f491e013bfe15e8efe99bb3a9c4a782bd14162cfc5b28a33146a28dc5348f2905d233745268c851902392c70a4cdd99ba32f46a88ea71932253c7248bbb1e02269409885f711ca09a45ba894f1d4e0ba415e8b3f146628dc7948a471e6d2dd65e78f1d1342291c64d8b2316ea2d8c5aa8bf706e621846038adb1e5e37d45c489891bc22f6c6024b8997522e2415e8a0b16f232647348a7914e229a467f8acf188a39ac5848b0713d211047368abd1baa03045e580d513ca302c4aa89c318a52dd67248bbb16ea2bc459189a11e261fb41428df51cda29dc61282e9057a282c59f8a791cd6319c2f18ca11a0a2b043b9840d1e3d2dd66f08bdb1809385632e8bcd081a389c6bb8aa71c292bc617482bd14162cfc5784f3794162d9479b893d1c4e010c6bb49a599ba32f46a88ea7193239a44a78e49177629e45388a691e52129c54e8bdb188a30146f089a51c922eec5ed8c051bc229e464c8e69153a31144a78ea705d20af45058cdd14e229a47948b75164626a47718b4b16c62d5476d8bf712aa06cc79f84a718ee2cdc59187571b4a370c6b88a8f188e05ac4628e791a013cfe6fa8ba91e7e3cc2771ca79193239a454e8c45094e2e247718af51e6239b414284611bf236846d285b91c62276c5d68cf1077a2e5c7064b7599ba32f46a88a1b129e2dd464e8d73193526965e78f1d1342291c64d8b230fda26945b18b5518ee2fdc6e882d51b8a2c726e8ca791cd22a7462284a7057a282c6fa8dd117523cc47a582811795269653c8c991cd2311456482e9057a282c59f8a33146e269417482bd14162cfc5b2812705aa371c62d8949127a003c7138d7715de2e644cf8aa71a0a178c73249a59bea3cc4578c0c10e9a25245788d049ae331dc59b8bad1e960fec6b84e31967635c278eca47179e0ba415e8a0b167e2d9451c8a33146e27ec5348b5b1e3a325c0058651127236f47138d7915de2a9c73b8bab1c613a9e50a8ea71c922eec4d28113015a286c5688cbd1aa2310c6538f3b0cf526964d28c431aa232f450d8ad0934b26947808bb916b22c5c5a38d1d129e326466e8cbd1aa2) (ReplayFast.packedGroup 6 0x29e44a78c671bfe2ed45478bb1179e2b243df8a7114d2372464c4a5b985632d404e8a5a9cc72d645388a3514d230ec6dd8e5194ce2c0c5764dc995861ffc7174dff979e269c4a78ac90f7e239462a839d183a29e46338e4914e229a459889d51666272c76489cf17622e645618e2f1602340c3ff8a9b184233846ec82a702ce310c6b38bdb14c225b44ae8987180a353c60889991c023b2c5968d7f15962cfc63a4e018f720da40518e011b9237fa4d9c94f159229c4534870d1a062b0c7174e83966a26e24cdc99b1a6d30a65388a69055626e262fcc5f0dc6281a4bdcb9f172e346a68ac97712ea2d845fe8ade92f329e44a78c67176a27545d888df1ba604b45e7840d00be2b243438c55073a30747248bbb1aa237646268ed7182e25e45b6852b1a2a25ec53c894f15923b5c60b8c6713aa2ec44728ae90a9628e45198bdb18f23bcc6148e831d5e2f9c4ec8b5701ea360459f8bf492f730146a78d4d13b225ec76c4d159baa2d7449c8c6f1a2925e653c894f1592237c6e98bb5025a31541ce8c1d1bb23b5c60b85df1aa2319c4ea8bb11492103402f8a35146e27ec6568e9d1de625e46028c1f093237540058db31b6a15544daca15140d25e60968c55073a30746ec8d5111be374c5e78d4f1a9a253c564868718aa0e747248bbb00be103462689d91db225ee3848e4e92fb13bc63249b9958638ba727ca151bc130b64a78ac90f7e29a46168ca318b137f64238dfc9cbf1c2453a498b931637e265fc9af1bf1262e4c58df49df302ac77c4bbd84422ef2734ccbd11ca2afa71bc499148a37c2733cc03197a04c460289f9180e2f9a546ccbd11ca2a3270dc43d1bf5382612c8d3a940b2d3c49c4d8d944e28846bb86511be1294e5b78a81025a169c529899b97da3872610cb01139a269c6738c2106be1e8c4cd4c21934e27341538ce09e67036444b8cf89df329445ee4d1599f62aa468a4c37873a30745cb84630cde1dc460c8c37195a2b347a38af90f562c9455f87d71df128661fa8a0b129134ee69c8a3b1a75293e52782591a7134a615e8d289bab2d745694ed198a23b4264cc9a7193127a668d89e919dd25465b787d31c5129ce60f8ade92ff2de45654c1f9406307a7a3ca031e8d374e6e98f289c5f30047944c439406310a4ccca031935306e0ad87431be126067568a7c9dab1f8c6764cbd9592253a612c0751a3526f603a8855166a346a635ca4504b22b4c6358d369b6336dc6d881cf0cc6160c53e499b933626f2549c2851d252a465488a8f152630946338cbd182d3a367468a3f1a163b5473f4e8d9dc219fc1fa8d0a9767280c4e68c1f18f22b7c57989ab17f6057c4ecc9fb14022b5c5db49d78c86275c4ec8bb315222a5c7464a5d9bee29744728ac9129d29764fa843d165e330458b8b0d164a2c9c52e89810f7e27645e78bc318362f3c5e189990fba33a462c4c1b98b2273460d8ce11ace315c5cf8e2f12fe2f944a94c2d9e5227344e88c01185a29cc4a84be59e52275453c894f1ba62ed460b84231da60b145428b6b17c929ce4ea8a9314e62ed262cca7714e23162504ca491a6d2976564894e94a72a040a88a531991344e3fe82711a252a2e259867f14c53bc64bb89751d092e764648b9d1de134665a18a811a31303650783bd18193bb65ce88c91dd9328e4d38ba319453ab652483031d593a0e4d684f31d053c9e59a817b1e4d30a64d18c289427284c5018a8a94fb29f45048a5c98b331645608dd4984b31646128dd492a32b042a94ed188da3b42662c3db19892ac61478ab0993f0bfc64f4f4396ce3d0a75dc9ad1d753b1e5ce8ec6990f29346434e7f948e39fa55cc2d715712bde3948af695f725a457d4a4b948a36b2788c9a71e213cf65258f3c9db325a476c4e7b939639ea73ecb571cf92f563418bd49b0b268c6c24eb994963ae2581ca4b160539ae7358c4a9dcf29147734e439496390a4a9c95312a127f64fe8a18991f28d451b8c8e929b25346a649cf9e522ccc5988c4b153a04c45388a6913222cac4b78ac31802273c1558c571c4a257c4ad867a97a72ba42a58c031c9235fc79e89f91a9d3b2e7948c4b153a0cfc5388a691d96346a5afcb9f19dd317e7948c4b153a1efc5388a7714d22e3c3418ac1134e2a6c62f4aa191922cfc50787050eee389c33f8d3495132a246ca8aa116d6296a5a2cb4516be290c51a8bd3067a30ec5f787731e66396c16282f7184236546c68c69140a0c5c7048a69146e29c451c8b651ab2386c5478f4314b62f3c2188c2a98432cfc6104c5998b23ca65018f28930b2c9c0b58ae09d4f0a140a38a59929a35fa4a9cd7f12ea253650a8e4c9c5b290c5a98e2c9da31f4c7688d0a98cb0fec6324a9f8d62339a748c9a7171e07c47484ddf8792231464a4c11964e37d2613cb711bd535865808d60998b11846624c5792ca258c6b34e9798ce1c5c3508e969cbb274472e4ab1901a2fb4637853b1562320a657cc57195d30b66168c269b0330446c04e4d9c9a377a6aeca9f1ab92a8654f8aa09af72a7c6bd4e419c9a39024b8cac3055630024b7c96f12e235a2562c93b15893cae2438df8953f2a7c6254ec993963b2272ecb3505560d347124c079342301a64cc56f072e338265ec56f17613c960bd8f249d5f051c7574d0393922cd46814ea58fe23a926a9cb5d0c162f72535cae90a96))))) (q (q (q (ReplayFast.packedGroup 6 0xa344f44f0d9b9229e44a78c1718ce28cc51b8bb513aa246c5d88dd31e1a2f3c5418a49152e31fa4efc94f159229c45348f271371317e51a8c3b16e22faa786ca79129e2ed460b89cf1236374c63389d517622ea46e48a35146e292412c8f0d093228543678df1001630ec6d98db50aaa317c4ef8b711c85277e6e48a4909321b3c6f8800b04b228dc51a8db50aaa2f1c40e8db319222ba42a58c031c922eec4fc8d4f1c9e35344ba897713be2dc450c4f0d94f2253c5da8f0d182e273c48d8dd31cd62ea462a839d183a2ba44cc8c1f18f2301454e8ade978b28547248bbb15d21b3c4648c79194e2bcc79d8f451d0a276262fcdc914f2253c60b89fb18bd2a766e48a79129e319c4ea8bb104b22a745f6853b1c922eec50a8f3b14f2253c5798dc91492305c4e78c6713aa2ec415d8bef178a1b8c5694bc585762f145f78e491776285479d8af3194e37245248d9b0862312c4ec8a0b1a59366e6cd8bc51b2e353c6e48259149228d451b855513be2dc450c4a9d9c922eec50a8f3b15e6372462a839d183a2a744ec8a991832237c27b8a4e95332bcc6538a0113f62da254ecdc914f2253c60b8ac918aa0e7460e8a7114d21b8c69d84f718323c9c5618e2e95a72764625cca716e23a1456a4d2d87ea34b24efca151c9227ec4ec8a0713be23247428d7e9e1b29e44a78c17139e246c6e98c6713aa2ec47358ba91b9231541ce8c1d146628dc5248f0d189629e44a78c6713aa2ec451a8b5915a6002c61d8b711c85312e4cc8dd91d422a0c54bc51f16ca283c6bb4baf942a28d44fd8ef5140e277e40489df175e253c54b8c17166631541ce8c1d18962a745748a3914e228d45348a9913fe2ea41e58aa91d9e2b047648b991a122e5c7948ecb162e2c9c5908c79176e2fdc6348c2a976f39245dd8bb715d2280463c8ca715e63cec56b8a0f1c222cfc7428f449e533ca45018ec916660cfc3df8bcf134e2b0c60087ff1a062a6c68d87a3164e376464d49ff94061e9454a8a8f13be2ebc4a78a97182e2ccc6258a9d082631541ce8c1d176e2ba450089ff14d22a646878d35172e2e6401b8d391e522e5c3d28a9513be2ebc4a78a97182e2ccc6258a9d067e2ba451c8a7113fe28d45348a991b1e36445e48d9519a21c145d28de7171a22dc7038b870e9a30bc6d68b1716a633b4677802318f225c45304d398662074469c8a87064633aa69ccdf11d922b0463f8d391bca28944cf8ba51ada358c0118db713ce31e464d8de715e635447508b8d15ae32b444f8969183208ac7914a2583a2312c54e833f147228cc51b8a6916ca28945138bff1ab6385c58b8b5f1a713c365248c55073a30745198a3715be298460f8c4314ae37647508a830576283c6ce49cf9342273a6e4ca79129e305c5388c591b922a447864dc994f2253c60b8c591b922b243df8c671bfe26ac6898b011b92253c56487bf14e229a44e68ce7126a3b9a580cbc31602290c65b895d1b92253c56487bf14e229a464c89c9158638ba4aecbb1151e2a545da8dd31666272c7648ecb0146339a580cd13135637fc53c894f182e31646e48ac90f7e239462a839d183a39245748a71146a29a46188b0114f2253c60b8c591b922b243df8c6714e229a45478bb1193227245618e2e96032ed45988b3313963b244e78ce719c22e645618b8f02ce0a9c7178c111602340c60f8c791ace301456f8af312da25744c38d4f1c023b2c5968b211afe2fdc77a8b3f15da276471386251192374a576cb5314e228d4534865d0d4a360c5768e2c9a2729c45348d131bfe29e44a78c1718b226ac5c18d51132e30c45228dc915d2152c6018ac9067e1efc6338a39146a2c0459a8d031392339c6708c99054e2ec45478499176a2cc476489cf1ace25744c38e011d96325458b8b2d16422e9466b8d4f180a27e45f38e631d05335e7248d7f0bb62cfc5e08cd69a272b0c7174e83848230aa4cbca7114d2265c74149ab9bfe316453c894f182e29c453489a713562e0c6a88997158638ba4d5c9a7178626ac4d889af133a372462a839d183a29e44a78ac915d228cc5388a35146e29a44cc8c1f18f2354456f8af313b228345618e2f1a063c9c5628b850e1a30646568ec90c022ed45b38a8517c62dbc2d38dbd0cba344c5a48dea932f295c5e18dc9129e2b2419f87bf14f2319c62a839d147228cc59a8d03158a2e1449a870d195a265c7648bb5151e2dbc2d38bb113de32546808b97162e2d0c5f44dc994e229a46e44ee79a063a0e5618e2e9707253c53c8c4317b630146a78b8314ae37fc62c8c17159204c47248bbb146628dc5228e8314f2253c60b8b2b16422cb458b8e4914e228d45348c4313322f6c5308bf7148a30146a78d7f12fe3b9c71d800b11de30ec6dd8ecc9d073a0c5228a571bfe316453c894f182e28cc5388a77146a28dc5348b591cc6002c6388d5d150a283c6bb8e509d072b7c04c89ab1976283c741894f15921efc53c899f150a33845da82351d9226cc5e14e839b7a3a0c5ad8d7f1456393a741ca79129e305c04c8ac917b6301419f8c6714e229a4120800b0c4e31c45d88c0b17ee23147418d009ca319743528e5098e329144a78a79151e12645da8c7116663b2a638cd4f1c9231c464b8dd312fe01d46bf4c0b947229c451a822114b537fe62c8a79129e305c5388a691bfe27245618e2e9bff) (ReplayFast.packedGroup 6 0x37cc4a78dc914f22ffc72f8eeb180a353c6a68e491776393c4ba8977166a2ffc72f8c050d9e353c7868dc914f2253c60b8c671592267c51f8a8115062ed44ea8b33139e2ec46b68adf173231d45a18b3f14f2253c63389d517622a5459989dd1c9235fc5968d4d18aa0e745dd8a33146e29a45e78cbd067e239475e8a79129e319c4ea8bb1152a2ccc5968c55073a30747248bbb14e229a45e78cbd067e239474f828d15c637647658b9f188631645618bdb113209647178c0505561cdc56f8ddb11be393c69d8abf0576147c4cc8c5116b23c3a75eccad1aa2324c62189d317b635b46028b991c9e2afc5b289990d9e3af471b800b178e2fb440e8ef113b2282c6de8d2704b21b8c69d897b1a152cd659a800b1b121b8c4ec8ed119662b7a59acc051c922eec727897712ea2ffc72f86cf129e372453c8eeb1a9e39ac75c8ccb15be2ff46bf4df39ba637cc4a78dc914f23bac6a78e6b1e1a305c564833f18ce39245388a691656273c6148bb515862dc45478e2f17622cd44de8d1b1afe2e5c5ad897f199624e45778e5a9be72b7c5ac8df3146a30ec5b88e429be7002c75c8df312fe28a46bf8de11df225d44bb8e8513b136265f686cf142a253c6e48a791dd6295c7358a33146e36f469e8a271b1209643898df106622f1c6c9881d14c52ffe6028f0d14f2253c60b8ac911ca39245dd89a3164e262c7274eab9b921d6c53c894f1d9e2a0c7358a33146e2d9450787051d562ffc6ce8d910576260272fc99918aa0e7460e8e5f1bb230146a78d4d15b227646e48a8315d231e46028e6b1c922eec5198a371c9e2d9450789751aae2f3456acca716e23a146598ad49cbf30146a78d4d15b227644a78ac90d0e39245dd89691cbe30146a78d4d15b227645748c79194e26647358dc914f2253c60b8c55073a30747248bbb1d9e393c4ba8cb716d22a6454e8c19176a13dc5408ad29cbf374c4258e5f1c9d2b4e1408ad319912b665748c79133230146a78dc914f2253c60b8c55073a30746338ac915b230147248bbb1c9e266462a839d183a30146188dd914f2253c6338a8f176237245408b6715d231e46a78e6b1e1a305c564833f1c9228cc51a8a371416355c5e68cb7190a35fc5b88bd917d62d4c5cf84f717ee377c60c4ad9976a275459989cf17622b7c56c8a0b16ca372412c8e6b1e1a29e44a78c1715920cfc7248a33146a28dc54185f51b3a3bd415d8d7f18fe33545968dd3173e309256ccdd91dae374c7678a9c996f2b7c6148cb6986337245408b671cd628cc51b8c31141a17d45f18bff127a36441de8eab14fa022c5b88cd29d372ccc74d4bbf8c0213dc5f58bbf15b139ae5248dc8943335344ec4f0d9b92292453c894f182e319c7868a8f176221546e98dc9159231541ce8c1d14e229a450c8bdb188639ac46f875b183237647938ac31c5d39ae7358c55073a307453c894f1432307c60b8c671e1a2a3c5d888551ba62ea46cd8a97129e29e450c8bdb188639ac62a839d183a307c60b8f0d1b922a045d48ae90a96300c5648a71146a29a45e78dd918e62f9c72e89f9160630647938ac31c5d2a5e4a78a7914322f6c6218d511cd631541ce8c1d183e305c6338f0d151e2ec442a8dd31b922a045d48e491776353c6a682810d9e2a5c7278bcf12ea25dc4f48b591c6a28d45b88bd893d32da44f48ebf1be22d2c3898c491c392da662a839d183a28044fd88df0dc630645b489d893d329e44a78c1718ce3c345478bb110aa374c6e48a8117522b2419f8e4914e229a40058651178e2fb46dd8e29103a332458c8d0b173e32a45cb874d13d22cb46bf4a1994f2253c60b8c671e1a2a3c5d888551ba62ea450c8d9b143230146a78d4d14f2253c60b8c671e1a2a3c5d888551ba637245d48ba31c922eec5e78c1b1886329c4c186e313b23b4456f8e5d19661b4c5fb8f3b195e35fa4c1cc1b18862f3c50c8c0514f2253c60b8c671e1a2a3c5d888551ba637245d48e49177631cc5fb8e5d15be260c50a8de09b371b3c6064ed196b23b4451a800b18762dc45ec4ed18d9e3ae24c1ca8f13060a043678eb900160cc45e38bed1b2620745ea8a629cbb253c56481311852301a639cbcf1b923c345408a8f17522d446398cb91b5e302a60dcbcf1432301453c894f182e319c7868a8f176221546e98dc915022ea4564813118aa0e7460e8e49177629c451a8a691aa2376460d8c55073a30746ec8a79129e305c5648a7114d23c9c5618e2e9837306446f8b0315be2cac61489a11586257c7178ac5195a306c72e8ea91bc1306e60d87431da12c0e5e78b5916062f346394a19980a29e44a78c171cd6372462a839d183a2b247248bbb14e229a44cc8a19179e37646cd8b9f1c9e32dc27b8c191e4e2b0c7174d9b942a39ac4cc8c55073a30745748c79194e30146a78d4d14f2253c60b8c671e1a2a3c5d888551ba637245408ba91c922eec50089fb1e760a045698cc911be1b8c60c8b6913b132de4a78ac9026229c45348adf196e2684561895f1c5e39747544ad3980a353c6a68b67146628d451b82bb0a3e2fbc6ce8e2914162d2c4ec8a6719662b7a50cce6b133235446028d4f152f3c3453c894f182e319c5478bb110aa374c2118dc90eb62a045b38ba915920cfc62a839d1c9228cc51b8a0f181a36f46ce88c91c3a0aec6bf8b1916de33245968cad173e)) (q (ReplayFast.packedGroup 6 0x30440b38cbd1ba63b3c6a5823b06b6006a6a5cd4b0bca12f412a4d4b9a960404226881705f5352e6a58d491a8e35146f186e5025d378e4e78ae90a96300c7248bbb164e262c72789f916a6253404b885301f2354474f8cad1d362e646fc8b2f1cd628e451a8a3716ca28545a18de3182625b45058d6713b22c44582854f17f20d2c00680f102e52fe652c8bf91bae20cc44a4dd79bae373c5b88b4498272d945198a3718253aae5f38d8518aa0e744a78a7917fe2f6c6218d511e1a2a3c5da8ac917863a7c6568bcf197a374c6e48c7f15ba147a782ccbd1ba63c1453c894f151e2ed460b8b271e1a2ba42a58c03159223944d189cf1822262c5c08eab16a627e455d4eab997a374c6e4875b150629e44a78a8f176a3b3c5ff8bdb188635447358f0d182e2b2462a839d147228d44fd8eab1d363a7c5cc8cad155e3a1c69a8d0b1a7a115c0ee8e609e0b18545aace6b1b9231fc6048c8e955f39ac6e48a39146a14ec2368bed1b3234f45578c2a997b253c53c8bff17b6310c7868dc9182e2ba42a58c031592239462a839d183a319c7248bbb146a32f45e18dd916aa37244a78a7917fe2f6c6218c55073a307465e8dd9150639ac7758e3696ab307c5938ae11b0a3abc54989a317622f9c727894d14b237e45478b55090e2ed44ec89cf0bea28347824b519b5e32e45a88c0a9c6f295c53c8a3314ee28dc6068a0f1b7a002c71b8d5c997b32f44a78dc914f22ffc62a839d183a3a3c60f8eeb18ce2b2460b8ed7176a2a3c5d88b6717b6310c6a88e6b1e1a0cfc574854b147228cc5ad8ccb127232e46d78b3f181634645a78be7195a2c6459088c51da932f64a78dc914f22ffc62a839d183a3a3c60f8eeb197a319c5648c171dae2ed45478bb115022f6c6218d511cd63c34574854b18060cfc7248bbb142a30345e78a4b17ce2c8472e88c5166e32b45b78d1900da2d6470e89f91ce22f4a710cb67146628dc5b785a71c3e38846ce8da9187e23cc52f4b37966e3b52747ccbd14f2253c5648c171dae2ed42438285168229e44a78c17164e3c3456488e518ce2a3c5d88ae1179e37245198a3716e23a3a5a0c94d13b132f66e48a79129e2b2460b8ed7176a2a045b38bff17b6310c6a88e6b1e1a2ba42a58c0311ca31541ce8c1d1c9228cc51a8a37197a2e5c03a85ab0fc630646568b6f1682169c6208d7f1b02353c5df8dc917fe39ac7868a79129e305c56488e518aa0e7460e8be9183e3bac6064bbf93b228345df8dbd13f238747238eeb183d2d0653c894f1592305c76b8bb518aa0e745ff8bdb1886354465e87e3195a2dbc03a8c67151e2ec45b38e6b1b92239460e8a3914662f3c4c28c1f1dd62d044a78dc914f22ffc62a839d183a319c5648c171dae2ed45478bb111ca2f3c4c28c1f1dd62f6c6218d51197a1f8c6568b6f15022d9c7358a33146e01b45058e8a968329d45a08b5b140a332a5f4cb27135a37e2620c2750b4e2dbc53c894f18ce2a3c5d88b6717fe3c346e48ac911ca31541ce8c1d15d2152c51c8a3318822d047758be9183e2c5c5aa8dfb0a022f9a53ac94f15921a1c7248d8113b225a44258a7514b133964a78dc914f23bac6338ac9182e3b5c5da8a8f17622ffc5ed8c431aa23c3419f888118aa0e7460e8ce519f211844f88cad192a2e7c4ef8a53183132f64a78ac911023c3453c8c67182e3b5c5da8a8f176233c46e48a8116ce2ffc5ed8c431aa239ac4728c55073a30747248bbb15d2152c5198a37142a393c7268d4d197a285453c894f18ce2a3c5d88bff17b6310c6a88f0d1b92305c574854b18062b2419f88e518aa0e7460e8b79165a33cc53c894f182e2cb46e48a8116ce2ffc7358f0d1592239462a839d183a2ba42a58a33146a28dc5078c0d1e8635dc7758b490cba307c6138e9899e72f3c4c28c1f14962f9c72e88c513f233b45ac8b371a3232b265ecd7f167e3d0c5e78985183e3bac5ad8ccb1a32002c6568dbd166e282c4ec8c03148a301465e833f110211843f18855109633cc4f88ced192a2c845958b9f17ce2ef44fc4bff9cd63c346e48a79129e305c564888118ce39245dd8a33146e30146a78bff17862f3c5418e4f1516374c76b8bb5151e0ef45d88d5f14f2253c5648c1717fe2f0c5458dd31dae2ed460a8aa318ce2a3c5d88b65146637245e78a831cd628dc5078d77091e016c6de82d1180a39245dd8e4f142a397c6a78f0d110228e45bd8a1d19e2356403a8d7f057a2d546f78c8a982b29e44a78c671592305c5ff8bc31516374c76b8bb5151e2ec45e783bd146e37245418a331cd62d945078dbd0ffa09c46028e491776393c72f8f0d1102239462a839d181a38745bd8b6f142633c45cb85ab0fc630544cc8b271c35357e6af8d7f01b201d4678c5a319e21dbc67c4a8b96ca28cc6e48bff179e2a0c7358a37141e35dc28f8c051c922eec727897712ea28546a78d4d14f2253c767875b0e0a31fc7568a8b07ea23244ec8e851afd28be51a8a37145e28c41094e5f9b922ffc5e78a831cd629e44a78eeb1cbe253c6e48a791dd62ffc5e78bc3180a39ac60b8ac91c922eec76b8bb51be62ffc6e48bcf150639ac5ac8a57146628dc5078d77199d37ce56f8c0d1c9e28ac5654e5f9ba63b0e52b8a33146e1b3c50787051b7a382c0058ec297ff30146a78d4d1cd6372453c894f1c922eec5ff8e5f1dd6) (q (ReplayFast.packedGroup 6 0x35446b78ba906ca278c62c8259194a06ac5f782bb1a6e34ec51e8a8312f2376460c8d4d1e1a253c5648269082631541ce8e49147228cc50e8d5916da32b4662897d12d22be45104d6f929e3aac53c800b164e37545bd8dfb180a3c0c4cc8d511d32290c5a38a8f176a3c3462a839d159228e45198a3716ca287450f8d5916322db465687491d3a39ec4cf8d6f18b13c0e6a78d4d14f2253c5478bb516f62b244728e4917763bcc6048b0f1e062f0c5498e4e9bf729e44a78ac911ca31541ce8c1d15d2152c5f38c1f16363bcc6048dfb0366253274cc00b164e37545bd8ae90a96253c53c8c031592239462a839d183a3a646a78c0513f2307c7798e469d333aac593800b1baa2dec62a839d183a2ba46a68e9914f2253c574854b1de6302458d8b2313613a6660f8c79180a2b7c6538d4d1c922eec7278975145632cc510cd7f057a27626eacf0d129e29e47728dd498133c344a78ac911ca29e46fc8dfb133a26bc4d689a3170231644ec8bcf1d2e096454185f5191e302469e4b4794f2253c5bd8f0d15922394574854b146628dc5a38b1716c228847798e991bf237ec6a7899d135e26b44d18b811a9a31644ec8bcf1506323c5068c0e94433c345b08b6316ba31541ce8c1d1c922eec60f8c0515be353c6bf8a2b1c9d2c9e7868b2716ba29e44a78b7b1d56319c5d88b1716c229dc6ae8a211ba63bbc7868b6316ba31541ce8c1d1c922eec5748c1f18f230147a28d151c9d3bbe4a78ac911ca2ba42a58eef1dd626c65f38ade94432dec5108ae90a96253c6018ac911ca35345798d4f18f23bbc4fc4a219e1a2dac4a78ac911ca085c51083f51c3a27645408c59136233045e24b279e1a29e453b8d5d16d62d9c51c8a33143a3562775c94f1592239453c8ef30a0237ea755c2411e1a29e451c8a3314ee2d5c5ff8d5d16ce2dac50e8d5897ff3c3430a8e7c9e1b2ba42a5894f14f22b244728c55073a30746338a3914e228d460b8f0d17fe3aac5bd8eeb183e2c9c6fc8dfb13462e045e78ed71ba62fa474c8b5514f2253c6e48ed71ba63b3c7358bff18aa0e7460e8eeb183e305c5938eab16f62b244728f0d1bf2268c5e78a830eb62fb46648bc317b6310c574854b14e229a474c84f718323c9c5618e2e96ab2d541208627176214045f38b5314b52fa676b8dd3129e2b244728a79182e3c347558b7b17fe31541ce8c1d1dd6307c5f48d4f07ea286276bca79129e2b2460b8bff18aa0e7460e8eeb183e2c9c7558b7b11ca3c346fc89a317863b5c5da8bdb1886354419f8dfb18ce2a3c5d889f3166e32b45b78ae90a9614045f3843d16ce37245e78a831cd639245dd8a39146628dc50e8a1f1c9e36f474c8b531ab13bae7558b7b129e29e45ff8bdb188639ac7868dc9182e2b2419f8c55073a30746338ae90a9628cc51b8a571dd632f45e78dd91c42374c76b8bb5151e2a045d88a1f144202ac2ed8dbd1aae387453a8b5116322cb403a8be7118a33b2710c6cf1d5532f67558cbd0d9e374a65eca79129e319c5648c17197a3b5c5da8a8f176237245418eeb1d562dec5ff8bdb188635447358f0d110231541ce8a1d0156388465687e319ca33c44258b40997b3724541894f14f23bac52b8eab16f62ffc5ed8c431aa239ac7868c171592220462a839d183a319c5198a71146a28dc5348cbd1ba6287c5108d771b3a1974352851f0c9209247568c4d14fa14745c7812d18322dc42d58e4319f232a43808d3704b22ec265ec6cf1d573aac5cc8cbd1ba6253c53c8bff17b6310c7868c1718aa0e7460e8ac905021c145da8e9b1bb13aae5ff8c55073a307453c894f1b9232f46e98bdb1886305c5648a7114d23aac3ad88df1bb230647938ac31c5d3aae5ff8c55073a307453c894f1d56307c6e48cbd1ba63b3c7358ea10a7611b47628a3f141e36245e74ea197fe31541ce8c1d14f2253c7558c1f1b9232f46e98ecf17b6310c6a88e6b1e1a319c5648ea118aa253c53c8bff17b6310c6a88cbd1ba637247678d0b1a6a10d45668b97073a30747558c1f1cd63c3460b8ac9067e27542ea8bb5192a2a045cf8cc905763b7c28f4ea197622a3c7438995176a37c4005865117da34f47508a3f1d3e3b72755ca79129e372465e8dd31d9e39ac60b8ac911ca319c7558bb113aa26145da8bcf08461d6c5178cbd1ba6372453c894f182e2b244728c671d562ec44c28bcf0eb627545da842315022f0c7678bff17b6310c6a88e6b18aa0e745388a6912a238a46568b191e0a14ec5f68cc9173e2b144dc4f05997a374c6e48a79129e305c56488e518ce3aac5d88985179e1d6c4ea8bb508462c9c7678bff17b6310c6a88f0d067e31546858d35172e10d467685d5159928be259867f0a3e28bc7568a62945f123c33f8a2f1a693aae4a78bff1e1a2ba42a58ac911ca3aac53c894f151e2ed460b8b271b9232f46e98bff17b6310c6a88e6b1e1a2ba42a58c031592239462a839d183a39245dd8a35146e3c145e78dd904b218544d189cf1d363a7c4c58b99195a393c4fc8b5318222d4c53c894f182e2a3c5da8b331b9232f46e98ecf1cd63c34564833f146a115c64f833d0746299c4bd8d1098232d0c6088a3f1c4e3844705805b091e19fc53d8c5f0aaa052c5d74c119b923c1412c8a79129e2a3c5da8bff17b6310c62a839d183a37644e98bcf1592239460b8f0d1346) (ReplayFast.packedGroup 6 0x393a59dcbcf141e28545b28bc30bbe253c5648a33146a28dc4fd8b3b1d3e39ec5d48c59150609645248a411aee07ac247851f078e34f475685f5140d2ae6755800b1e1a253c53c8ed315722d7475f4ab9942a3c344a78a791da63aac55c8bcf141e1c147058b4d1c0a2a1470e4e05929e2ae45e18bcf1c0a319462a839d141e3aac3828e0b168635446568afd1e1a253c53c8ed30a762b241348c1d164e1d6c5cb8bb498cb316462a839d141e3aac3828e0b168635446568b3f15fa3c3453c8ed30a762b241348c1d1c922eec5748bb51d3e2fbc60f8c79180a2bcc7a28de11de2276416b8b969c0b253c55c8bcf141e3aac3828e0b167e2d947868a791da639245dd8a3314ee28dc62189991e8e2f6c5928c051bc2262c62c8b27150629247028d5c972f342c5cb846318ca30624c5c94f159223944d78bef13152ae64a78f0d14f23b4c56488e514ee2ae45ab8bdf168e18546ae8b2718b2269c5c08a1f1e1a2ae45ab894f17be2d1c5c08a7918ce18545d88ed314ee35745938c59072e269c51a8241147228445bf829d174a2b244728c551c922b346cb8bef1bea336c5928a589b2f315455c8f0d146a090451c8b57129e2f7c5088b7f053a2b341ce8c33195a29e47698a77168e18546ae8b2718b22dac1408e1d133e2e946cb8ac90b2e30747248bbb15d2307c4cc8c79180a2bcc7378de1131226346bf84e713b21dfc6a08c3708c63064056847f1d5130de786894f14f23b4c755865b0a762b243df8c55073a33ec6858b9f1d21287e6a889991e8e2fbc5928df497bf3c345ab8b6514f228e45198a77167e2f7c6ac8b6b1ab92ae66cb8eab0cb631541ce8c1d1c922eec5748ab91e1a253c53c8ed315d2152c6018ac90bee31541ce8c1d1c922eec5b18b61143e30dc6f08a59180a399c4fc8bdb17ce11ec5cf8351093e310c1b98ace943f3c345b08b6318aa0e7460e8e4917762ba460f8c79180a2b7c50f8f4495732ae44a78eab0ee63c3456488e515d2152c4d189d7084e396c4eb8427129e2b244728abf13463c3453c8ed31d562ba42a58a77164e35744fe8d8513ae109c4a78ac911ca2afc7868a791da63aac32d853b0ee615cc4fd89fd13b21b8c52681ab186e0b1459f8d0d1e12343a526cf0d129e29e476982590dc63aac32d8a4d1a7630dc1628ab09b0b27646c2898b14161b8c5f38a6b16462a9272dcc5917de36144c58be714d62c8c60282c515be353c72d8d4d0ed6276255ccc1f133231e46028de115722bcc2738c8313b2282c62a839d183a28d45b88c7b0182306405681131d512ae67a28eab0ee63c341628b711cb530ce5b28f0d147228cc6194c8394562b7a593cb6b05022c9a4fecf0d1d561dcc6c082c516e2396a4ebce49177637844a78c0517b6310c6a88ac911ca2ba42a58be71b0a0dcc4a68eab0cb61dcc2b987bf18aa0e7460e89d7146a27ec5b889fd0a9e11ec4ec8a0b190631ec55c80c10dc6376460c8c59139a06a43c18e911ad603fc4dd49fd9c8227f25f7ca79129e319c0d487831cb129365268a0b16ca3c344a78a791da63aac5198a35146e299c32e8bef1aee394c6068a83176a06a462c4e5385763c344a78a791da629dc7298a810dc638246ae4e5394f2253c6338a6918b2384c3c18e529907253c53c8c0517b6310c574854b17ce3c347698c03159217dc62a839d183a399c4fc8b9f06a2127c567cc19159e118c6414c379e1a253c53c8ed315d2152c6018ac911ca17dc62a8e49157e1fb44c48d7f1a9e301473389f917ce2e7c1a8849f186e2b3c641cba51905365e7868c55073a30747248bbb15d2365c58b8b6316ae2d845e2894f159223947248bbb15d2152c54689a314ca2f9c3f68f38978b307c63c8c0515be287c7a24d979e1a3aac3b98d97058a2dc472d4d97929e3aac56485f703ee31541ce8c1d1c922eec5748a351b2e30146a78de11a9a35fc734899918f22f147248bbb1b2e30146f08d4f1afe25dc4ba8d4d16ca3aac7868a79147228cc53b8a35168e18546ae8b6b086235645118b7114563a1456f8c8713b12f165fb8b1f178a130457b8cf713b22dc4515801114162b7c60c80c118f5287e5158de097bf09045ff4a119e1a29e44a78a77168e18546ae8b6b1da6196c2b989fb007a28443b88bde968f09042b98f0d147228d44fd8b469b2f09042b98f0d18aa0e7460e8ae90a9628e451a89fb183e2a344d18be7168e253c7868a791da62b244728c6714ee2e046fb8615176235743c18b6b05022c9c62c4b47985632d414e8a10964f2a0470e4e7d9e1a253c56488e514f2319c574854b151a268c7798be71bee2e040758e7d17613aae5bd800b129e39245dd8a791d562c9c5478bb51baa2d1c6e98d9718b2287c65f8c051a9e0fd46a68d7f13b2393c4ba89771d0932fe4a78ac911ca31541ce8c1d15d2152c5f38c1f163606a465f4bc5994e39245dd8f3b1d09287e5a388c91ba5365e5a38dd300162c9c6ea8eab16f6365c5938b471ba62a547248bbb146628dc6a783f516ca287c4648e4f1afe2f145e78a831c09365e54a8f0d15d2152c4a78c031592239462a839d183a30145f38c1f16362a345e78c7f05762fbc6cb8ca5191e27e45c089a914c92f164a78ac911ca2afc5e24b4780162c9c6ea8a79129e2a3c5da8eab16f63c3462a839d183a2d1c74c8a431bf630146a78f031332)))) (q (q (ReplayFast.packedGroup 6 0x3014727898b14d62c8c15e8aa493a72f3c5418c59178620c453c894f141a291c6be8bb513a63b946ae8db519222b243df88e518aa0e7460e8ae90a9628d451b8bdb183e32fc5f38c4317de26bc5bd8b1b1aa239fc6fa8c4d17021fc434f8ba119d135f66ae8a33146e35f2772cd5d1dca02ac2ed8f3d15d2152c6018e4915963b940558d5d1e7a2ba42a58c0317fa357479e8ae90a96300c74286d313f13a167248bbb1c9e25d44bb8e8497fb27646a6894d1a9e25d44bb8bfd13f12b2e5658d8112a629644fc89d912ee32ca772ca791e1a253c7728b5d14ae357461d8e49177628cc51a8a371d7e29143288a5118862bcc5ed8c051c9e39dc7248bbb14a2310c50a8f3b148a357461d8ad49cef27645058dbd1cee389c59f8f471c86320a528ca511ba629e4786894f1dca2d7465c8ebf0ca2291462a839d183a35446ec8e37181a2b744cf8a83176a32b462c83650e923a72761cce7139226e272cca79129e319c25583651cb129464a78a79197231541ce8c1d14a237646218bdb180a3b0c51f8f0d1dca2d7475f86511aba39245dd8e771c9e389c59f8f3d19063d1a528cec3147e294453c8f0d129e3b945ae8ebf178e207449c8c6f0ca229146ae8dbb1b6a36cc5388a77146a28dc4fd8a6915062f8c6bd8499142a39dc5e08d351e7a2d3440f87771a3e281c6308cfc9d8729e4786894f1dca29147618a37148a28cc52b8d5d1b7a294453c8f0d129e3b945ae8ebf0ca228545138ee118a129465228a571aba28cc51b8a51197229145e18f0d16ba357461d894f15921efc62a839d183a28d44cf8db905ae1b8c6ec8c9318b2310c7488b9f16c6299c5304db9947e29146ae8c9116e22522528ca0b1b7932e66ae8c91197229445058db917ba1b8c5b8894897bb36e44a78a791e1a3b945ae8cb914a22f743288a15141628dc5198a571aba36f473b8e27167e267c5e3881d0662364c56487bf18ce29a462c8a63171e0b5c5e78d27134e2a3c5d88397185a33a453c894f18ce2ec44ea8bb5148a2e7c5d48a71142a1b3c1408a4b152229145cf8ba9179e2a046f88a5717522ba42a5894f14f2300c7248bbb146628dc00586511b7a3b845058c171e7a30a44fc8bd31a9e393c6a68ef113b137c66f88bdd0e262d2c4cd4a9198b22a445ae8d5316d624e46d78c6f19f633f43b88c4e94c7282c6ae8c9114d2298c6ae8db514f229dc51a8a37181a35ec74389951e35298e6938e7f151e298a6dcccb914a2282c51b8a3314ae35746de8c911ba636e44a78a791e1a3b945ae8cb914a22f743288a0b146e28cc52b8d5d1b7a39dc7138b43167e2d3449c8c6f1b563244739840d029633ec6978cfc9b7331647888bcf10622dc44a44d2f8e3634ba65cccb9142a357479e8ae90a96300c6dc89f91b1a39344ba8977145632cc6c089d89b1b39246a68d7f0da627626dcce491776353c6f08d4d1afe25d44bb8e8513b131464a78a791e1a3b945ae8ebf0ca22f1c40e8c51148a295c6ae8db9147228cc53b8a371af612646c6894f14ee29e47868ee516ba3afc3288d7b09322f1c40e8c51148a35746da8db3146a28dc4fd8a691cee384c12c8555140e1a0c7584d8d9b7a36345118d791a6a34446ae8db51b6628d451b89fb10122ad45774d119a22118c0fa82db1aca31ac3d28d249a6b35746da8db3146a28dc4fd8d351d0e2024577ca070aa932e653c8f0d129e3b945ae89fb1d7e194449c833119722bbc6d38cb516e2355265acf0d16ba295c51c8a3314e229dc51a822117fe32d4615803b15122cfc6bc4e4396e2390a788c5691e212d8e5388a69089626e2788c9cd129e2b243df8a7918ce29c45348f1117622a3c5da85df1cf62ce44dc4dd592ea25dc6594d5d9aba3c346ea8b631d561dcc2b989fb16e235526aecf0d1baa2d8c1208a79147228cc53b8bff1aba2d9459f8b6b1ab137566ea8ab91ba6090462a839d183a39247578b7f183e3a9c73e4eaf9d56002c786894f1c9229e46028d4f1a9a35fc7578b5d1dca2f7475c8a5115be1b4c4ec4eaf9c9230146a78d7f1d5e2ba470e8c7918662ca458f8adf17ee329c7248d4f1afe35345dd8e4f142a25d45a38dd51d5628d45b88e8513b2282c2188c86986738746028dd51572374c1208f0d129e2b240fb8c55073a39245dd8ae9147228d47278c3301b239a44cc8c791aa232b40708af919ee2ddc26087ab159a2fda5bfc94f14f23aac0058f0d16ba3b9475f4eaf9baa2ae46e9894f1592239453c8ef31d5d2b36566829d16fd38766028f0d16c22b7c7248bbb1456393a6eacab91ba63c347248bbb1baa2c5c5ae8b6316ae2d8470e894f14f231541ce8c1d18ce392460f8ea71dde37ec5d84e1d980a2b7c6a78d7f1456393a6eacbcf1572374c786894f1592239462a839d183a29e46338e49147228cc6ea8b67151e2dac5428d5917620ef459f8e1d17523b9474b8c591426301460f89af14ba051c1428a5894272f0c55c8dd314f2253c7868dd516d62f3c54283bd1c3a3a5c62c85691dca2ea45198a3916ce356459f82711866284c6338a8f17621ff4564888111ca31541ce8e491776353c7278d7f0b4603647998cf119863a544cc4dd598662ae46e98a79129e2ed453b8d5d0016090462a839d17fe37546048d51167632b2604ca79129e39245dd8c4313322bcc5ed8bf71de6301458d8c09050a) (q (ReplayFast.packedGroup 6 0x26446ae8bed0dd6319c62a839d146628dc6598f2d0cf6256c4ab89591c4a359c4f189d1138a2ed46b48b67151e292411a8bd50d72388c5d88dbd1b9637344f68c631a4233646268a0f1925359e4a78ac902622f0c4d08a01164632ec59789910376359a712c94f159229e44cf8a811c4a3d264f08bb4940329e44a78f0d16c6316474b8bc31dca35745f68c9118aa0e7460e8ae9140227ec60f899918f230146538af312ea32cc7a48b7114aa276460c8a3b147e10341b58cd3051634ea52acee518aa0e7460e8a79129e307c602897515d231e45798ca713323c345b18c591d2e35745f68a0113f632cc7a489d9183229542068ad092eb39245dd89751c9d2d8e5e1894f15921efc53c8c6714e229a45b18bb319462ecc4a78ac902622f0c5b18c071342264477287bf18aa0e7460e8a7918ce39245748a7114d22cc44ea89cb1762315c6738bfb17522fbc72c89e10cee307c4cc8c791ba62b0c6028d5117ee38bc6a78c4d1c4a256c59488091e1a03d45ab8d5118aa0e7460e894f159228e451982c516ca2cfc5508bf51bb22db45628cac965335fc4078b2912de19ea651cbb5151e2ec465189c9158638ba5d9cb63178626844c88ee51aba32444a78ac90f7e04c462a839d183a29e46338ae914e229a45d98b6b17622a3c5da8b31139625b453c894f18ce2dac5d88a8f176a2ecc5c78ee51e1a31541ce8c1d1c922ea45f7882113c2307c4cc8dd3180a37646a78b85165235fc1628eec970b2f0c4d0894f159229e46338b6b17622a3c5da8b311322272c62b8b63026232ec4af896f037619ec4ab8d6692db338433b82a7046a2b0c6b38cbb1c5e25b414b8b71161e2c8c5948e251ada266463c8b85173235446ec8af31b623d1462689d91476022c6944b6b9766253c564813117862d8c60388e514f227545da8b6b1646343a5b5cf0d16d62d9c5c78ee518aa0e7460e8a79129e2ba451c8a33133231e46ec8af317ee2a145ab8e8d13b218941838dd318323b4c21184631846387c40e8d9f143a342a687cbef15c13a366ae8a33146e291c5068dbc97672e3c4a78ac902622f0c5b18c0713422df47728f0d0f7e31541ce8c1d14f2319c5748f110d621fc46e98ed316722fbc3d0899918f22ecc6a88c1917ee0fd462684631d1a3c341fa894f14f23b4c4048d0f08da36645ff4e8d976227545da82811d192ce64e68bc3129e2b243df8a7918ce29c45348ce1072e2ec45618a8f1c5e2ed459c8b31184235b25e1c94f15921efc4728bc3179e37e459789ad18b227345f789af191226445b18b2318ae339c6708df50fba1fc44fa8d671c06264c2004c89991233a46fc89ad18b226bc5f78bc3139a27ac6ae8c3b1e1a2ba42a5894f18062b243df8c55073a307451a8d4d15e6353c62189f916c2362c6c18b9f153e3062674c9d91bf226b462c89af17de2f0c4e689eb1aba36d461d8f0d15d2152c4a78c0315921efc3438e49146a28dc4b4815f19ce33a45cf8ba11b160f1c4fc8b731c8a337a4d6cdf919122f3c5e18d5d17da30ec7868ae90a96253c53c8c0315921a1c62a839d1c922eec74b8ca5135a37e459189a914f2253c7868e9713d62f3c6ae8db5159223946338a35146e2adc5e78d5d17da29e44a78f0d1d2e3ab46448db313f628545034ab784260f1c5c08ab714ca2ec45bd89d5181a2ed24d6c9f914c2353c6218ead1a9a35444ec8c4d135a391457d8e4e9bf332247728d5d18763c3462a839d183a39245dd8ae9183e31e46028af313b237e47728c55073a307460f89eb1aba30ec7868a351bd632244a78ee515d231e457989d9178631541ce8c1d183e30144f58d5d1b6a2b243df8e49177628d451b8b7d16c637545d98de117420f1c516869e9bd72b7c5b08b711bd537e662c8ca515be375472749eb99122f0c772894f15921efc62a839d183a29e46338ae9133a27ac4ce8bc315d2152c4a78a7918062b243df88e518ce37e45248a4318b227e44e68bef16c62c8c6708ce71bea15a44fa89d29bf32cbc4ce8c891786253c56488e50d0e39246a78d4d13b225a47228df9161a2c6c5248c59139a057c5f78b0b18ae337c52e8df71c56263c6fe4df99c9232246a78d4d13b239144ce894f14f22b244728c671bf233047798bb1152a374a4f5cc1f18f229245798c59148627644e68adf02be2d8c5fd8ce713d639644e9cdd3152a2ec2644cb6514f2253c6338bcf141a291c6be8bb513aa2ec45e18ee51aba3c3462a839d183a2b2451c8a33146e36f45418c59191230145ed8c1f13a6310c5f78b5717fe354474f8c69195a2db45a18d5a99132f3c51b8a0d1466291c6ae8dbd150631645e18831191229e44a78c671afa2ed44ea8bb11dca30ec7868e4917762ba451a8d4f1bc22e4430a89d314d631e44a48d7f145629845b08b711bd52e466a78bcf150631645c88bc3106229e44a78c67141a291c6be8bb513aa2ec46ae8db51e1a2b247248a35146e1a7c5558aa5161e2e7458b8a471dca357461d8ae9146a2c945948c7914c22dc46f54b9d9afe2e7473d8dd2954b291c6ae8a351c922eec6448de11a9e2f3c5418c59178620c45068ee518763c34574898b18f225246bf8a2b14c22d845b88dea9cf7177c73d4c8994f2253c6338bcf141a291c6be8bb513aa2ec46ae8db5146a28dc6444949948e357464882bd16e22522535ce491776) (ReplayFast.packedGroup 6 0x319c5dd89d517620964727897716d234ec5388a69133a31541ce8c1d1402253c7868d5d1876268c5198ee517de31646528a61188637645648a3d13c22e7c7928ac31c5d3b964d18a33133a28045e18ee51aba30ec786894f159231541ce8c1d14f2319c5388a69183e26646f48adf1bb22e7c65287e718b230643588ac3185a38bc5d88f25151e3d224d1ca0117863b946ae8c3b1e1a31541ce8c1d1346269c60f8b0e946726745008ee51aba30ec7868ae90a96253c53c8c0318aa0e7460e8ac91c922eec5198a371bb6316474b8ca5149227e456f8a611a9e25d460f8c431a9a2afc6a88dd91afe3bb44ec8e9316f6393c4bb828516ca282c6e98dbd16d20b145408ec7176a3a7c6564e9398aa0e7460e8a011c92253c7868d5d1876376c62c8ca51dca2b7c60f8ae90a96300c4fc8bc3159223945dd8e931c9d3bb66ed8c5918aa0e7460e8a011c923c346ae8c3b194a3b9456f8c1f15d2152c60189f917763bb47274a3d933a31541ce8c1d1402392453c894f1e1a357461d8ca514c2310c6ec8d5115d2152c60189f91a9e35347728adf183e292474b8bc317da2b243438c1906d628f4664840d00be2df26edc99d14022f0c574854b129e300c56487bf18aa0e7460e8e491bb626745008ee51aba30ec62a839d183a392451a89b916723b0c6ec8307188626645798bdb14c227646028c851a9e2afc6bf4ddb9bb62ce478889cd1d4a2e7c6e98de9148627e45308d4f157e310c6a68d7f1aa230646268e45121e35746488a4707ea022c1748d2a9c8b2764722896902be3aea6edc99d14023c3462a839d183a37646ed8c4314c21f9c521499d94023b9462a839d183a267460f8adf1e1a2d846ae8c3b146a2dc45ec499d94022f0c6ae8bed18763c34574854b129e29e46018c67134626745f78ef318b2374c6528c7f0eb627e45d88d4f19822c94769499d9786268c4ce8b9f1402357461d8f0d15d2152c4a78a7918062b243df88e518ce2aec5928abf1bea2b844fc8167176232945478c59176a272c6704abb9aba30ec7868a3515762d845b88bd8957728045e18ae90a96253c6018ac911ca27e46a78d4d15763a4c1428eed1ba6276416b8ed295772ba42a58a01180627e47248e4f17753b0e4a78ac90f7e29c45348ec2957f2f0c4a78ac911ca2afc55d499d933a2c5c5418c58962f26745218b17131526765008bc31dca357461d8f0d18aa0e7460e8a35133a268c6c58a72961f2b7c6528c589ddb2f0c4a78ac911ca109c74949b994e229a407f89b89da73c344a78a791da639246bf82c51dd92c5e58b8b0f14022f0c7728ae90a96253c53c8c031592239462a839d183a319c7248bbb148627e456f8d4f183e2c9458d8d7f17ce2a0c62c8bef174e2ec45478bff176a36fc4e58d6d17ca2e646a78d4d1c922dec72289d9141a2cfc7074be59d26393a5d3cbc31e1a2e9c4a78ac911ca39245dd8be51526393a541ca0115d2152c4a78a791806290c4fc8d4f1a9a3b9462a839d183a2b7c60f8bc31aba2fb47868ac911ca319c7248e97150629246648d371d4635745f68f0d129e29e474b8d7c9d471d6c12c89d91ba62ec47228ef31d45262e7728c55073a30745008adf183e2ba42a58c0313f239245dd898b1c9d35f654185f5199133064a78a7913aa33045da8a471af9290e6ae8c3b1e1a28d45218d8a9afb28346be4cc194023b94574854b129e300c56488e518aa0e7460e8e4913f22b7c6a78c1f1a9a330472289d89bd328047728d5d18763c3462a839d183a28d460f8adf16c22dc46f44b7d93b2313476cce451db1280653c894f18ce28045be8ac911ca2f0c5918ae1176226846fa8c791e1a2d8c62c8e971aba2fb40988259012e285c69d4c7994022d8c62c8c791ba6292434186e316fa2f0c4d08d5d1b6a36cc4a78ac911ca29e46338a35146e27ec5918ae11bea2ec45c08259136a155263ccb7d178626844a78ac911ca31e47958b6318b210345008b7d178626844a78ac911ca04c462a839d183a39245dd8b23152637d47278097180a32ec5ed899112993cae4ec8a0116463caa4a6cc19188531e65be8bc31dca253c56488e515d22bcc63c8a93129928f66ae8bed14f2253c7868e9718ce2a045da89d51762096469d8a3d133e31541ce8c1d12f126465388a690b9626e25becb7d173e29e44a78f0d16c6316474b8bc3134226447728d5d17da31541ce8c1d18ce2b241a8861f14aa267c51e8a81176a2cc44ea89e118ae2ec44b78259196634ec51c8dd31de625e44cc4a5596fa29e44a78a7114d229547798965173e2d8c62c8a79129e3c3474b8d5d17da374c5048a55165e187c1a88bc31342264456489bf1382315c4b7895e92cb2b0c717497992f230624afccb31472024c6644a3998aa0e7460e86e311be276460c8c4315e52df653c894f1e1a2d8c62c8e97178626445be8ac918aa0e74574854b147228cc5388a6914022cbc5918ef31ba62b0c717895f14d229c44a78ac9178626845008ac31c5e29e45978b6318b226446ae8c55073a30745198a3712ca258c6538c571ac2310c4cf89e31bb22ed45248b67141e36f24afc95f12de25d458c89e1167a271c6028e67176a38945ed8b5716ce310c6a88cad0fa6387c5a18d9e92bf29a4538894f159204c45e189a114022c8c5618e2f14f23bcc6e9895f19762cbc6038b6318b2))) (q (ReplayFast.packedGroup 2 0x357461d89a314663b945f78c59194a29846218d5117da3bcc6e9899d12ea2ed45ea8c4d183a3764574854b180627e45e18ac90d0e3b624ecc9d907ea1b8c69e8cc916e22baa4baca011c9229e44a78f0d1aba30ec4d18a331dca2fbc62c8ca514c2310c574854b180627e46a78d4d12ea3bcc6e98ba917da) (q (ReplayFast.packedGroup 1 0x300c7868d5d192230ec5f68bc31402268c5198ba91dca2fbc7798c591ba6329452489f91a9e35344ba8bb51502276462a839d1402392453c894f1e1a) (ReplayFast.packedGroup 0 0x29e4574894f0a96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080082000000000040440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080082000000000040440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,114,157,163,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b81,b87,b93]) rfl
