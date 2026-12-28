import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 47380054034)) (leaf 4473241)) (.fork (leaf 132506789404841) (leaf 125906229502117))) (.fork (.fork (leaf 141304358510783) (leaf 742796666782183246296282071052)) (.fork (leaf 139105067245805) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 1129071441495734758279361364040)) (.fork (leaf 52212482138) (leaf 43433863553039))) (.fork (.fork (leaf 4407791) (leaf 4407751)) (.fork (leaf 132505178546321) (leaf 140204578889967))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 33538661785629)) (leaf 4596271)) (.fork (leaf 53330676293663) (leaf 124808731320451))) (.fork (.fork (leaf 106115288719541) (leaf 46732801155093)) (.fork (leaf 68726792233005) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 54335955)) (.fork (leaf 101716972740661) (leaf 478275953455))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 97318524526737)) (.fork (leaf 639) (leaf 12644987756547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1129071441495734758279226654792)) (leaf 111610833232003)) (.fork (leaf 127008828317795) (leaf 51132995575837))) (.fork (.fork (leaf 57285435) (leaf 124805778268291)) (.fork (leaf 792339658304644129070137081888) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 56728311) (leaf 55433817)) (.fork (leaf 58399683) (leaf 132506252353741))) (.fork (.fork (leaf 140202833862871) (leaf 47830433718279)) (.fork (leaf 57088803) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4473257)) (leaf 54122937)) (.fork (leaf 641) (leaf 70926084087873))) (.fork (.fork (leaf 450892194535) (leaf 18143888236557)) (.fork (leaf 53778831) (leaf 53221707)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 90713266429989)) (.fork (leaf 101716973494325) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 53330676293661) (leaf 41743278143)) (.fork (leaf 4588001) (leaf 119311441272983))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 82] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 633)) (leaf 58383297)) (.fork (leaf 575) (leaf 43354087511))) (.fork (.fork (leaf 51809779796) (leaf 8246941245443)) (.fork (leaf 106114751783085) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 54680061)) (.fork (leaf 123709622509721) (leaf 123709622395033))) (.fork (.fork (leaf 4588021) (leaf 442032743119)) (.fork (leaf 134705812644067) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 138003542139035)) (leaf 96218475782191)) (.fork (leaf 1143928535577249675705230868558) (leaf 53328528793617))) (.fork (.fork (leaf 99513654485029) (leaf 4440517)) (.fork (leaf 105015105904807) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 673) (leaf 15976151900248694787)) (.fork (leaf 130) (leaf 95118293082253))) (.fork (.fork (leaf 4292909) (leaf 734096635537178628)) (.fork (leaf 53332555767885) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 7129)) (leaf 1109271653573455062324326301760)) (.fork (leaf 50601672770) (leaf 54893079))) (.fork (.fork (leaf 56367819) (leaf 53746059)) (.fork (leaf 434515632827) (leaf 5218508)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 57269049)) (.fork (leaf 119307280507029) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 107211712913411) (leaf 4456873)) (.fork (leaf 443509318355) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 5218380)) (.fork (leaf 4432411) (leaf 62127843434569))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 131405532487823)) (.fork (leaf 4497955) (leaf 4424089)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4489627)) (.fork (leaf 136905372803273) (leaf 58384753))) (.fork (.fork (leaf 106115691372719) (leaf 26941055115281)) (.fork (leaf 629) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 58384705)) (leaf 114912858317001)) (.fork (leaf 55528894341157) (leaf 66527500509225))) (.fork (.fork (leaf 132505178579145) (leaf 5021748)) (.fork (leaf 35737953558581) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 55794309) (leaf 125909315919971)) (.fork (leaf 437334549187) (leaf 53614971))) (.fork (.fork (leaf 136905372803241) (leaf 871577492225609515379708264480)) (.fork (leaf 98) (leaf 4538775))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 473711993635)) (leaf 123709890928845)) (.fork (leaf 15940171481205268579) (leaf 134702322327605))) (.fork (.fork (leaf 53926305) (leaf 137997098901611)) (.fork (leaf 4407759) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 96218744414255)) (.fork (leaf 55073325) (leaf 16084238292916330507))) (.fork (.fork (leaf 123709085573265) (leaf 1129071441200555326253214793800)) (.fork (leaf 1138976170883411369896697167948) (leaf 1208304440598833875863278780520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1105924)) (leaf 103915996995637)) (.fork (leaf 58384725) (leaf 140203907735759))) (.fork (.fork (leaf 16079800114231795843) (leaf 43432789794823)) (.fork (leaf 1119166712108040132263515553860) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 35736342700049)) (.fork (leaf 85214097530891) (leaf 100615985504407))) (.fork (.fork (leaf 57465681) (leaf 451160662759)) (.fork (leaf 70926620958785) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 139105067180253)) (.fork (leaf 4588017) (leaf 34638307647519))) (.fork (.fork (leaf 122) (leaf 124802288148579)) (.fork (leaf 57645927) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1168690358751333830316596461656)) (.fork (leaf 105015105871919) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 62125695672361) (leaf 130306960662733)) (.fork (leaf 4522491) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 99517815234611)) (leaf 136905372803301)) (.fork (leaf 140203907735727) (leaf 139104933028021))) (.fork (.fork (leaf 42145980485) (leaf 15935667331822084195)) (.fork (leaf 132507057627309) (leaf 56154801)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 72018749874179)) (.fork (leaf 1188499817268455153417153937504) (leaf 56695539))) (.fork (.fork (leaf 53017886822) (leaf 39192829977)) (.fork (leaf 139103322218701) (leaf 99509359386645))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4407779)) (leaf 132506789159081)) (.fork (leaf 66527500738601) (leaf 131404458745903))) (.fork (.fork (leaf 17044108140551) (leaf 53401953)) (.fork (leaf 4407703) (leaf 4555237)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 43488321625)) (.fork (leaf 4555201) (leaf 4473305))) (.fork (.fork (leaf 42334217707533) (leaf 51272843340)) (.fork (leaf 16480616639220310139) (leaf 53331750412305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 136904835899561)) (leaf 4456953)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384719))) (.fork (.fork (leaf 476933612333) (leaf 4440451)) (.fork (leaf 39033266823171) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 52828443) (leaf 119311441764553)) (.fork (leaf 112711552868493) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 130307497500845) (leaf 1138976170883411369896294056012)) (.fork (leaf 4440573) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 40133315338247)) (.fork (leaf 129207986053219) (leaf 96210421899279))) (.fork (.fork (leaf 4538769) (leaf 62128917192721)) (.fork (leaf 1015176725534081272640691126410) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 990414902064898750246649135120)) (.fork (leaf 35738356211759) (leaf 124807791796355))) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 5014111)) (.fork (leaf 469282267927) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 54843921)) (leaf 1188499817268446144018875940960)) (.fork (leaf 647) (leaf 141304358985967))) (.fork (.fork (leaf 4563499) (leaf 117110136316053)) (.fork (leaf 455456154355) (leaf 52642485)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 139104127393965)) (.fork (leaf 95117218521101) (leaf 42951385169))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 55990941)) (.fork (leaf 1247920940039705215139034103928) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53975463)) (leaf 452368769771)) (.fork (leaf 35737416622125) (leaf 116008879808643))) (.fork (.fork (leaf 4407775) (leaf 133606032564323)) (.fork (leaf 5014110) (leaf 1218209169838954549289179250796)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 96218610196615)) (.fork (leaf 4424129) (leaf 85214097530899))) (.fork (.fork (leaf 54663675) (leaf 89619526868995)) (.fork (leaf 140202833862815) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 87421711769627)) (leaf 53332689952847)) (.fork (leaf 1247920940039705221736103870584) (leaf 99513654517813))) (.fork (.fork (leaf 141304224686273) (leaf 4522493)) (.fork (leaf 114912858284177) (leaf 4489645)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 1178595087991454503742496538716)) (.fork (leaf 122609976533143) (leaf 58384687))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1193447346517305449837751713954)) (.fork (leaf 66526426865737) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140204444672231)) (.fork (leaf 439213826761) (leaf 460154348287))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 56498907)) (.fork (leaf 4506061) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 68725718491165)) (.fork (leaf 1223161534459014884902752075886) (leaf 55531042054213))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 53188935)) (.fork (leaf 58384685) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(endC h 21 true (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 66528305913909)) (leaf 70927023743073)) (.fork (leaf 4530727) (leaf 66528440148023))) (.fork (.fork (leaf 55450203) (leaf 26941189365777)) (.fork (leaf 80823433846787) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 4301323)) (.fork (leaf 4538777) (leaf 4424137))) (.fork (.fork (leaf 4440533) (leaf 57826173)) (.fork (leaf 55253571) (leaf 40134926082057))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4489665)) (leaf 85218258313243)) (.fork (leaf 58022805) (leaf 4538781))) (.fork (.fork (leaf 52228882915343) (leaf 128108608643239)) (.fork (leaf 62129453998121) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 54139323) (leaf 4522391)) (.fork (leaf 140204713140347) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473317) (leaf 4456929)) (.fork (leaf 955748349207967563039883952259) (leaf 113810124972175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1262776220732490710621275799678)) (leaf 95111044505643)) (.fork (leaf 99516339658901) (leaf 137997233119339))) (.fork (.fork (leaf 54352341) (leaf 138005152948451)) (.fork (leaf 822053845287203943693542785036) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 141304224751809)) (.fork (leaf 136901614297269) (leaf 4522393))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 437737251523)) (.fork (leaf 58006419) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53582199)) (.fork (leaf 120406926319643) (leaf 4571565))) (.fork (.fork (leaf 49796268086) (leaf 114912858316945)) (.fork (leaf 4587977) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4506097) (leaf 48185458718)) (.fork (leaf 871577492225609516479488393248) (leaf 139105067032699))) (.fork (.fork (leaf 444985893593) (leaf 56335047)) (.fork (leaf 822024830477183337389646970892) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141304224768237)) (leaf 62128917192777)) (.fork (leaf 136905641205941) (leaf 132506789404873))) (.fork (.fork (leaf 4489723) (leaf 18143888220177)) (.fork (leaf 1228113899115955198964373258352) (leaf 57072417)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 792339655980340863884071403552)) (.fork (leaf 1228113899115946189564484649072) (leaf 4555249))) (.fork (.fork (leaf 35738356211743) (leaf 35738221977645)) (.fork (leaf 124808194449539) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 103916265447477)) (leaf 911196409186092209084383756336)) (.fork (leaf 45636067449) (leaf 123709890863261))) (.fork (.fork (leaf 826977195171021643198180671502) (leaf 1158778375661147563935220793428)) (.fork (leaf 99517413531813) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 1124119076506712518494186946630)) (.fork (leaf 4424105) (leaf 55974555))) (.fork (.fork (leaf 130303739125805) (leaf 139104127590573)) (.fork (leaf 40134925950983) (leaf 26940249612297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4407695)) (leaf 52231030431771)) (.fork (leaf 140204578660475) (leaf 47782756376))) (.fork (.fork (leaf 4588009) (leaf 66524279119913)) (.fork (leaf 615) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 154) (leaf 822053845287149898848545570828)) (.fork (leaf 16079734143533146123) (leaf 4440541))) (.fork (.fork (leaf 132503030849709) (leaf 139105066262651)) (.fork (leaf 56171187) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 455590388467)) (.fork (leaf 53332555767837) (leaf 54155709))) (.fork (.fork (leaf 139105067229307) (leaf 70922862583841)) (.fork (leaf 68725718556749) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 52228882915351)) (.fork (leaf 70926889525345) (leaf 4473337))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1064700371882249584611865968686)) (.fork (leaf 51944013910) (leaf 138005287166179))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 89619258433539)) (leaf 101717107974313)) (.fork (leaf 99515801968661) (leaf 22541666230281))) (.fork (.fork (leaf 53330676293657) (leaf 681)) (.fork (leaf 56531679) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 1119161876109595754168954421316)) (.fork (leaf 132505178595533) (leaf 127008962797667))) (.fork (.fork (leaf 17043571204103) (leaf 44535388872717)) (.fork (leaf 911196408632676376074215096368) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 140204577906811)) (leaf 136901614280857)) (.fork (leaf 1005271995260933923337441165334) (leaf 26941189365801))) (.fork (.fork (leaf 48453926946) (leaf 4555183)) (.fork (leaf 645) (leaf 625)))) (.fork (.fork (.fork (leaf 4506029) (leaf 85221614641283)) (.fork (leaf 4506001) (leaf 140203773255855))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 55417431)) (.fork (leaf 120407194820635) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 106115288703129)) (leaf 250)) (.fork (leaf 139103322218653) (leaf 140204578791547))) (.fork (.fork (leaf 70927023808577) (leaf 4588013)) (.fork (leaf 141304358772929) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 5218911)) (.fork (leaf 99517816021045) (leaf 53331750363153))) (.fork (.fork (leaf 56548065) (leaf 1228113899115955198964373520496)) (.fork (leaf 43432789811215) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 136903762026697)) (.fork (leaf 130303739076653) (leaf 53689057392))) (.fork (.fork (leaf 40132468775) (leaf 478410187567)) (.fork (leaf 129208120270947) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1247920940039705221737177612408)) (.fork (leaf 473846227747) (leaf 4588003))) (.fork (.fork (leaf 58203051) (leaf 62127843418185)) (.fork (leaf 141304224555201) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 125909316690019)) (leaf 140200686117039)) (.fork (leaf 457201197817) (leaf 96218744414351))) (.fork (.fork (leaf 129207850852451) (leaf 125907840344261)) (.fork (leaf 52883652708) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 16476099295160590435)) (.fork (leaf 118208171548823) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 136904835899593)) (.fork (leaf 137997233119347) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 980510172086854270676569718796)) (leaf 4571537)) (.fork (leaf 131403384741935) (leaf 50467438656))) (.fork (.fork (leaf 43756789853) (leaf 47245819920)) (.fork (leaf 139100905971885) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 62128917192781)) (.fork (leaf 56908557) (leaf 70927023743041))) (.fork (.fork (leaf 4489697) (leaf 136904298930389)) (.fork (leaf 35737953542169) (leaf 141304358904033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132507057823917)) (leaf 53942691)) (.fork (leaf 990414902064898750246514917392) (leaf 38521659407))) (.fork (.fork (leaf 4407727) (leaf 475322802985)) (.fork (leaf 54532587) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 41877512257)) (.fork (leaf 96218744217647) (leaf 137997233135739))) (.fork (.fork (leaf 53565813) (leaf 4456897)) (.fork (leaf 105015105675311) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53331750412365)) (.fork (leaf 31339638497305) (leaf 62129722662957))) (.fork (.fork (leaf 4424185) (leaf 138004481728683)) (.fork (leaf 29140078370853) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 136905641074869)) (.fork (leaf 138003407855771) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1178595087880760525202285363292)) (.fork (leaf 114912724066449) (leaf 43433863536647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 437468783299)) (leaf 105015105904687)) (.fork (leaf 99509896388629) (leaf 440556167885))) (.fork (.fork (leaf 4588005) (leaf 141304358969537)) (.fork (leaf 123709622493385) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 132505178595473)) (.fork (leaf 76425118900227) (leaf 4407683))) (.fork (.fork (leaf 4424109) (leaf 4440565)) (.fork (leaf 98416693764227) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 112705378295877)) (leaf 70926889394241)) (.fork (leaf 124805644050563) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4571523) (leaf 47834057990151)) (.fork (leaf 141304358985975) (leaf 4440571)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 136904835915977)) (.fork (leaf 4555177) (leaf 441898509007))) (.fork (.fork (leaf 51407077454) (leaf 792339658304644129070137147424)) (.fork (leaf 136904298930377) (leaf 141302345474265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 105015105872015)) (leaf 55056939)) (.fork (leaf 51132995575877) (leaf 132506252353681))) (.fork (.fork (leaf 106115691307167) (leaf 4424141)) (.fork (leaf 35736342732817) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1064700371882249584611865968782)) (.fork (leaf 458543538941) (leaf 138004750229731))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384765)) (.fork (leaf 1143928535060736335292688089166) (leaf 138005018534011))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 123710025162911)) (.fork (leaf 4456905) (leaf 136905775440055))) (.fork (.fork (leaf 4571585) (leaf 54483429)) (.fork (leaf 52229017165851) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1109271653573446052925511303232)) (.fork (leaf 101716973658265) (leaf 26))) (.fork (.fork (leaf 42686259806) (leaf 1010224359954776731096469012504)) (.fork (leaf 436126442177) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 130304812884013)) (leaf 931005867666333555936184696888)) (.fork (leaf 827006209980988204657079271438) (leaf 54628696190))) (.fork (.fork (leaf 58384681) (leaf 139103053717709)) (.fork (leaf 437603017411) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4407735) (leaf 46440415236)) (.fork (leaf 68727597867061) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 136901614280873) (leaf 44025258081)) (.fork (leaf 140204578857083) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 44535120011273)) (leaf 18144022437905)) (.fork (leaf 56187573) (leaf 4972590))) (.fork (.fork (leaf 25841275035655) (leaf 141304224768245)) (.fork (leaf 53331750395977) (leaf 4538849)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 141304358985919)) (.fork (leaf 4497955) (leaf 132506789388489))) (.fork (.fork (leaf 58384665) (leaf 62129856700463)) (.fork (leaf 4530727) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1188490447982663666200514658400)) (leaf 4596271)) (.fork (leaf 44) (leaf 4407707))) (.fork (.fork (leaf 62129454063689) (leaf 43085619283)) (.fork (leaf 55401045) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 121510062301261)) (.fork (leaf 70926621089897) (leaf 42280214599))) (.fork (.fork (leaf 22541129293831) (leaf 95110776053773)) (.fork (leaf 67627146567723) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4473301)) (.fork (leaf 132503030833297) (leaf 96216999387271))) (.fork (.fork (leaf 4571561) (leaf 133)) (.fork (leaf 4407731) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4538755)) (.fork (leaf 4432411) (leaf 451026428647))) (.fork (.fork (leaf 4473321) (leaf 822053845287203942044074016780)) (.fork (leaf 1158785629363639204299945443412) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 119311441666201)) (leaf 55958169)) (.fork (leaf 4440475) (leaf 472235418401))) (.fork (.fork (leaf 435992208065) (leaf 1010224360840251973481186525208)) (.fork (leaf 86322065793051) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4407803)) (.fork (leaf 114912857825423) (leaf 29139004497941))) (.fork (.fork (leaf 55614063) (leaf 134702322065461)) (.fork (leaf 35736342749201) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4456849)) (leaf 56138415)) (.fork (leaf 53823291506) (leaf 141304358969585))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1228113899115955196763739390064)) (.fork (leaf 457066963705) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1183547452611514839356069757022)) (.fork (leaf 4473315) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 623) (leaf 4440549)) (.fork (leaf 4440557) (leaf 124806046703747))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 458677773053)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53332689936415) (leaf 226))) (.fork (.fork (leaf 140204578889951) (leaf 4473289)) (.fork (leaf 1064700371365736244199323451438) (leaf 4489713)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 56351433)) (.fork (leaf 53959077) (leaf 123709085573325))) (.fork (.fork (leaf 120407060602907) (leaf 64328208916533)) (.fork (leaf 127008023060679) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 106114751766697)) (.fork (leaf 123709085556881) (leaf 122610110881991))) (.fork (.fork (leaf 134702591025205) (leaf 127005875364007)) (.fork (leaf 464718308107) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 55024167)) (.fork (leaf 4440461) (leaf 50064736314))) (.fork (.fork (leaf 100617059377319) (leaf 54319569)) (.fork (leaf 39035280089091) (leaf 140203907735783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 132506252353737)) (leaf 985462536780692576485103419406)) (.fork (leaf 53795217) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54696447) (leaf 452771472107)) (.fork (leaf 135801968320663) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 87421577486363)) (.fork (leaf 631) (leaf 66524816023605))) (.fork (.fork (leaf 70926889525313) (leaf 106115288703145)) (.fork (leaf 58384717) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 30239724199943)) (leaf 599)) (.fork (leaf 4407767) (leaf 452637237995))) (.fork (.fork (leaf 94018647187587) (leaf 132505178579089)) (.fork (leaf 54303183) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 476799378221)) (.fork (leaf 48856629288) (leaf 119311441666247))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 51129237069837)) (.fork (leaf 439079592649) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 56515293)) (leaf 134705544077493)) (.fork (leaf 1049843277800734667185862017064) (leaf 4505987))) (.fork (.fork (leaf 62125695672337) (leaf 55777923)) (.fork (leaf 940910596906454227163330347068) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 54860307) (leaf 435857973953)) (.fork (leaf 70927023611969) (leaf 72019286777859))) (.fork (.fork (leaf 4424177) (leaf 4424081)) (.fork (leaf 4588031) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4440493)) (.fork (leaf 123709890896077) (leaf 679))) (.fork (.fork (leaf 58384741) (leaf 140200551833775)) (.fork (leaf 138005018599603) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 38655893521)) (.fork (leaf 121506572230797) (leaf 133605898084451))) (.fork (.fork (leaf 141304224751841) (leaf 53328528777233)) (.fork (leaf 130304007577645) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1228113899115955198962762645616)) (leaf 85214231765019)) (.fork (leaf 34636696870935) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 42334217805837) (leaf 62129722466349)) (.fork (leaf 1129071441495703231432567619656) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58384669)) (.fork (leaf 105015642808479) (leaf 16476112489837125755))) (.fork (.fork (leaf 4587973) (leaf 134702322573365)) (.fork (leaf 40669405231) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 55531042086981)) (leaf 67627280851043)) (.fork (leaf 693292364427837485998026178580) (leaf 467671458581))) (.fork (.fork (leaf 4538779) (leaf 42414448713)) (.fork (leaf 54494462076) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 55827081)) (.fork (leaf 95111849844781) (leaf 39058595863))) (.fork (.fork (leaf 453979579121) (leaf 58384657)) (.fork (leaf 136904835801289) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 85218258296859)) (leaf 137996964552795)) (.fork (leaf 14844279480323) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 62127843418129) (leaf 136903761928345)) (.fork (leaf 132507192074449) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 601) (leaf 35737416605713)) (.fork (leaf 655) (leaf 140200686117023))) (.fork (.fork (leaf 16480603444543774819) (leaf 70925010083873)) (.fork (leaf 4555181) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4456945)) (.fork (leaf 464449839883) (leaf 4465183))) (.fork (.fork (leaf 4506083) (leaf 931005867666333557036501631032)) (.fork (leaf 132507192058031) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 127008828055651)) (.fork (leaf 665) (leaf 95110776004621))) (.fork (.fork (leaf 44535388905489) (leaf 124801751228515)) (.fork (leaf 122608365592731) (leaf 18144022454287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1158785629363652716749034913876)) (leaf 4407799)) (.fork (leaf 4473267) (leaf 55810695))) (.fork (.fork (leaf 119311307448517) (leaf 467805692693)) (.fork (leaf 57449295) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4522465)) (.fork (leaf 4407711) (leaf 99509359501349))) (.fork (.fork (leaf 44535523156041) (leaf 112711552966797)) (.fork (leaf 44535388905541) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 585)) (leaf 4424093)) (.fork (leaf 443643552467) (leaf 432904823479))) (.fork (.fork (leaf 139104664330421) (leaf 70927023825007)) (.fork (leaf 58186665) (leaf 58384671)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 891386950410734484999266435112)) (.fork (leaf 58384761) (leaf 43891023967))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 463107498759)) (.fork (leaf 106114751766673) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 54499815)) (leaf 56892171)) (.fork (leaf 117111747322053) (leaf 133606166782051))) (.fork (.fork (leaf 4456857) (leaf 140202699579551)) (.fork (leaf 139103053652125) (leaf 70925010329693)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 122606218076311)) (.fork (leaf 132506789388457) (leaf 53385567))) (.fork (.fork (leaf 123709622493337) (leaf 4522489)) (.fork (leaf 45501833335) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 25839664226311)) (.fork (leaf 136904298930329) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 95111044505613) (leaf 1188499817268455153417690808416)) (.fork (leaf 99509627953173) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 132507191861423)) (.fork (leaf 85214231748619) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 461496689413) (leaf 141304224751857)) (.fork (leaf 131407277777123) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 51129505521691)) (leaf 653)) (.fork (leaf 48051224604) (leaf 4440499))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 96217938927759)) (.fork (leaf 80814775779332) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 4538825) (leaf 4506085)) (.fork (leaf 931005867408065628105368862776) (leaf 54712833))) (.fork (.fork (leaf 42682916941) (leaf 466194883345)) (.fork (leaf 4522397) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 841863304062557166928214392852)) (leaf 69823350956087)) (.fork (leaf 25840603750407) (leaf 136905775325399))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 80823165411331)) (.fork (leaf 1183547452611514839355532492894) (leaf 1178586625400023222798062420060)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 440690401997)) (.fork (leaf 57729259741193) (leaf 466060649233))) (.fork (.fork (leaf 53205321) (leaf 24740957921293)) (.fork (leaf 46843117578) (leaf 66528037642313))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 657)) (leaf 139105067163771)) (.fork (leaf 53008689) (leaf 4473299))) (.fork (.fork (leaf 128108608430249) (leaf 56711925)) (.fork (leaf 35737416605737) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 4489629) (leaf 113811198828687)) (.fork (leaf 583) (leaf 4456951))) (.fork (.fork (leaf 7194383321030331514884) (leaf 13745036271623)) (.fork (leaf 1084509830362490931464203714614) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 89620063739907)) (.fork (leaf 4588027) (leaf 455858856691))) (.fork (.fork (leaf 112706183635021) (leaf 70926889590897)) (.fork (leaf 54876693) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 4424173) (leaf 172)) (.fork (leaf 1059748007188411278803332268172) (leaf 85222151577731))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 1242968575345848894931856703606)) (.fork (leaf 138004616012003) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e64f484e1045528de4f48209045522ae45589e8946b27a410e89ea9467028c4f44a318a8227a2517c69b13d128b6293841b08b617d40f7871902221b343a0835b00b128ae4fd80f094530c2c07883610576093c0ae4a27928a25244ab49e393be20c40fe857d027223bc47989e2944b27ac17986e90a36288e0068a218596100250fc66113d2234c46789ec942b0aec487890b120a283c309880108ea219c5028559142a0f7a50ec75d13d627a446988e311ba25ac251815b0f46161c45d8967058e150c45588791171286e41f841f04c2162c47088dd0ade1ae40a1868504ce176443e81e29433282450184230da61fa40488475102627924ffc30313fe066250bc7e908ea204a50ac7610661284e43781c6942327a422c82f1058e021445f814b0a5a071a507ca0305760244309859108ea13d4409893503be218a506c6530cf927be3cb84e70445218e3de89dd0e0a02e432780630e92218c1ef4a0b9412280c50584230fd211d4369809113ca204c0ef806313de0f7c440892f043d27be29884230fd211d404886d313dd282e5018a090da6108c04888851116087c49584f4941314c4501c1a3140f1abc0ef87bd140a281c4318a02940f281c11f85e50d5e0a240ef880100c6241c1ef4a0781721c144ee4a0590ca280e41489dd0e922806327870493ff0fe432b49fd8382190a4fdc361057603542fd882f0922029c3d580b50df527e612d89c7050127de38684b10ece195c4f849f586620f7a4f9c1210742143c1fc89f1860625ec0cc49ef89ea279449a881307be077c03149ed83c201324f5c7bb13cd27a628489e78bf20d124f2c9e51102222410f892d1001279627a892b1266087c441880093c70d5c4dc860a93c327844dd88ef06ad278646b825a93bf20c415049dd8ad6122a4edc13b087927663c0843c93af132c21e49d58c0a10f24e9c35308792746234843c939f0c0421e49cd901a10f24e5c54b087927260e7843c938f10f43d98168938b10f41168168938710f431e8168938310f41c58168937f10f437a8168937b10f421f8168937710f40b68168937310f416a8168936f10f41b3863a936b10f404a863a936710f43f6863a936310f429a863a935f121427f49ad837213fa4d5c5cd09fd26a618c84fe934f010c27f49a5904613fa4d1c63b0ac610f24d0c63b0d6610f24cfc63b07fe10f24cec72b0c75266e019863a9333155431d499787de18ea4cac3910c75264e058863a9323169431d498f8c761b9c1c4498d8c761e9c1c4498b8c7613dc1c449898c7608841c449878c7618bc1c449858c760df41c449838c7602941c449818c76200c1c4497f8c7615141c4497d8c7609e41c4497b8c761a741c44979887a0b8c0564977887a00440564975887a214405649738c76190416849718c760e34168496f8c7602bc168496d8c761be4168496b8f9e13fa4b4c26b09fd259e1e784fe92cb03e427f49638e7e13fa4b0c47b09fd257e0d684fe92bb170427f495b862213fa4acc03b09fd255e17f84fe92ab13fc016822a92a713fc405822a92a313fc13e822a929f13fc1f3822a929b13fc0e6822a92970b4403f863a92930b443ed863a928f0b44290863a928b0b44129863a92870fdc0564941895e02b249fc2e7015924f61bc80ac927702b43fe86f2927302b413a86f2926f02b41ee86f2926b02b43a386f2926702b424386f2926302b40dd86f2925f02b418d86f2925b02b402286f2925702b441286f2925302b432282d0924f02b41c982d0924b02b405982d0924702b437f82d09243163c27f491f857213fa48ec6d109fd246e16884210159246616881470159245e168878d0159245616884dd0159244e38182d092230b4407e8000921f0b443a18000921b0b4423f800092170b440d8800092130b442e28000920f0b4418a8000920b0b4401f800092070b4440e800092030b442af800091ff0b44149800091fb153c0b448fb80aa05a247cc16910ba10f247bc1690b5a10f247ac169086e10f2479c1690c6a10f2478c169070610f2477c1690a9210f2476c1690d4610f2475c341045523a6037822a91cf145c11548e58cc608aa471c389075605a2470c389019605a246fc3890e2a05a246ec38908ae05a246dc389020618ea46cc389091218ea46bc3890ad218ea46ac3890bee18ea469c84104552346093822a919f1db411548cd896e08aa465c1e9045523262f8822a918f0cfc11548c58f8a08aa461c51504552306122822a917f197411548bd8456014c27f48bb84561ed427f48b98a0208aa45bc22b0dee13fa45ac22b02de13fa459c22b05ae13fa458c22b000e13fa457c22b0b5613fa456c22b086a13fa455c363045522a621686f2914f055437948a58f3a1bca451c4ed0de5228610b86f2913f0dcc379489d813a1bca44dc7f70de522662e386f2912f207c37948958ac21bca449c6f300da02b2448c6f30f8e02b2447c6f3019202b2446c6f308aa02b2445c6f305de02b2444c6f3003602b2443c6f3106e02b2442c6f3055202b2441c6f30d8a02b2440c6f3082e02b243fc22b050a13fa43ec117045521ee0ec822a90f3177c1154877800208dc379487587f60002439c769000121c619c800090df019c000486d8f820002435c511000121a6000872305a1219e00086a705a12196000875105a1218e000849905a1) (ReplayFast.packedGroup 6 0x2d6e23889e70a86147c4ae891f0c96237c46e8b59158e09ec1f1854716a600c402c867d0c8602f41ce813315be1c4c56b8355143a021416385a310aa2a4c53a87f506e2119c4308957099210ea5acc95d123e25c44b68b578f522c7439c4b558cee1faa5a9c8df11ba2b1c13d8547006219f45a8c66101792d3e3218a91169b04cc3704b4b90f22abc563877508f2179c02c874d00612d2654a8879155e16c42d18273168e1dd4563884b044e016422c81b50cfa1a442bc8030968f2a7419985e70c8613cc1fe8030967f2cfc58a4b4583a60ef45a1c23b0c2d2d0654e88ef11be237433e88d1017a2b7c3898727167f2a8c0424b3d955e238446f86a10d7619f40e988d1077a185c44f8774967729bc54e8ac70ef207dc09b803100b219f4348876b166d2ce607a83cb091d2cde0c1870b0fea17542024b358e62279c32580e71186222c44486a50bae238c46f8775113a06fc43781849667044455583ea965f2be4293841b019e1c64366835b11c2237c05481c9165d2cc64ae8222965f01640e98b2d8eae082a594c95d158e088a595c88b111225c44b7896d15f2149c20d80cf0e320acc47088dd15a208f4030832f127e00c408887310bb2279c32581bf165621ec2a1895d116e047c56384630986074c594867c96571c6457c85270566176420d80cf11c223740f18ac70ef2118c261854303a619f44ae8b28916f22dc45a8af90a4e106c06787190d9a0d6c46f88dd0f4a167402c8b0d13de00341b8853b0b922b5c508839d0cf92ca603d84ef13de2c9e1d98b258b4e2c8e175834896431b842098956963f1e6c16c4b1d8fd62c6e33b885a963310ac2214b1792e225b42ec89af03492c5654e8adf0cc21c9c4d3867c9627238c46e887f1242247445c87310a86230c588c64b13cd2c3e4b9896d153a044453980610a9a060c23582cb017d2c36563832503a608ec585c8e111be2b1429486169613259c48e8a9d11c2237c018823d07fa2c14202856f158e02a40e48ad300b2074c3ab8790960f2b1c0e4861703a52c162ea874b0fea1e6c38582d903062a0c2794b03836a088c57fc53b16030b2c0064a5b8c5a056454e8acf15f6190c52d80bb089600c42a183fd123a259c07b873d00b20b1c0548a8f1602088a52dcacf153a095c5268a5f14b603dc04282c700b20f5c25a8a7512c22bfa580c4f305ba0f2c0044aff844e13cc57ec8610596215257dc70714ae095a50ac90f121620044338889140a0f7c50a833113ca1d842c88af70ab12be657a832b006a17741828231120a242c488886302ba077c50c83b10bf620bc24880a70f5602d437d4a179102220c27a88010b22285a57bc7e908e92bd657883470ae6071440284fb088a1bea579c0d50576280c30984230b2211d41d884f502ba2224481880110c6282640981de95e31184578871f02922822578ca1902ba077c577c9031212218a4fcc9f915de18ec0db838895df2bbc21e83d902d12bbe1c4851902d127e64fc8aef071209240b44aef887a1a5c0b449f98c76120c1c449f393e627e44f08369035227cc5768ae315dd27e646b88f513f12bbe0cd80890d9a1c642fa88270d321e8446a88ef11ea0a044df8357098e0ed442487ef061e27dc217853f063a12ec1d685850c1e0394118898113120c0c0cc876701812bb647988f50c16271414049e18b2a0ed446b88f313c6095417e89e104b6131c4e08ae895d70d5c12d89df04aa0bf2574cae30c1527ce0cd80890d9a1c642fa88270ffe10bc46a89f305860dec18e84bb075a161430780e5046226044c489fe95cf0ed4263835695cb220c4408937127224ec27a880110c61bec0ef881308ea1fa42c880d5049e17ec0ae882f1222124411880a708da1eac2ee80b495c720c42be49df93be04e2570c6d31411280e0488a02940f1cdc50349e783e6279a56fc0790fa12b7628e824c95b7199c1d74ad981a21c6a56bc2f7004d2b5641f858a95a70adc3674ad1883e050a567c78b09b12b36102861095970d740464ac98fca14aa563c2610d092b161e080ea958720442ab4ac1850e1aaa55fc3f102312af63ae84a29577076c2f04ab9865a017a55bc0b70e012ad6223817c9567213c2cc4ab1857e1b5a557c79709cd2ab6108862293d7109c4f54aab829e27aa554c79313d52a9e27189ea954b08344f54aa38c3227aa550c56b09392a7e2b58328953b27ac1a184fe953727ac03b84fe92d725ac4f54a9988ba27aa54bc18b13d52a5617989ea952700944f54a91907a27aa547c58713d52a3615a89ea951710744f54a89828227aa543c23913d527a64f5864913d12a164f5817b13d12a0e4f582e113d12a064f5800f13d129fe4f5884d13d129f64f5859713d129ee4f582bd13d129e64f5842913d129de4f5860109fd29d64f5834d09fd29ce3db89ea94e314144f54a6f846a27aa536c56b108529ae2b583d505a129a62dd89e894cf20544f44a65851627a2531c9e9005208aa469c8d313d129864f4858d0455297e3f389e894bb14b44f44a5b84c627a252cc68713d1295e1e189e894ab03b44f44a538e6627a2528c30913d1293e4f5859b13d129364f582c113d1292e4f4815113d529264f4879913d5291e4f4821313d529164f4862513d5290e4f5836f13d129064f4809913d528fe4f487f313d528f64f4868f13d528ee4f4881913d5)) (q (ReplayFast.packedGroup 6 0x12341908a4d14b2198421d8085031219f24fac86713ea28125b9ca6104821984190487794c203c44f287610576240c484886303be243447188df14aa2dd443b83df06622814400881308ea1fa43098591043e24ac27a871d091a226c0c2814b0ba1279615d8559061611d43f486130b2227925b1c8df11ba2b7c09284b5141a19f4041808496932af44ae8b4c96c3257432586fb0d9a0224488823108da177405a87ab014e12444178af103ea2bd40eb8a9d1182231445f86430cfa0b1c0928a8f09e6251c4a2885506e221843774a3995ea1b340448911046211b40eb8643151e251c4a284f310aa0dc443086ee96d31cc44f34b5b953a24841978182920b2414485886296fb128437d864708660dfc083804f0982093c15d836101e217d457c85270e320acc366835b011228641d885fb0eee20bc24880a70f5602d42ee875b08da08c4482890b121e218c50a830b1026046c23a83c70fd2184c2c88b7d1106221450b8b5b16d222144418a9d0bea2be438c86cd06b628e445d88c911a22334163867d0c8604940998a8f086221541b88861037e29d423c8b6094732abc43e88d3110a220c4b8896f12da242c1c383e50bae238c47088dd117222ac16381bf147226bc4d387310cfa279c09b864b03c611bc44b87749473234c43e88dd07ca238c45c8a41149228e445584970bae17d457c85270836033c38c86cd06b62d24557887d11a622444778b6312b22a7428683330bce18b43218b4f00622a5416285a310aa0b641cc83fd04e21fd41b8879b06920ee4200874b0e4e27a45b98aad0e5a074c35d8b5c96e72d2c14c894103d92d8e0d9817f16bd2d2639889e712b2192c2378aaf10fa234c4488809092e175c54e85f50e321b341ad85bf08f218b454a8b490fea0bec2338a6d12ae1324377886106e221540e18b47169e06cc3ba8abd009a2b443f88621158e2b7c0188a2d08092da65b4886b037d2da61f285f50e321b3457c835b0a4e0acc5ad84970de218e41c386a50396150c43e8885110625cc4b8896f12da2be4293841b08b607bc2fa81bf10de21b44388b69135e247c4ae8b6316e62db40184b698a8621f44698af90a4e106c06787190d9a0d6c47188df11ba1cc44f3864b0a3e2da42a1851f12ba192c47088df11822314321867d0266049450e8009042a0b7427c8ac709262d925b4c8b9030a29245208b69158e234c43e88dd11c622e445582c7157629242a1895d1122238446f84f910b6003416e87f506e208540ca853b00122d9c0d985eb071e01642e48ad708b2283456f856d16d52df63788639070e042c2eb8a9d15f2149c20d845b03de17d4067871905661b341ad821f125613d45be8a6f16562ce44908b17135e2484537888b111225c44b68a9d165224845378a9d10f62cec0c189af12e225b447088df073e195410a879b06ca1f743458b3d00622d0414e8b449653150c0c1839f042a0d943458ac704f615d401881d304762c2c0df4b17962e0d9410a839f03052ce62fa8af90a4e106c22d81ef02160e1c31c86f11656033c38c82b30d9a0d6c2ec8b390e62279c325871915f2149c15985d9165629bc445888912e625bc4b68a9d10fe21ec0df854304be060c38580bf0fea0dc442d846b16522cc4597803116661cc44f3895d10fe192c38c8af90a4e0acc2ec88e111ba0f4445b811e96732ce42fa871915f2149c15985d914de25cc4b68a9d0836116c0f788e111ba2abc48e81830e1602fc3fa837110b611ac59484ad03c608cc5994b398a862cd4563877903ee04dc06c803100b219f40e98691134e257c3b584ef102e2ce42024b7d9116222431c83e5039606fc316897312da2a745be8a35146204440308aab07d611ac1b880bf030629245238b1296fb18b40ac8a5b16fa2bec2df873d0a860b1c48e8963161e2c344b7896d01ee01640548b02961b030c0184b7d8c862df44b7896d155e24744b38b0901ee01645868b0296fb16fc2a14b7183a62dc401881c901de13e4592866e96f71e6c0bc4b1d963a1ea25bcca2f10fa234c44887f100ca06ca5bbc8e111ba17ac1c781e296eb238c46e88ab117e22e25b8c51f10fa238446e87f103c62b1c23184c303a619f427783b3069209c42d384f896db09ec5b68b1d04452dce48f8af90a4e106c22d81ef0bea033c47088df16e61fd442d86e913de1f545638b6496e7247c4698891153a06545b98b7103652dce51a8a3302222aac28583ea96e3147c0f080650dd218b40bc8b1f169d2dbe01881e100ca2d3c3164b6d923e26bc1cc827b0d152dae50e864296cf29045248ad1112e1fc4310803102222aac5b34b698a3e257443e88e111ba12b40f1823315a2225c3f8811100622aac59784f910b61fd40ca8b67901e2b3c0d782570c592d9610581d296c7247c56887f1006209ec1118b1d0d152d86113845900b12d7e435877496bb03bc3374b57859621825adc88511061bc41f28a9d0bb226bc5ad847113ce192c4d7897112da1bc454e8b5708e2279c32589af11a62244442888312e225bc4b683e5092e175c47188dd10f2230c45c88ab1472292416381bf12b211bc5a58b490fea1fac1e48ad1073206cc2f3803096af150c48f895d0a3e2d5c4ae891f0012085416e86e896af2d3c4608b5316ad2d6e3168b5b0b7e06fa5adc47113ce192c2a1851f16b6231433e854716b1) (q (ReplayFast.packedGroup 6 0xb1a58bc21f125613d458b862d16b602ec19789af153a27a451a8a730e4e044456f83d101860bd42c488a310a6095c522885e962b00c448f89af153a257451384670fea216c58a851f0dd12c564d78a9d123e2bc437d85f50e321b340448911046211b42ee80b50f56029c4ae8a2701ba0854292839f032609c4091862b092220bc2fd80d51206242443181df121a27ec07889e50ec227d4400881308ea1fa42c883c703ea2bd40eb8af90a4e106c22d81ef019e23bc50b84f5127a0cbc58a895d1292251c47088df157622a445281e500f6074c2318616962b2c540c189e914e629bc39381110c5a2b7c09283d1018602ec33e84c30b112c5619789af153a247c51380dd042a149423387f50b62190c5308241162a0ea459f4b15962a174c46388cf058e2cac33e4b15865e14941cf8b5b14c227a45378b150c5a295c0264b6193ce209c2fa87190d9a0224488823108da17744fd89031212218c0ef890d01e21bec05a87ab014e124441785fb01aa27943b089f51002204c1e38af103ea2bd40eb8947128a1bc431c838710120f9424b8af90a4e0acc47188dd0c9625745b08a05110a234c50b851f16ce2434481890910c6077c37d86cd01122444118846d0bba02d43d580a7092220bc2fd80d5142e147c4ae8af103ea2bd40eb8a9d15f2149c1598b071472247c51384670fea216c2d18b63157a04cc5a487a3151e2d725b1c91f0c862d4c3d44a3995f2149c15988d311221bec3668089122208c423685dd016a1eac0538491105e2bc40fa8af503ae2a7447188e111ba176443e87f111722dd40f18a49058e130c0d9867d03c228e4092864296cf00c458d85d910fa22e45ba8a4914820b1c2e88b2f16da2d9c568889716c62b7c1fe804d0c852d8e14c848f042a0b7427c4b6790fa234c4488497036613e4006837110c21bbc5478a9516cd281638c81cb16c2257432586fb0d9a0224488823108da177405a87ab014e124441785fb01aa240c484886303be24344fd80f113ca1d844fa8801102611d43f485910576184c1e38af103ea0d1c2b981c5100a058457a81d70de218e440486a507ca042c54e8af90a4e106c06782b306b6237c46e821f1256247427a888b140a2d8c2d188550fea0dc438584670dda289c4d785d9169a2af4445891d0c72072c54e8ad5047a060c51a8a6f0ba2296c5844b4d93a227344d389cf0062060c33e84c3146a2a0c53780bd073a1c4c56b80850156296c2e84b63953a2d8c55e895d121a242454e8a8f169a2a3c55b8abd128e251454e88df11ba24742798adf139a04945068a2715ae1c945ab843a969b087c5a68af296c70b1c5b18b8d15262a2404281750f1e2934455895d121a242454e81c715ae020c304867d00b2269c1c0828d034e11dc34682710fea1e6c315846702f2289c48e893d0a3e13e25c6cabd12ba13ca5c5c15d0df617d438c86cd01122df40ef8905046211b42ee80b50f56029c248882f0bf60ec450580b90e0a27725c4c2d316f6057a5c3cb570e752d7e4668aaf110a0ccc5af85d0970b21ec4618aaf070e175c47088dd03c62e1427a892b043e221444b8b32970b230c55786a50bae238c46f888b01ce1dd444e8b8103092e0e513846701ba1fd410a85a30a4a2bea5c0c86f0ba12dfe04582eb05992c0e1fe8133143a0a64586c2d9020a1d2a587c70b0cee168a57dc399135e2a7455e83fd148f13cc518ca850e4d2cc656c876b09de205a45bc9e70c96230c481890910c6077c48680f113ca1d844fa8801102611d43f485910576184c1e388090d4a0f942eb8a9d168217644d788b7158e1f642bc86bd03a619f402c895f09de2cc44a3894507ca234c43c8b75058e116401c873b06e221840b24b31843e248451384670fea11dc40b8039024a11643218877058d22de32588c3155e22dc4a389451256248427a888b0ba216fc0d5862d058e256454a8b31144d22de10f888510f2179c599c77510d61742598c6ef08ce19dc2d84b4193ce192c4618aaf070e175c47088dd033e1de443d81e30fe2087c49584f501ce2ca63288774962f29bc5ad4b39952a1bba595c947128a293452c843b031202125b3c6430f7e18b25b6caf90a4e106c22d8075008e209c2fa80cf11c2237c569847301de0fb40e985530fc6024a4a1c51f12ba2a744dc87a90b4e216c16e82710fea0854091818108ce123c51389d1139a269c14c8949128e237c46d894301de0b942594b2f95f2149c20d80cf158e072459787e303a52c6e54e89af123e09ec51387a91636119a5aecb63058d2c1e47088dd135e269c2ec867d10fa1fc426181e2940b1bec38c86cd01122444118846d0bba02d43d580a7092220bc2fd80d50576240c484886303be24344fd80f113ca1d844fa8801102611d4309821f15ea075c3218877123a24ac57886fb0e321b340448911046211b42ee80b50f56029c248882f03ea0b1c57a81d70c8629842fd80d513f62a7457c85270836033c47788e111be11d41e387e90b2213d438e8a0513a227344d3867d16e600c4583888b1112247452c8a57010a18b41378a6f0ba22cdc12f8ac7165d2c1e0e0848d018e226c383889f010a18b41378a6f160e2cda502c91d14c2251c4a28a9d144e119c06e87f5042a16c41cf8525140a24745308a9d047a060c4f48a6f0e4e18b456f8a570e0e174a502c0310482) (ReplayFast.packedGroup 6 0x1f5c127802b0b220d843f480f108ea27943b089f51002204c0ef89050461291e215816a94db19dc1394b318642190a518c2cb0e752e061e580f490ef2d5423b4b7f94ea0592587c165058d2bee37d81750c8e1baa5b6c8f7064d2e0e53b898313020b142d182710fea1a4c2338a6b122a24644ab4a0f9406283c2c88801126613d25c2c96b13f2236c166886104e20dc424d88551392100c3704b3793ba1c1405c8a0b076217ec4178491014e1eac05a86fa968f28244004b3b8bf61bec41780b509221eac0534b21957a25ac42d82dd0fea0854233800916412c0e23a8613043d2cce3d588b7816a1bea580cb0110c12d8641385f50e321b3404488d713f2096c4f188f311de27841b481a913e61fbc30d8849076a148c1a784c706ae26e430586fb0d822e2c4c4898b0462057423685dd016a1eac0538491105e17ec1d88a0b01721c144ee4b8b904e2e2c31c83e50bae1bec41385f515f2149c20d80cf0e321b341ad808915ea2bc44818909121a24444a2894710c608c40ef846d0bba075c4fd80b501e21eac0538491105e17ec0fa80d5057627943b089f51002204c23a83c70fd2184c2c8811b16c22abc45b84710e6221ec599887b1206242443181df121a200440984750fd2164415d861307ca125c47188dd158e05fc3bc80d90062074c1cc8b030ef200c41cc88911256248427a8b3b0c5a222c2df85d09607087c4698a1701de2c0c32188cd066622e452481b296672ccc55785d7119a2d7c10f892b09ea222c1cd85d1033a1dd2599c643166626bc54e88911256248419784f511162d1c4a38945153a22ec4648a27058e119c54787f50b621bba5a3cb4708961944316803114de2cf41fe8b370d22016423c85d0968f222c5578775033a1742599c21f110a285c599850d0c5a2a443e688d310f6251c4a288e311ba22e445582c712c22d1c42a837110c21bba599cb33153a22ec46488d1058e19f40998a8f024a10c442a837110c21bba45bcaaf0df6209c2fa87190d9a0224488823108da177405a87ab014e124441785fb01aa240c484886303be24344fd80f113ca1d844fa8801102611d43f485910576184c57881f515ea075c4a3894507ca2a7457c85270836033c159835b11de279c32588b700622e1441385f50e321b3457c835b0a4e0acc20d80cf15ea0224488823108da075c2ee89fb15e21bec05a87ab014e124441781f50bf6035445b803113ce192c481890910c6077c48680f113ca1d844fa8801102611d43f485910576184c31c88090d4a0f942eb8a9d11de26bc5c180310732230c481890910c6209c2fa87190d9a0224488823108da17744fd80f10df602d43d580a7092220bc2fd80d513ca046c15d81df121a1d844fa8801102611d430983c715e207d41a38573038a20140b08af503ae252c4a3894511c623745638b6d0732240c484886303be243407889e50ec227d4400881308ea1fa42c883c7153a2244495892109ea2bec225839b0c5a190c5378a9112b60ff40c18b0f09e52bee481890910c6077c48680f113ca1d844fa8801102611d43f48591125613d44618afb12b2256c163864314c21c7452a848c95f7240c484886303be243407889e50ec227d4400881308ea1fa42c8892b09ea248444889af1186251c4a28a9d11de289c23380dd0fea08542d885a30a4a2bec3218b7f10ee190a5bfca610e3a0b1c2468a4d0ddd2db610f888511a6285c43c8b7511720b1c52089590ba22db458186430666123455d82f90b7e05d431686a915161a0c5bf86ee97072e0c018839911862abc481890910c6209c2fa87190d9a0224488823108da17744fd80f10df602d43d580a7092220bc2fd80d513ca046c3b089f515e207d457a81d703be243457c835b110a285c43c85d108de2db45a5877516060ccc3214b83843e24ac49084f51706039c44588c30d4a238c46f871d170206125c1c64312b62e0a5c2c5d910f62e1456381f7026e036402c867d03a6269c51889a712122a7455e895b07fa2cc423b80f50fea085417d8467077200245138a6d127e291a518c95f0ed62cc432184770e7629843fa837116ea0bec23383b910c20b1c513845914da24fc518843a96c3240c4848863104e17d438c86cd01122444118846d0bba27ec07886fb016a1eac0538491105e17ec06a89e50236150c481890910c6209c2fa87190d9a0224488823108da17744fd80f10df602d43d580a7092220bc2fd80d513ca046c5b08af5104e17d438c86cd01122444118846d03ae1bc43d8863910122be4293841b08b607bc46f88dd08e21cc458a8731123e26bc23886fb104e17d438c86cd01122444118846d0bba02d43d580a7092220bc2fd80d50576240c484886303be24344fd80f113ca1d844fa8801102611d43098af503ae2a7457c85270836033c47788df11ba2b541cc827b12ba250c5138a1701ba087c10a839f0a4a2c6c5ad807b13d2074c3938adf07fa1dac321867d119e1c8405e4b1580622c5458b88bb12ce25a4321867d09862d4258bc031123e26bc37d87190d9a0224488823108da177405a87ab014e124441785fb01aa240c484886303be24344fd80f113ca1d844fa8801102611d43f485910576184c1e38af103ea251c4a287b10452072c54e88ef144e119c06e87f5042a16c41cf8525162e0f9424b88d310fa2de45ba862d1672)))) (q (q (ReplayFast.packedGroup 6 0x18b432183c50e9a2a4419e8be317e530b65fb854298571764606862110fa2fa402c81e3058e25645638b7100620f145648c050a85227e55e8a61113e22a42464b27955e25c44b781d300f61b7459387a898532adc58e4c1b982218b454a8abd156e29844908a9b112227bc58e885b03f61fd40ba870b14a2123412087071835304655e8a611821309e50981be984b002410a80f51831308e45d8aaf1242074c03d86dd07660d2413885a70f512d0e47088df158a2d0a610c8e111be09ec2ba80311686074a60fc8bb12b2256c1638643115629845d74c1d92422a6c44886510896306e018862d0c9a29bc0c14c1995b226a410c806b102d305e5308abd0e3a2dcc598867d15be26a410c8816982b190c19e8a9b0c86100c3d14c1395b226a410c87c3102d30463838a5709192c7653a86ef160227ba5a8c403157a257426187210062074c19e873500f61b7406b87a316a20d225f5c8bb0c962dd446188c511820b1c2a1867d0c8626a42a38a8f17d5283657f848f078a286c56f8b9f02562832607cc0f08e2279c3258aaf123e2cb428f8b1d01e5303e23c85429803300433e4b2591c22374310887d0f4a0fd456381f70bfa0d2c0c785430cfa00c40e98959123e0f1431487d501ae2c943d44c0d8bb2188443e8b7696e31cc41c38b4108c6150c28f8b7090db2b3c3a6869107a618b40428a5f10da1efc286873d0c86150c1638967151e2f3c605c91f18130b645bd89ee95ff25c44b687eb0d5a12945df4bc3970a089a436cab310da095a5fbcaaf12ba0f8c48f851f17ed301e23889e70c96175c2a18879118611bc2f38c070eea2b443ec857903a62f0c33e4bf795862fdc57f815e980f234c1f2849710f2230c0d98a49175d301628f8bf715fe13e2564cac7158625c44b7896d026e036433e81d308b2086425f80d715921202572cacb12e625b4583882b15ca06524a6c64b13ce1cc448f851f009225c44b6803104f60f1422487a90b4e216c16e82710fea085409187eb091e1a2c14c894d13aa01a25b4c64b16d12f0e25f8bc2965b238446f8ac70aea074c3f18b2c98070f341634c0193522faa5f4c8ab11a621f45ba8baf0c9622ec46488c71196279c02485430c8619f439889a900d608642a38be9143927c646a89f097ff0f945d74bfd8eb6190a5fdc1fd0a452f3e4b584f302021b825fccbf90f5e2f3c020899d13212fe609f899117ef25b44b781b497eb09c442c899097e725ac19e86b702b52fc609a87d697df0b2c3764a3194621bb25f6c95b02662f425f5cabd12d6100c035821908622fa640b8be797020022570c3b115c213d25d6c13f17592f9633e81d3177b26a45de4b4d86fe2d341634be3961a1ae25f0c94b128e05d414b86a90d061f2c3b88bdb85d6022a599ca710e82146a49fc2fd03fa09524ffc8d513fd2d3e321896b11022d3c49f49438bba27ec4488903121224344a289471286218c40081d703be190c409896b12b60f1c3168b3315220b1c37782cd10c209c41b8862b10aa2f6c3704bab876a2eac1874bd997b2190a4fbc9f7085d2f7e10c84b297bb1c342174bdb826624f25ecc2f917252f5e341817497ab11c45884bd192d62f425e9c9a1134612ca5e8cabd0dc12f3e4b6896f0b912f0e277829d17852f360288bbc94db140c5364bcb885605ca5e1c96d12de25c45df8bc307652ef64ac8a7509de11645de803897932b6c2ff4bc7897619940e94bc58df6191c21949df810a0d5c4ef852294db2a942c18a6c97872c8c2994bc1876a182c360834e977f0f244aa80f2962b058458a4af183ea2bc25cacb950a1d27864f083f893e727844f94bbd970e089a5ddc7ef1092096a5dcc231176f11b42ee4bb5859611aa5d9ca9512c2146c37786b517630f2c00149439286111437d4baf91ba238c45c4bad8e5201025d5c8490fdd27fe4f08983131627fa5d4c09f174f04141694ac996461a52494cac912512e961cb84bd033d2e8e165853a94db29dc5364ba18c3619f25cfc0bd0cf92e76125867f0046135a5cdc24f0b212b9633b85d4946b28d42184b5d8b0a2d7258bc93912762c5a599caf103ea20bc2488b33014d2c5e58b8ae51206057245bc8b70f552e6654e8726967329d459c4b9785d6091a5a6c107009e1dda5c8c7ff104d28e64b9896f12da243c48585270836116c03a8565110e10bc51c8b17050209dc3ff86df104e00c42fa81ef0e3204443668b0706b6065402c87f50e9a2e4251cc42f0a7e0c7425d83ad0b0a25cc4b7896d011228e410186cd032a016438c87f50bea09cc41381b50d321d345a64b9593c204825c9ca5109192e4613981b4947302243668a390e312e3e56b84ce971b16143074a5b86c20aec1278b6796ce1302584c4bb07592d3636f803096bb080c02c4b638f361a3251cc4bb0ee60eb40888585160e080c1178058960f203c4f4854c96cf013c37d81070c8e10cc1bf4a0586fe041c027497985d6048a494c92912e625e44da8170967f048c17581a6948b17ec0538491105d228e32b842e93c306a44f08368946b048c5a8c2eb05892c5e4408937127f13d449f86fa94db016c4108a6d0bb52d6e18789e10c352c6e56c839c928713ec58ac805038a15cc1a38af0927f2b841d885fb105e124405387ab016a17740cd846d09420e5432382c9086618c41bf869f020e0c8c02781350982) (ReplayFast.packedGroup 6 0xe7456b8bc2965319f460086a1158e2ca40184a11858e06ac0df4bbd90f6222c3218a6107362ebc0df88ab14820674163848d0eea06344258ac7026e03640ba80590cfa074c5458bbc966b24ac27a888b0de218e41c388090d4a042c3a78af90e321b341ad85270566106c067897112de1cc42ec89e70c962cd439889e70c962be429387190566176449584f51536224448e895d14222b4443a8ad10e62279c4ae891d155e192c57c85270e320acc2ec888b1536224455d871d0cd2190c0ba8a890dc20b142d1800905b209c43fa82150f36022c38582dd0e96060c53d8a7302220f44018833d037e2cbc3d4829908a2276c1df487590ea22fc46288c1058e19f43218a8f08061b842d180090fea085438582dd030629cc08883d1006218cc4f748758e62279c48e888b125621d439889e712ba192c44588e311be06fc12f8185156a211c439814b02ea0b1c5458b65157a298412086db0e5e2cc25b2c031165e2c7243ac643037e257432588e311be097c0c28ab5108e052c0ba82c7151629d45c286ee94231cc44f3895d155e192c57c85270e320acc2ec888b0d9a0d6c20d80cf11c6238446f88dd14222b1c0f188b5037e097c43a8ac7155e2aec38e86691152190c0ba8b0b1512074c370829b05b22dec3744875830a2ad44238875029605d41638a8b14ea1bbc4308371001a1ba403d8b6494231cc44f3895d0c96222c47188df14221cc44f3864b12e225bc4b6840316a2100c55e895d00d61e8c004821505ba27ba5a8c67d118a2d4433e88c5157a257455788df11ba17f45cf839d15be2b5c1aa87a3058e002453a8a8f042a2e1416e843b08a21ea25a8c05916a219f455e895d11be23745cf839d15be2b5c3d1885506e214ec2e44a118c86230438e81bf04be061455a8847029605d41638a8b16392cd62a18b4110f600c459a8ac703ee04dc06c80590cfa074c4af82190f861cd4128834904e2069c2ad8ad708b20b1c4558a11037d30ae48281df142a204c23a87e90b220aec309890f043e221450b81bf043e1bc431c838707ca125c4f188d713f2096c3f788490a462be421788f505021ffc41385f50e321b341ad85270566106c067845b03de01d42b282770dbe25c44b788e111ba30ac37887b10c720e1c1f2849703962be421788f505021ffc41385f50e32149c159841b019e116c03a856504ee1b7c0238acb18062b0c5fb8be9058e28b456a8b790fe218b454a874114e2146c53a8ac3159625cc4b6891113f2236c3b8812f0d6a09c43fa821510b2065435680030ff22c1c5fc84ab03b928b643e8ac311c2237401883c5062628b4568844903c62b1c4ac8ac9180a150a516c031145a00c418980a915c928b62a18acb12da25cc1898b07032a1fd42ea88df11ba2b9450d8ac7100e2b7c33e88d1173d2fde2ec8bf7159e28b4189847d097218b4018808507da28bc0328a5f0b42095a5fbcac3159624440ae8af917ee301c01884491471300e57c87190d9a0d6c04485270566106c067805918062dbc43e84790a8625345a7887d0fe22ddc0cf84bd072d2d3e01883c5165e2d3c568844916ed2d3e57281af01ee18b24a6c96310fa24440ae890f1216192c4f3851f0e62247c4a68b790fe218b453886e9144a0b7407d8215010a00245a781e107520d2c56a88e111ba0fd4066858896df17644ac804916de11c44f3864b12e225b446f88dd10fe22d443c85430a3e2cb45ac87a91352216c16e867d0fea08543f58009177e1124018840d173e2b7c3308b6a96df11e423889e70c9625c44b685430a3e2cb45ac847113ce192c4698953135219f44628baf1492247c28f88d30f52216c16e87f5042a1fac0048bbf15a211245b781b298570444615821f146618e41c3880907ca125c4f188d713f2096c3f788490a462be438c86cd06b6149c159841b019e25c44b68c0d043e28cc469838707ca125c4b8896f11c223745b8821f1466234c1f28497039621b4018826d15fe21f45f48b7903660b1c31681e10bce2a54321854312ce1adc5e883e318152bfe10f8ad504da301c557895d07c6247c28f8aff0fea216c0af4b718bb2188443e8be903c606cc1638959158e2dc401886910c5a1efc28686430a862a3c5e7851f05b22dec27c4c0d80b2300c6068b2512b2292c5688c0e949711c44f389590092192c55b8a7511a62be4293841b019e25c44b68a4b10fe22d443c88950a862cb428f87a910b6003416e87f506e208543f58aff10c200245df87d3143a2f640ba8a8b03f61bba525c47113ce2564024864b11a62be4293841b019e06cc23c8543123e2cb428f87a910b61fd457f83c508e2279c4ac864b14ea234c440897112da244448789f9155e2cbc48f851f0f522d642d3885b05ba254c4d482710fea085433e828f06d61ee43f58593001223143588bbf175e1f4c5258a3d143a190c3df862d04de2a5415886a90daa025c5434c2b985628cc4698c2d11a625c44b7896d15a222641368621006211c44f3864b16ea0b1c4ac8c0f00b21d345df87eb0fea09cc0da4c2d985a300c586897116222cb432589e7164a11c2588c96312e22c942388b11123e2abc46f88dd0a3e2d643d489a910b60b7433e87f5042a23145064b0d8a8621e40d985e70a1a0ccc018862d0c860f1454a833d17e62c3450d4c2d80b230b446988790366179c28683330062)) (q (ReplayFast.packedGroup 6 0x28a44838935100213d4409815d08ea093c2c887e8945320a4441888110c6046c2ac84750fd228a4400893309ea1644127815c942f0574484890d0ba2218c40081df142e204c1e38beb15f21c64366835b0a4e0acc20d80cf11c223745f48ac714b6238446f8ac70aea0f8c0e980590eae21ac1054a5b8e6217644f3887d03c6192c3f88b2f00612fa64ae8949128e2fa452d891f13aa2abc55687e300922dea4eac8710a3e0124562891f155e238446f820b01262b4c21280310f52169c16e817904e208543cd8123091e1a342598c1313aa19f450d82990ce2112402c8111146621b252dc1d30faa247c55787a90b4e09c40918a5a97d317645f482c70a3e2d7c5478a1896bf147c163895d16be21f4469873113ce192c32188c1175e290428f804912ba25244a389ed006222544aa89fd1292251c56f80c70cfa086440b8b3f096527f64fe804d05f2225c3df817516ee18b454580590d222f8244ac6430a3e01244ae8aaf0f5222542d380c704e219f40918bde96bf021454b8a1897d7150c43c8beb0a86177410f8b3702ba251c4a283e515ea075c5f482c716be2b1c0fb813701b21de402c867d03a600c44b287c308b218a42ad873b06e221840b24b5f843e21e42ee8883166e05744a38945092e175c57a81d716be190c4a18a8f12c22fcc42a837110c21bba4a1c03116f2250a5f5c4710bb2279c5f5864b175e11bc5ba8a4916960b1c2df862d152a2f94163854308de16fc3168a9510f22bd40eb888311c6237c5be88830666250a5bec86f1286061417c8be10eea212c436805897cb00c42f38775109615e43ec8be500b130760ba8a8b157a2e143774bd98c86298438e8bd9091a05d45268a59077e036c0424a0f9292251432589e7141e1cc4490847110f62a6c2278193183a255c3ba89a9026e19f2507c271105a048c5074b939576100c2b3864302ea29841cd8b92946b100c51a4a0f9292251c481892f125617b40f28571155a101a5d5c5ed13ae205a576c8d713f2096c47a88ef13c2195c21786990ffe1e841408aed018226fc571876706ae131c5d54af39406108c06a83b113ca05743b08903121224344fa8af31126283a51aca8f00d6086451a85ec94332abc4a3894509f22c0658086ee912b190c4608aaf11a629643d4804d001a22543df837116ea18b44308b39058d296e02486dd096527b64698abd118229641d489ec942b0e1454287ac96f707942ae8b7b0f512c5e46b89f904b623cc47789bf138a0d5c3058ae3098e0ed442487ef061e1d9c06087a10d32209c2fa87190d9a022458b490593e6128437d864708660dfc083804f0982243c488890502ba077c12782bb142a204c23a861314b624c449b8a17043d296e488815d13e6128437d864708660dfc083804f0982093c48281df142a204c23a87e90b220aec3098a5b078e242c07889e50ec227d408d8a1907621ddc2fd882f0922029c3758b370eb62be4293841b08b601d42b288d713f2096c4f188f511e6238446f88dd13c2195c21782810ffe09dc41387a10dbe17d40f780c10e32033c3b386cd061e2d6c1ad87ef16c221242088ae30a46042c1f288090c721bc45be860b185624ac27a8b35183e309454d88b3116a22ec5f589e708e2306449584f5111625c44b7896d184222ec4908ac718461c840c784630cfa016401889a90f861164326868b10ee0a32610cc21168615d40e98529037d2d0e49584f5111625c44b78c230a5206fa610c8bb124224ac27a8a9b1122238446f8c2118462b1430b8b4315a600c43268b051176233c33e89a9182621dc3454b058c860cf4582829898330b1c46388cb0c8619f42018547183201ac5f387a2984b25746128ac70a8e15d41f18c210cfa074c02c88a71636007c3c84c25924224440ae86fb0c8e10cc1bf8107009e1304127890503be285440984750fd2164449584f514b60f1c48580f113ca1d844fa8a1907621ddc2fd882f0922029c3758c2514c22af45938921156e306c0c6817503f62a2c58e4b27858e29545938c17113622942464c1794aa227c562888b11c2237c0498871037d3096490891102ba1bec323843306fe041c02784c1049e24140ef8a15102611d43f48591125613d452d890b01e227943b089f514320ec43bb8643184a2a3c5e78009042a0b744f74c259242222c54d82c7184a305c4558a4d152602140418c26982f2f3c004821505ba27ba612c67d00d6309420187a2983f18e41f285d711c2237c2a18c1f0a86222c31c86a501ce305c56380e71186222c47188df037e21bc23c818500b222a42048b0b03a5305e60b8bbf0e3a256c3214bbf9186238c46f818512b20b1c0a581be982f150c461892111162a6c37888090d4a25c44b688df11ba305c0cf84bd072d305e60b80e71186222c4b8896d11c6237c3268bbf0fd61fd42d18c150e3a06fc4378184982f00c460b87f50fd61ce44a889a90cfa15e41ce8b9f15ae0aac3308085037e190c54981ab170a089c1634c178ca2230c46f88dd0b4611dc60b86430806306433e8579073a2e7c1558adf010a2a4c2184c1f8c96279c238887b183e2ef446488d1119a0b1c33e8643151e30045638b3d053a2d140184bbd87ca150c238887b183e222c40485d7177a28442a1888b0de2175c594819d037d2ca6547887b16522a3c55b8a75157a237c46e8ad9026e) (q (ReplayFast.packedGroup 6 0x28ae56e840a94532a6c0c14b2b95ba18da587cab300e52d0656a840497af2b3406248a195860c5a437cac310412c4e56181b4941f2b0c0204a359566146a464cac30901252e4a5809697b32b7427e4b2f95ba02aa567cacf09d130a656e829e983b2b742bb48bb949e1b5244fcad901792ebe56c844c973f2b643294c1591b21b8a438caaf0ee922a653b805a96a72b0c2e44c1b95b200e2531caaf02bd23e647c8834960f25d4568875e930325ac4c04a17957a285a5b0c8d316c12bce55b8af2979f2af45e74b39956e2ce250fcabd143d2b2e5658b06942b2b7450a4b5b95662d6a5b6ca6316d92d264b58b4893f7258c4fd4bed95222fb24a4c949063d2ab64b58a9113012eae56c828c944f04443b98718970b2ae434149e792d2151c48f89ee91c32ae41df486992d22abc19b824309f1304638e88c118212ede1f687190b9e17d2505cac501ad2be611f8af897e318c434f832317e1243e161837a97272e4c08a4b37966e1774236890f0461277650589dc966f2cdc4eec90d02b928265048bb713b92826485823092132424505caf90762282a4eecb37121324240ae4a01940227725cecb9d141221a44f84b9d90ce252440049f19052218a5c9cb9313e20b0c05081bd02622e724f1c9e304aa0bf44fc88d704b52e4e4c48230929325245c980ad0ede0b425c9cb930de61b240564b9380021e14168494992922e4c00084d105a12e4e37982ad01592526056812905a1251656e822492232be450589110762057257acad70f91260655e84f2931326244c08aec960319ac2628b0093e30e845ca89e113e12c0655b8a75155e2c043744b1592d22abc006873b09f2090c01c4af18a0e0b22501ca03043d27d648b89190965279655981ec942f298406988c103812e2e48f89a912d2151c0af828d15c72d8c0bc4b61912206ca5adc5f315061f2a4c1c813094d262e4c5898315db23541818aed03312c5e2fa871895e722ac0e349fb956e2ce257cc0b90e0a27724ffc911046203943078585075a12ec18e853f13fe10ba502ca05098124164b58abd0dc12bb657688270bea1c643668089120a2be44c089830462057423685dd166d24164c5815d131208c457688270bea1c64366808908da177459b49f387960b7257cc6fb15f2149c20d845b00ea159446b89f904b6278c47a88f313c2195c4f9890504622bb441385f50e321b34044846d0bba27ec05a80f10f56029c248882f0bf62bcc58b8931050209dc3d086df01821d9c1878b5b0fde2d84424841115c6148c5c5860b142e1bc431c88090d4a0f94496892f04621c64366808908da17744fd80f10df602d43d580a7092220bc2fd80d513ca1d844fa880112562bcc5788b1515ea075c57c85270566240c4a289471292252c43181df0236204c23a83c70fd2164427a888b0ba22e4c4ae88e1123a251c4a28a9b1262279c45f88c1058e190c5478b850ddd279e4a3894513ce233c4658643058e2a3c5c286ee93cf192c4f387311292251c33e82191352151c513819308ce09c43fa812308ee2eaa470c92b09ea257448e8aaf15f2149c20d80cf11c22ab4294825f03a6192c36e89e706761cc4091857504e2169c3d448e1925613d457c85270836033c47188e111be306c5a9814b030a2aec38e86691152190c0ba8a89179e0b14138812301160efc4ec84b300f621c404981d296a722ac48e8aaf125613d447088df0c96279c238873116a6192c4f3873108e2247454d8c150b4600243fa821508ce0b744ab876313dd30562018abd1536237c46e87a3182a2b7c0358031173e130c33e4b538c8629845a98a55175e227c4388709029a074c03d86dd0676048c13885a70f51306e49584f512620b1c60d893111c6237c45d891d1262211c04081751516159c60e8643182218b46148b39165e0b3401882710482022c5ec48bb830a1c743348c1d0c85306e60d8abd151e2e143774c1b8c96279c398891d0c862d4c60d818d02ea2a2c58e4b939536150c5c98949128e22ec46188c911a22334163867d146a190a5c9cb9312b206ac1634b93925613d42a1819d128e202435285d71262238c46f8b93141e2c4c1cd844b113a190c31681851522052c5c28b39058d2c4e2eb892b09ea150c0ce88091726283c4a5894712061a94589827117260674498892d1256238c46f835901162f6455e886f030a2284334817515120efc5eb807d035609741638b8516712c4e1cb84bd125613d42a1819d1292251c4a288090d4a0f9454d889111c6237c46e88db089e0b340c982c501fe2c4c0c982cd0de22a6c46f88dd168217644908957135219f42bc8b1b03562b5c5874b13806230545308abd0e3a30440c2848d0c5a052c5208a6f058e2c4c0c18b2b12ae19343a24a17966e057258bc905046227cc25086fb0c8e10cc1bf8107009e130457c85270836116c03a856511ae27e412d89e311ea23cc4f08657085e087c58b82810ffe09dc41387a10dbe17d40f780c10e321d9c366830f16b602243f78b6108da21242088ae30bba148c30580b50f562c540538491105e17ec57880d5043e17744fd8639070e202435283e50396175c57a81d715f21c64366835b0112149c159841b019e234c442888310522cdc50b8829110628a4484890d1222218c4008231023611b418585dd145528a64ee8705017208fc25388831102) (ReplayFast.packedGroup 6 0x2d464d6805716a125c649a89331669246e2018c06928f24bc4968a6a981f21dc6078a06986b1df45164b0185f22d3a5dfc955129e2a544f7800d1442277c4a78a9512aa27bc0068b5717f2264c58c83e1177e216c6158b01163a07ec61a89f30b4e2da438782e90efa11444a3899f123625c4485898f16162bfc4c989d1139a269c5a0826f0d222bd257fcaff0eca116456a8aaf17ee29c40178a2495ab2b544bb8b27078a24f2593cb271646229c51c8ad29617242c4a78a9516ae2fe44c98b0b1442305c4b789c5137224f457f8765031211645a58b5b050625024b7c971164625bc562898f12e6242c4b6894f152a2d5c5fc899317de2efc5858ba31442305c5938b97114e2c145898a3d13262efc593895312a2267c49b89c9139e269c4a58a870562224c52f803d10362bd251eca3d13ca2f5c57f818916de25cc4b8818908b22b32589cb23158a264c60b8b27172e229c5828a95133e2d6c51a8b1313d22b9449b828313922f244e689a7128a2bd2572c99315ca2dc45058b6f03122f5c5f5491b929e2a545ab8bf913260f845858a2118562c9c5cb8b23114e2c144a98951133e2cd45fa891b126a26d44d889b3137627044db8a8715fe29c43b2818908b22fdc5698acd16b62dc45058ae5054a2b1251cc93713912d2e60b8b4b14e20ac451c8ace969727943f08941928230345a54a398a5e224a4a5ca3b136e0b2c107894a97af26fc5bb4a0b941628e45eb4acd94e20ac45678acd0cf62b145724acd941628e45664ad396822b541488ad315822b12488c9111212277459a4c47965e28c45d54c459736280a617cab5185d310e55a8b0298772ad461d4ac9952e2b22620cae113b622045014c3b940e30ec6114bc3912a21145e18881172930fe4328c3d9052300a61dc881173530e65348c14986f22dc522489992062e7444c8865180530d60068a210b4e2c14619ca6f125630c64f28a3d17c530be6118a0712562e6a5f1ca6f1469283649f8907920e2baa588ca05171a2c324efc923124a27925fdcbfb13be241e4dc8ae89133243444c488f911e2e6a4c1c983120e150c2ac811a920f2404483886293ff27fc586c4a1178922665a38aee985b2a3c6024a3d8fc22dc2447cab512562c0a50eca1d111e22344438ab5173624d4499892b13e22c0c5a34a1d911e221c57b8a03181f24bc4968b4713e12d7e02583df0e9220042a182070d1216d45af4bb3956e29d45d94a2592c62acc5124b1d92c62adc58e4a1980960f7c3a4880106162862525c04b07be1d242a1803716bd2e665308abd05f2123247bc8f70cee0ee45cc48bb936219dc2c988ba97d7267c33b83db17d52c964db86770c3e252a60aca3702ce3052605c8f70a4a2e625e8c9b1032222ea57fc99f0a7a2faa514c891073e28a2609c6a112be304a5c4c963156e2a5c48f8a75155e0f8c38b8b89044d2ac64928ab104b92dc64928ab101c530364d98adb03f12f264d98bc895832b044b781fe96d72b044b78606942722ac55b8a1296e7233c55e8b7295a72b4c4bb808e92eb2b444ba84a496b3298455e85d2965b298455e804c90ff298455e8320969f298455e81c0929b298455e848c96df26cc56d877a947325bc56084cc980f2af44b5843094bf2b4c4bb84da95cb2b4c4bb835e980b29d455b86ee96ff2adc5bf4ac9956e29d41134bf9956e29d41134a2d956e29d421d4bf792ea2b442f14c0380960f7c3a4855914312a8655f896d15412a7e55f896d153d280641487490f7a2802454c8d9020a1d644544b5191b20f2c24f88a89663236416581d511512d9646c86770bb622a2439c8d9022622a25c9c6fb02ea2e4c28385a895e31bec5c98af0973705745cd84f495c32b840ae4bf197e2057255ac15d049e0aea4edc15d0762108a503c21f0c5a184c5034b95843e137c078493f927e096a487c30305022e544874a73860600c45ca859e9147228c1814a7b85020e844874b9197220a025c6c231171a039243ac4f501aa16425e1c02b09e92fee5fd80849653176441d808894231d9c0cc49e193c206625a2c0310742167a59ec4950039255e08283b712ad26461e58177132129ae1e5862714d5300616582db13212a1e165805d150d2ef6165809b14d52efe16581ea96170b2c36c4c27859618fa452c4410cea255a44dc44102a629aa47cc2eb002a23e24e4c2eb09362722449c2eb051e224a49ec2eb0c5624f260bc2eb081d2c9e1758144914f0bac2c04b0585d60d625a1c62d040e099243bc62d06c20f1a611c62d0fd2281a57cc8010a860c2c08d49839002150c4c18af8984319dc3a989c8983319dc0058990916719dc3dc8a86984b19dc2338956983f19dc10d893c966b19dc29c8a6a985719dc3564b7d8cee15425b6c5b316d922e60e888b897cb0f9445c4b61892e2d825a5c3a711f1292608689c896eb09fc4e44b7987d227225f9c6fd1321250e392895697bf055c49e4be189e224f25bbc79f1279225e2758a6a967f1b3404449fd81aa0aea44ac36101e12d7e1f98b5e94331d845afc33114012c5656c8b14979b2adc5e64b2192b62c825d6cac3175929b656188d9135a29b2599cab3166521b656c881694372b642de4b7b95b2156a4eacad906192b5656a8298958b2b141d94a5b955e13e25f4caaf0dd12fae45e874495732ae4074489391261ac2566cacd002d))))) (q (q (q (ReplayFast.packedGroup 6 0x29145a6890b15f52e8e5d18c2707762322498c8d711aa23bc47989bb12612c9e49a8933164d26ee4dc89bb17822eea4c3c95b130a261c1bb8c21134e04944ea4aad93062ab40d58a00977f2da454a8bbe97172abc56c8b8a96bf25244148b5e946721e451949c7952a258c5fc4a1992922862592c9271649297e4b18a5e988f17bc623494192b225024a9c8cd12a52b8e2a38ae294232a9450849bf92be26fa4d8c9b1138e22ea51dc91f147528ce5198b60929721ec4a54a5b92ca296a521c333148530d64ac8c34960323045804a3d92c228f2616c9611859224e4ad8892950f17bc543489992c230b2620c899188127364e689c4928b2e744a249b7931214dc32d89c1138626dc4a789a504322dec23b873b18322fbc50a49b793122a6429b865b1382270c4db89d917ea257c60a4a1588ca28524ecc65b034e058c50d89d9142926de32d87fb08ca286c518ca31142925de4bb8af6970b24944938b8494f729ec4db890e961728744be8985161524c650e841112622b9c2588bbb12fe228a570cae113fa2f145a64ae191022f145a68ae097c7245c5f18b5b124a24f25e6cad9179928764c48a1c968711645654a1794b204f450b490b92b22a2c48549f794b22d3a4d9ca3713652f0e09b8bae95c725a44d48ae2988f2a8c4d38c4693ff27fc5e1490f938e243a5d0cba113ed2fc65f88b4296bf2fc45af4b77938e2dda49ec9c712792f864e38be096f3271c5bc4a49938e29225bac9c716e927264e389c89843271c6104bdf938e2f7a5cacbf11729307e4e38c1e94f7271c53d4bbb977627da61cc8571871271e4c489c6966f140c5b24b5193d62d425dacbb117692c5e4d48b16986f07c46034c0d981a2cba60acaa5134a311a472c67309a628524f8ca4b13e12d862f38b6094d329a447286e501c23052565ca9517f124a660382e91459284620c8a99165d2f7608e8b12938f271c50e8bdd1422271c50e84b112f623544514ad38e422b4a5dac5af165d246e4ad891a984f309c5da89291595260e5ce898297732bdc5078a4513b5279648f891d165227945dc8c369413282459b8863155a2ee45eb49f7861e27da5f8c84513ff19b450289ff15e22fc2432c8651052219c60149c591ae27e44fb8bbb061d27de46a898913ee287261ecb9d130616fc61e4c0d96ca10e249dcb0912762c246068b1115ee2c244e288290e7a18744a48b5f11122c3249dcc23171a128457f893b10ee2e7461f8b09171a1284607493b97362f145024c0f91022f145028ab5181d2c46442888b1622223a507c8b7171a2ff2450c8a10eaa283a586cb9b140a2e345864931926224ea606cb9d0c3a260a567ca73168a26de4bd89e090eb247c51d49419516250244cc89910ea2bda580ca51160128764c58a1c90eb21d444089fc97671a445598bb2979b2a545e64bcf80122f3a5a3caa916c92c5e3508baa943b287458b8b3f14122cdc4f88b47155926ce4748be4973323045cc4b1987c62c624dac8390f0e30625f5c8bf14aa1c744a64ad391ce2314569494b918603644a54b27955a27c255bcab714aa2c9a621caad10c52c66531800d16322d5c5bf813f1885282e47384c3113d27164e28844988700845f9488d92b2301249bc8c30e3a221e1cd894c968f2ee45eb48bb984225f445d4931926226e420888ef15cd263e1cd898e92770c3c4798bc1127524c6187893b91ae27e45dd493983c209046224ab187360ccc62249bf93520ddc60d49c595e22fc24e3c9c7138a26fc18788d71776273647788f313992c165828bdb15612e464d78c24943b14fc18e8b09143a2e4449c893b13e22ab44988b8d09412ab65568867168d287650e8a05178a2e34250493195ee24c44438881178a2e445028937173524c64988b91111a2f14502888e926324c45b38c42928b24bc4968aad10c5223e4478af695cb1bc458d4acd948e21ca5c3cb8714592ac64708b85010e2ac25b7c91f04f627ba51dc3e313dd27964408bb913c92c9651d8b2494b726a452d4c37986e27f259dcb3b13f92f5e57b8c3713b5279659d8ae09347268c4cf8c24943320a450c4b9994a22e624feca0313fa276c5818898955b30fc5a34983987e260a5b0c26d16c130e64748c389813259c6048aac91272a244494a5f93f611445f44a5b821211645d54b1597ce2eaa51fca41147e2f92571c9e715c62eaa5dfc969177e2c5452d8c0490d3295c4a64a5b8e1e11444368ae314b52c564af8a4716ae09a40068b1510d221b24a9cb6914c2175c40488710f0619e44a94907927e0a9c2298906912707c44824a87934e2a8c47b494b8d0221c2512ca25127d28be43e8a2e944b1dac3e18a2496db299c473836d0afe2db24e7c95b130125464b78a3492a725345208be4947b2a3c4c04b139182295c5964a2f946618845b04bf7945e2fda5cbc21913a925b65e58c0692e7301c57e890a958b2fe45d48b5292832dec5c3890a94872024466887914862cb25a5c07b14c525be4f48b2e982f1054176871317f52b4e2e5889e94731394591ca2f10fa2d82475c8eb16d9290e5218b60964f2cb44638bc5169928965128aea92ef2e6c4408c42944b23b45744bf790fa1fc45b04ad591821c7443f49cd95d22b9a4e8c8e70b962c6a525caf910ca219c5254aff956a2f145024b0b93c2228a4c7c8c301ce21c2485c1fb1459) (ReplayFast.packedGroup 6 0x2c2447e831c94df256c547877d1809244e5b3898297bf245c44b8bdf122629bc5874ba995962ea4450486f90de2fe2583c9a31321291652289da94030ff419e8c2095a32b1c56884ab14012a1e5838a8693b720a44ed4a7794ee26b44ab49d18e42274456982ab1829261e5238269130d2f6635f8439165e2f6432f8bc892ef25dc49a8933188125de4bb892f125a31025c1caa5170524c62508bc514092e4e5cc8b92942300140cb8aa5083226945088872978704940358c2095472a7453a8a97154622ca469ca6117fa234a5dacaa71769221e1008a2c91eb235447a48f9834223e2533ca67110d22ee45d8bc294cb299c53249bb94ce26ea483c90712612276533889c931f27044c749f794ce27da4fcc9f916c523ae475893091ef23dc4984bf797ee24c2570c98b15c12c065338b009407262c5014bed93162fb25dbcbb7167d226e4c5889a9223262c48849039316240a43ac98b10e9223e4c5888e964f262c5934a1794ce285a53dca6714f526ce4d98930936f262c4db4c39987224c2505c8bb141529a6534893093cb262c4f24a33946624c258cc98b13f22c6257fc98b15fd2ade5338ab6936b27e44c589b495a722ec5694939931624e25ffcbff12612ac64c58ab0926f299c49b4c3b931630ea4a5c9c112952fae5338bea90d3299c4344a3f947e24c24a9c953126125c64c5897095ab299c56a4a43948624c2517ca2f12612db65b68930944b27e451249479316251a589ca67162528e651c893096472c8c4984aeb93f22baa5dec98b1779289e5138b3e96532ca45044b7993f22de25bac9f916e927264fc89c8984327e46104bf393f2262c5f94c1993f2262c60c499193f2262c4c84c01931627e460048979316225a5e3cbc7167d2d765ae8a08966b262c59a4b9b93162e6a55ac98b156930be4c58c2e927f27e449f4be597ca24c24f6ca6713d9305e60b8af29427305c5094a1f94ce287a5b9ca6716e52d665338b58965b299c596487f94ce21fa515cb6114552d3e5338b4e929b299c4a64c2996c230a244fc8bb113d2ebe45d8bae9403280419a4b9f91762e7a544ca89030921c64e0887097bb299c46b8bdc91fb235447a4bb58f0e2c9454b85c3176928364fc8a0d174129264fc89a10432292258dc8bb175e23f458d4b3f967e282246bc9f911ae19845d04a09931620a45044c1591de23cc5fd49b993722ba259dc9f9141a2e82469c8d316752d9e4c58b6697eb262c497892d1669238633988e093b32a8c0f38b2e942b2a8c5ec4b61859e24c245dc6f1126128061c3893094cf20244984a898d4a24c260bc10b126127062eb8930922f248c4928b0e931b2dbc5564b49898a2dfa4edc98b13b523264c588c900122d224afc95f14ea11644a18b7f129f180c5314c2d976230b2443c8cd110d2a46548894e978723444738bc2983b294c30a8c1c955b2ab44c14a65931629644668a65113a2632535ca6b124628d2535c98b13e629ac48ac915122e2fa2573cafb141e0ccc5cc49bd937a270c5748ae695cb237457249b99372270457549d192621bc44e84bab9352151c5d5490794c2233c5ff48d791ae241a4e2cc171389289646b8a2495d7235c5754ae795ce271249fc8d7127d2fee5fd89c497ef01945fb4c37951230da60eca671839299652c88cd165923ae2728a6511d52eee53a896112852f061f18b1c9233246448b81e490df291c1ba886e96cb015c5b249bb913a2b7c571489d913a2cb24a4ca9901f62cba44ec89d169d310657c886295ef11f459749db93b62bdc4a28c40986f256c61b497383e225ca556caad035625224c9c993170523de45e89a917ca233c5d04c11926220246084b63935a169c42d817916c6304c4e4876b11ed2a8654680db17b12846508853701f62a82464c935126629aa480c919122a30925bbc8ff12022dda47bcaa9073223da4f8c829126a24cc4f84b99926220245cc488794a206344434c27976200246034c4580ae311257eca8f12362bf461a4a1b96621cea4a7c96713012dee5bd894f143530c64b2821916f525062778940977f18cc5df4b25952e30d2567c2af12ca2eaa4c4c20112ca0ddc4ea49e59312279258cc98916312c464c48b10941326245044a1d959e28725dcc9891771283e4c48a0e9277262449d49b5931226d24b8c98912e1251e4c4894694e729cc50e4bbd93122ef25a2cb4514392e364c48b8c97e726245f94c19931230624c8c989132130064c48c00912f262444b48a391462872535c98914d52cd64c48b3491672c944594c1d8e2230725a3c9af0a062d1a620cc43188126fe2a389be970729dc5c14b8797aa19641748b8713a92cde4d68aa5166d2f9e4ad821912362f9c4ea4b838b462e0c493c923124e22ca5f6c98912e2168c5f6489392562a445378893186131164d689eb10e521d64c4897110b6257443a489b9312226a4c6c333111d281e49a8a4b10c529ee1208ad4913724bc496889a91eb23d453d4a0d91ae23cc4778a0c972b2e545038b030e7a2e7450c4aef8e7a2862486ca0710ee2512481c8831112223a4ffc989171925de4c1897713fe240c4868a4b15dd280e499892d16cf2d9c4bb4ae591be2b94498488f911e25145018b9b188724d44998c4291e323c447689bd131a2baa593c829111e2c9c4a28c449173238c45c4911978a09a423b8a471222)) (q (ReplayFast.packedGroup 6 0x234c561894111b228dc47488b9167a241c5c78c39144e2a9c57b85af176230d44c84941971a12845e28a0516d22f544a08ac7026e1de406c817f178e2b444b28b3b15f626a45e68b2295632b84558878710722bb2558c82911fa2e342508ab1171a12844bb8bc5140925de41488fd15c223b45ea89f1171a252445b8bfd12ee24444a04ab196ba2ac45e28a0495632ac44bb4a0788f22862568cb370b622b4459d4a0391fa2e34250898316ce280c5034ab188f22862483ca37120d24465b48bd515c22e34250813701b205fc5d08bc71352296c5e689111647308c53384a91646223a4a0c8cd11fa2e342508941119a23f448585b112e22ac4438886b1431250657d8a67111e0ccc50c886b10e123b647e8b8d1292128447689410e2e2d7450a8bc51409250647e8b8d116e2ff42508bc5140a25dc522898f158e04dc06c8bc712822832476c8d511fa2e344a484a111da270c5e28a05148a2a843c3883915d923b6476878710722bb2476c8fd171a252445b8bfd094223b447e8b8d129222dc5fe8a7b165226b4552897b12b22a5c59b88730a0630345668b97143a2f746114a7b96ba286453d8b8d094216c44b88b6708f2260a53dc90b148a2c4450248ed978a28144bb8a4511da242c5238269176216bc5c684a1178a28145948a5b17422bb4472847d07a614dc5138a1d156a19845ee8a7b10ee30bc519898291db2d7423c8a1892cb24fc54b8a7316760f4c4b28c4715d623b457480db146230c24f8c8fd171a128443d89f11225252e47e8b8d116e2ff45028977148a28545ae8ba5121616c4523897104d22ac44a58bc716f621ec473813712a52dee5d084ef00a22dea4c7c87b1182263c4478333157e286250ac97708f22862550c95916522a5c53a890b0b620b345d88bdb0b5e2a8460c867311c22852550c971154a26b45508927153a3082522cb8d116e2ff4250897715f62914533888e942b28546104af7952e1c5c57b4c0d935a2a9454c85370b0630324a4c94911dd30362818c0c9293252428984b5139925264a4882911fa2ab45ae83cd14312ab65568b8d0942256c57f8ae718462bbe5778b9495cf2a4c5488537001221545108a6a955b2e342508a9312b626045b38aac91432e342508bc5140a240a440c88911012c2658488a092ef22244bb4a45948a2c2457349ff961227fa47ac8f5176d2ee6584898b1771283e5848a0f14892196432898b12752ade55b89da944f21945134b9d973a22245af4b2996122ca257cc88915f12e365848b8c969b2d344ed4bc790ca2f1a5aecb0916b928665ce888914312bee57d8a4494e322245ce8a7095c32c244ed8b8d09422f145a6494991de25244148ae10a2612d44e64ae196122a4c4ad8b8d094226044788ae094e316fc50c48f195ae23c24a4c94911de144c25a89cc929320a44778b0911122e744ad896b11fa2e342508a9313022b8453a894914e21c5c3c3818916ba2c945b28a911166308a5b2cb0911122e7447e8b8d09422d9c4c18479143129c64328b0911122e744a488d914ea23f44ad8a93130225ac4b98a71161222245ce895b152623f44b58b6510ca252446c895b152626044b58bdf11e6289c61c8bd518762a4c4ad8b890746309c5fc4b6596ba2d9448f8b831522308c07b8a1896cb2c244448b9d11fa2e342508a9313022d9c4c18479143129c65948c39144e29c44798c2316ba03dc50c4c43973a222455a8c4317da232443b8b6512ed27965848bd5165227941d18b18916703dc50c4b2590ca236400485a3160e26444aa89c3124e2e845538a69144d23ce53a8aa708fa2cbc2d784391762249c59288f2929323c43c3883913c2228a478c95b15262fe45d8800914792c1e0048b070b45308e5848b8d094223c46114b8394ea00242d18b831762268c5928990970726b45c14a71954e29c44a488b308712f7e38b8a75152625ac56585370b622ec45d38ba90d6a2f7c48089ad111626bc4d6899f11fe0a543c48c1918420eec09f899b133a2b2c166897913ea159c5b88b5a911716c4565813f15d930ee5848b8d094230ec478cbc51409270e49f89c311e22ba2581caa7129130f64778513096a2732479c99f132123be47788f317f521ce2c1887298772c245c684a116ce30f461d4889961222225cecb9d16132c24432c8f506392e565ca8b0310c92e6e0408bd4910b30445938b1297b30e6c199888e97471d34189844917452d962df8a1891072b7c52d88d6983f06345ac498192e2168c4c0492797ea24044938c1e96932b2c5a48c22964f1efc4474abf88de21c2543cc2b150d2e065c08b7895a32a5c4b28bf890e72a944d6850307a63032605c661141526964d282af1762291c5ab826913aa2b3c5248aa9181621cc55f8ad096571ad42d78a3513d22caa45bc8b7148922264448b8d094122264448bc5140922264448883164d2c4658888f5063a2c245c64b1189422f125cecb9d13162c42566ca8b004225640fd8acd180927ae4f58b64943726944f5805714362c5a5cbc477172e2f62481cab5112a20a4481888501ee2862440c97715c62efa611cab5121a21dc611888118862e6a442c88511162c9a5dfcbbf12ed23862bd8aa1151a159c53e88e093332fe44cc8c0495df23f4442888315dd264e4ca899291432e342508bc5140a2ad247ec895156a28145e284a1171a) (q (ReplayFast.packedGroup 6 0x1f7c5298b29135a2584547898112d629d456e8929124e27ac5278aa9144e26c41d28403123630a400482c514562b6c30a8bb1138a23d45168b450e1e23e25f3cbe7055e28325f3cb29135a2584547898112d629d456e8929124e27ac55489b117ce2832494ca8f12c216c42d18928986f25ac5478961186e264c4b94c2d971a22dc5fe8961151e12845948c2d151e25840108bf912fa2ca42d88bb1148e2d1c004891b16e930b66168afb170e228c5c688b717fa25845478981165225ac53a88ef13c2261409f877d14de2bf42d88bb116ae308435a8009135e301c480892713ca2f844f48aab187624945d98a27161e29cc40d871318392e1e59d89a914b611641348b8712d9307647a8b61183930b661b81fb185a0022562c50300420f8c5624ac9951e2b22477c8d511de2f545c684a1156a303456f88ed14aa231c5e28a05113a22ac4a488d31052223c43e8bfe91df23bc5c684a1156a303456f88ed14aa231c5e28a05113a22ac4a488d3169e20a4447887d17fd2d3e55a8c0d15be23b452a88c7169e2e342508b0115f62a345e28a0515762adc44e8b291736305c56b82df16ba20a4589888f17b2308c0f08a030a6e257451d83e310ea169c00689f314da25e45108bef165629cc5ad8be313b2274c1838bd313912ad64a48a0e981b23bc4148c0d156a2bbc5b488ed14d62b5c51a895d0a6e28ec5118a98946b0b7c5ae4a6b91fa2e344768949116e2ff44638a5514262862577c8fd11da280c0d58a18956b20a45c684a1178a281455a88ed15de308a606cc0d11fa2e342508bc5140a23b44a48829116e2ff446388ab11a628640a5886b11c6237c5ff8a8910fa1c744474a99953229ac51a85af12dd303646a88fd11da28641e68b5d11de20a447e88ed171a252445b8bfd094228fc501895d1652231c52a88ab11a60f8c50c873d1426308c56b8875153214dc6068b6711462c2c4f08bff137e22bc5948bd514321cf46118c0d1146278429b886b02962e342508bc5140a231c52a88df15121c7417c888f15f6287c4728a1d0b5e27cc4c649bf967626fc4db8c47170128fe0d58a1891db2524476882915c228fc4f888ef171a12845e28a05116e2ff446e8a9712c62b7c460888518462e9c5658071175e283246ec963152e2e3445b8bfd11ba16c452382cd17b625e456f8879119e295c5d38c2293e328fc47e8b8d129220a445b8bfd15c223b456f88d3140627c44668b8d09422f145028bd9165a21fc5268a5115762bec58888cd17b22cb4520887f15aa263c4478a4300262f92588c95903f630142d88b1105992d665d389c694af2da454b8b8d09422f145028adf14ae2c9c5ac8abb1232295c5c684a1178a28145938b5903f61df457d8951031a117c513888f147226f44da8c451831246648c8b3512462e145518afb031a117c4478a39137a2bac5084879971a12845e28a0512c62c4c5d38c229627295c5938b2c91bb23740388b13119e2832589c07115be2ebc59d4b1197b625e45c2891916692f9606f8be4947f2e344a48829116e2ff457088ed15be12845ea88c1160228fc5c688b717fa234c54b8b1115be2a5c5ea8b01118225645948b8d09422f1457d8a0503f62f645898ad5165a21fc611888f14822aec06f878301a621e45218be510e223ec42589bd111a2d742d882cd17621c5c29b8b3712f21ad448b8ba918322cd44cd89f496232c445014a3f978a281457d8a8b1622280c5ec8ad5165a21fc44780df01a621e45218bfb11f628fa550c9fb174f2ec45ab8ba70d6a003448a4b1195be2f545808959171a12845e28afb140a07ec4428c2313f62ec45ab8ba70d6a003448a4baf91ce2b5c38b8baf0bfa2d72508cba10bde196c6104ac9898a256460248ed90522b844768ac911de278c5084ac993c623b44a4882911de2e3445b8bfd15922c445024ac995c22b243c3883915d92b265948ae112c62b245708aa1152e2ca448f8bd517120f8c2288b1c95432d745948bd512c62a845588c23138e16c45d88b5712e216bc006893916062dbc5138a6914392a865708bd5171a12845cc8afb11b62a82564cba1175609a45238ac89717258c5bf8603171525465288a2f183f307c44748dd952e258c5fc49df92c62fe2593c707164d245648a89df112d2846508878710722bb2508c949142223745028b8d09422f1246ec963155e2e344a488b717fa234c46e8a971562308c4e385b1176225c435a85af1272254456148dd91ba2e342508b9915f62b6454b81fb121616c41668bb112e21ad42d78b7311822acc6088bdd10d2223c55d80df10fa28bc58289b3144e29f450e85c3165d2dce6118b03144e28bc447871d16e6254446a8a1c91bb23745d04a1196d2258c5088a4704d22a1c5088b57001a2da448f8963171a22dc5fe88df18162b0c13d89ee950f2eac5d04c0b919e302a508ca9712c62fe246ecb8d0942252445b8bfd17322bec4858a4704d223744d0899f13a923765c684a1129222dc5fe8b9915f6242c5d288dd12162ec42d782cd17b6291c2d888fd142222045818c19150e238461048dd9846304444788dd11aa21f45178bf7134a2bb450e8bb5144d2b0e46a8a1c92a309bc4a849c39562297c6114ab198222c9a476c8ef1052280c47e8ae111da2f544f88ab1140e2d7438b8b8d138620a45ea8ae1152e252445b8bfd119a) (ReplayFast.packedGroup 6 0x2abe6118a95155d286e1578a1a955f258c557888113322fe2558cab110522af44b18aaf11de285c52c88fd174a2c0456f80c70752006449f8ba11586230453a8b8d09422f14502894d11122efa4a6cc23164e25345cc8abb15f62a2c0fd88870b620b345ab897117b625e45828b8514fa29e459a892713ea269c5244ab190522af44b188ef142e2ca45808adf018e0ea400c893f137a2e845618acf110e2e342508bc515f628145cc891f12c62ac44e18c2310b627e454a8c351831221e54581fb1216221c5fcc2af15d926a64d4891f12c629d422c8a5b17f22e2c1348a7f11492c064b18b8d09422c0457d8bc5151607ec50288851542308a55ec8fd157a2d744148b4714052b3e35089a90b62291c1348acf162e21b44cb8c18957b23bc50b8abd11fa2e3425088291406299456f80c7003224fc5d0845916862f144a54b4388b22af4594895914b609a45238b431216308c52284a917262812532c8ef171a12845328bc5140925d646a8974927f26e449f497592ea2f0c45d8a0f16ee2ec456448bb971a12845e28b4c97872b845c688b717fa2da45ea8bc31176256c5478b8d09422f145028b4912f6228c537895b16ae003451d4a6f94de278245dcb5d1176280c547895b14ea2d6447e80f714312d666118b59174e226456288c9123e25ac4ad89ad132a264c493890510b620cc5f44ac5933227844514bc391fa2e3445b8bfd16d22f545e18b5d158a2c7c61180f714312b165ea8b69171a22dc5fe8bc316ba23bc5018ac517aa2da45c688b717fa2f0c5ae897d17aa280c0fb88ef11a21f7c572497d92fa0abc506497d94ea2a3c4be895b17f12b164518ac503ee23443ef8ae4958b2cec562820113c12b1659d89a912b62b142d88a4704d226244ea89a118312b164518b3b151e256c61a89e096b32a3c5ac48bb95be23bc45d8b3b024a01ac4e64a0b824a01ac4e648bb8fbe22ea4bdc3e3123e25ec010850314162b1443782cd16ae1b1c453800d16962daa5a4c95b14062d245018adf11ce04dc46888df113d2d2659d89a908b204240928b49148e2d5c1348a4918352d2647e8a71169125f64be895b130225ac5544bc3951e29d45e183e31252228c4d18a6f13c12f0e4ad88fd171a12845e28a0514062f0c50188fd151e256c47788e7026e23445388c23125228f4004885517962ec45108bf914de2ccc56b8bf3144e2c6c5b689bc97872cec22c8a5b04d2291c5e18b489347247c4b5895b0b622ec45238b57134600240068c071236298c5ba877f17212f0e2df8a189253256c547898112d629d44be802117f22aa655485b096ef2ddc0048a8f12c204cc4824975971a20a445b8ae117fa25d44948bc31146230c5e88adf151e25846158ad313c22f1c09f8999064a1ca42d88a4716fa0dd45d68b53174a043c54f4c2b9676049403589cc97a32d745e88b3b024a01ac4e648c39252280c4618b3b024a01ac4e64975971a22dc5fe8975185630b45c688b717fa2c844ba88a316522e3445b8bfd151e231448f89e10efa2f02462c8c512ea30b456f88fd171a22dc5fe896b151e258453a88ef15ba280c50c8c3b17da2d544c28a6f0b622ec45238a010d6a29cc2bc8901117a237c44f4b219676049403589cc98572d7447e8b29151e25846158a03123e286407b8c2316422e9c52f899f1332272a5e1cb8d09422f145028929151e25845e185b10b4622845058b5d1206308c4fd82e91209228647e8a0311422e342508bc5140a00844be896b151e258453a88fd122e2d2462185b1176226ac5e78c2091432d1c5ae4a0b80422fe25e1c97d15be28045e18b3b118a287446f8a0a9187230c56f88e7026e237c44f492991fa24a45ae8b4714062c7c4508c22963f2a3c4b08a910012215458f89f3144224525a3c47914312f4647788c50bfa1f7c57249299252228c4f08a6f1762002451e4929804225f44b08a8f130225ac53a892917f22aa65d88009123630844d5c9ab1552249a48bc8fd14e2280a4e5cc1910b524064808927166a272c48b874117a130ee50185bf18452d564f088a292eb2e3445b8bfd12ea30b447e8b8d116e2ff45aa8b29004226b44be8adf09422f14502896b151e258453a88ef187625ec4f04c3b988630ec56585b1059a2ec45238a01168e240449389eb17b61ad45a28b75166a29f451389d313ae249448b8ab91036307457d497596ba2ca44d688fd1856280c48f8b21184603dc50c4b21951e258453a8b21174e297a615c8fd140d2d565948503004226b44be8a8f12c20f8c48f8bf90b622d546158a01168e27ac4ba85b8985b2ca447e8b8d116e2ff44b5896114ea30b45ae8c3715b22cec50c8afd130e247c5838a52930f23f46168b5d143211e45014afd951e25841008afd186a261c4944c358efa221a56ccb5d186e228c594896b151e258453a88ef15ba23f456c8c3516ce16c45d88a47001204b448d8c0715ea104c4c28c21135e309448f8a0308f228625b3cc3711fa2e342508961151e26045b38b29143211e44c1891f17ce294e54880f718452f9e4b58a8f12c229d44cc8b06986b25845478b2912d629d447e892913c2261461a8afd1762308400489af180e104c612891f140611e450c4c3791de2e342508c3715f62f9c4778b29135a2584547898112d629d452989951326249c60385b105d22262529c97b13c2)))) (q (q (ReplayFast.packedGroup 5 0x224644888fc925b24b447e4a9b953623f2497c92f11fb23f447788d514ba28344638975147e235450688c711de297447e8a19142609644b18b0b10d62da443e8adf075225a450e487d90d62f545c684a111de235450688c714ba2f14502882914c222ac44e888f10fa2ffa4bacb5d0c1225d2435c8d5141a231c47e8a19029621ac4dd89ed0e3a238c46f8a8893db2e342508bc5140a20a446a8a0d118e2984455888f10fa2ffa4ddc8fd1052235450c8a0d171a128447788c714ba284c12c8bc5140a2c2c4b18ad7147e2ca44dd888f13da28744b4876b0f8627324b4c96916de2b8c00689f90c1a300251fc8d511fa20a451f8a02941b235447e8a19141a23f450c8b4d10522e3445b8bfd1416232a506c3cd16b9232e47e88ef11aa297450c89631426232c5064b4d90522d32505c8d50e7a282c5768c230702259c6048a9112aa2c524b1c8d511de020c5064b4d9406235447e81ab14312bb630686cb15d925d65098a1891ab23544ba8b4d12c62d5c0068ab116d223bc4738bd913ee279c5324b4d971a12845e28b4c92c723bc4738bd913ee20a45328963159623bc4738bd913ee23f45588a6516d2296451289a916ba03dc50c4a5991de239c5ec89f7171a12845e28a05156220a45328b6917aa296461a8b8d09422f145028459135a242c5398b2715f530d64818b5c9597308c54a8acb186a0abc57649f7905229944fb8879119e283243ccb8d09422f145028b1310f22a5461149f791ce2ac44148a6517aa27dc4678a0c93ef2e342508bc5140a23bc52c89f7113a2c4c4478c2311d627ec49f81fb08be2bea4d6c9ad123e258c53a83e3004225ec2818b7f14fe2a144548b31128605e44a748e7956220a4532896316d223bc4738adf018e0ea400c813d17422b0c4de8acf13522abc5ae48e7956220a45328b6911ce2e845d38b57001a279a5d3cab117aa23bc5d38ac314ca20a44738ba114b22e342508bc5140a258c4438afb164e308c54a8acb186a2fe2557c8fd171a12845e28a05155e23f407b8a18964f2c9c5fb8c1e974f2ac45b48a651052239c5d08963174e291c1348c131616291c567876b16e92e9e5858ab114ca20a44738ba1171a12845e28a0512c62da45ea888715f62e9c4b182af138e308c5938951144e286c5a887c30ed62de25d3caed0efa08045bf48e7971a12845e28a0512c62f5446788e71626308c54a8ba713be2b5c46f8b9e97b3006409e893e94cb2ac45b48bd511de23f44148a0312b2299456f80c70752006409e89bd127e2e845618acf110e2e342508bc515f62814533888f17b2281c5178b5d144e116452d8a1b045e11dc39d8ba31831) (ReplayFast.packedGroup 4 0x27ba498c89112612a5647e8bf50b62251c35a84d5152a27ec0fd8c3292b320a4570892f112225644318b0913fe2254538890c92b324bc4968891177223f45c684a112b22fd42d8886316122f1444a8a051496223c5338afb03f62ce2498cb8d1262223a4ffc92d13fe2be42508aff112929865308bb991fa20a45dc892b128e135400486b5112524ae47e892b10522fd442d8bb9151e256c4e78b69117e2e7448e8a9315ba2fc43ca89ef16ba0e041928bc713a22cea5ceca8f15ba2e745f84add90522a3c50c873d1845273e47e88291772256c5fa885b151e273c56e8a3b17e12b764148a1918461cf45474a3b8f2a28ec5ae49cf951e273c5ce8bf0939f24bc496882910c62a3c611861d14952e7630e873d17392a4e47e8829128e00245dc8a9315ba273a495c8fd1052251c00486b509aa2ee4449892d125e24ac54d88fd165224844148bb912b62f545fa885b128e00245de8a8f10ca27bc5f483a3054624145408a83128617a45144add95ba30f2547c82915c22ee447e8a8f17ea16c44ac8999125a24bc47e8bf50b62251c0048bbd112e226c53b88fd12b22a3c5fa85b1128e25846024a7796d229dc4ac8a8f180a0d444824bb991fa2ee44a24961951e258400482e9120929de47e8a9b1242258453b8bbb133e2fca495c92b11f9)) (q (ReplayFast.packedGroup 3 0x27be4f780a916b924c6414893090c727fc4314bab97ea2eaa52acbb914aa231c44e4a6194c222ac4638bfe926f295449b8bb897d725645f58bb8923b16dc5dc4a1392b2231c52a8a1291fb247447e49ef925e27ba4a3c64d11f92d065a08947091d2fd65fa8476925f2fd442d4863905224bc4314bf590522fd447e49479052251c47e48c792b2231c5dc4a5592b229545dc48ab915625664ac882915c2278c497892d11fa29845dc8a9b12ba2fd442d8a95184624c44488c1116d211dc2d88bbd123a2e342508bc5140a2b0c4818b5d07c6220c58988ad116222d446788f712be2e82448cbb911fa30445b4891d04f6) (q (ReplayFast.packedGroup 2 0x2da44988a5515be2c2444a8a1914262b5c5d58ba11586235c5dc4ac395860d544ac4ac395861b0c5dc4ac39586031c5dc4ac39586061c5dc4ac395862d745fd827b128e0f4c5a04bd5926e2f54431887b14c124de498893710c62574498893710c623f452a8beb123a2c2456188951432284c4f782df12b1) (ReplayFast.packedGroup 0 0x278c49b8bd512ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080010000010000000840000000040400000400000210 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080010000010000000840000000040400000400000210 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
  have b53 : plus l z d 53 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j7.mpr trivial)
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
  exact peel_all [4,9,34,58,66,102,107,136,160,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b51,b53,b68,b80,b87,b93]) rfl
