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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1168690358751333830316596068440)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 18143082831881) (leaf 5021876)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4489629) (leaf 1049828770395719859609753681960)) (leaf 4530727)) (.fork (leaf 124805644050563) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 123709622395033)) (leaf 4407731)) (.fork (.fork (leaf 70927023349823) (leaf 4489631)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4407727) (leaf 58384671)) (leaf 30238650343447)) (.fork (leaf 85214097530891) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 141304358969585)) (leaf 132507192074449)) (.fork (.fork (leaf 56548065) (leaf 140202699514015)) (leaf 4243739))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 727958917284696616160911966214)) (leaf 469282267927)) (.fork (leaf 52212482138) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 127004935774343)) (leaf 4522397)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 44535120011273)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4538779) (leaf 85221748859011)) (leaf 85218258313243)) (.fork (leaf 4506001) (leaf 119311039013061))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4473299)) (leaf 114912858284177)) (.fork (.fork (leaf 42682916941) (leaf 4366867)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4506029) (leaf 4440477)) (leaf 4588001)) (.fork (leaf 136904298930329) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 135805324288227)) (leaf 58384717)) (.fork (.fork (leaf 55528894341157) (leaf 4555255)) (leaf 5021748))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4424089)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4465183)) (leaf 105015105904807)) (.fork (.fork (leaf 623) (leaf 54843921)) (leaf 4522391))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 438945358537)) (leaf 140204578889919)) (.fork (leaf 138004481728715) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 762606125262424593148619816980)) (leaf 136905775440087)) (.fork (leaf 53008689) (leaf 471966950177))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 133606435217507)) (leaf 4440493)) (.fork (leaf 458812007165) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 132506252353681)) (leaf 80823433846787)) (.fork (.fork (leaf 4424109) (leaf 62125695688749)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4588003)) (leaf 4440557)) (.fork (leaf 55761537) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 54712833)) (leaf 464718308107)) (.fork (.fork (leaf 141304358985951) (leaf 132507057823917)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 54352341) (leaf 1178586625400023222798062420060)) (leaf 137996964552795)) (.fork (leaf 53959077) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 679)) (leaf 5014110)) (.fork (.fork (leaf 58384665) (leaf 99509896421429)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 127007486189767)) (leaf 57727112241161)) (.fork (leaf 1228113899115946189564484649072) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 55974555)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 70926889607261) (leaf 4407779)) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 122) (leaf 4563499)) (leaf 671)) (.fork (leaf 121506572230797) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4972590)) (leaf 24740152582149)) (.fork (.fork (leaf 67626206978075) (leaf 4268551)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 67627415068771)) (leaf 131407277777123)) (.fork (leaf 123709085556881) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 128107668971721)) (leaf 53332690001951)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 458677773053)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4366867)) (leaf 18144022437905)) (.fork (leaf 130) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 43433863553039)) (leaf 645)) (.fork (.fork (leaf 141304224751841) (leaf 4473285)) (leaf 4522419))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4243741)) (leaf 53942691)) (.fork (leaf 100617059360903) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1109252612881106658073752371264)) (leaf 43432789811215)) (.fork (leaf 35737416622125) (leaf 4473289))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 72018481422339)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1059748007188411278803332268172) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4407707)) (leaf 4538783)) (.fork (.fork (leaf 35738356211743) (leaf 112707257475149)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 139105067032699)) (leaf 136904298930377)) (.fork (leaf 66527500738601) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 56695539)) (leaf 52229017165851)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 119311441666201)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4588009) (leaf 4555237)) (leaf 990414901474535384244131266576)) (.fork (leaf 458543538941) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 119311039013063)) (leaf 35737416605737)) (.fork (.fork (leaf 54663675) (leaf 57629541)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 4292893) (leaf 57990033)) (leaf 138004616012003)) (.fork (leaf 631) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 70927023743041)) (leaf 4588031)) (.fork (.fork (leaf 58384725) (leaf 112705378295877)) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 827006209981051255601953849414)) (leaf 56138415)) (.fork (leaf 4325725) (leaf 124801751228515))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 116008879808643)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 443777786579)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4522495)) (leaf 130304007577645)) (.fork (leaf 464449839883) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 67627683438643)) (leaf 124808194449539)) (.fork (.fork (leaf 575) (leaf 1262776220732490710621275799678)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 55941783) (leaf 53331750395921)) (leaf 103915996749877)) (.fork (leaf 55073325) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 66527500738633)) (leaf 54494462076)) (.fork (.fork (leaf 105014032031895) (leaf 58384705)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 51809779796) (leaf 67626072694811)) (leaf 55958169)) (.fork (leaf 1188499817268455153417153937504) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 51132727140421)) (leaf 4587989)) (.fork (leaf 57105189) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 137996964618331)) (leaf 1084509830362490931463398277174)) (.fork (leaf 35738356211759) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 58384719)) (leaf 86322065793051)) (.fork (.fork (leaf 4587973) (leaf 1010224360840251973481320742936)) (leaf 4309293))) (.fork (.fork (.fork (leaf 54139323) (leaf 40266702889)) (leaf 4407743)) (.fork (leaf 22541129293829) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 141303956283609)) (leaf 132505178546321)) (.fork (.fork (leaf 4473239) (leaf 1188490447982663666200514658400)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 469148033815)) (leaf 841863303177095435342177665044)) (.fork (leaf 101716972740661) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1143923699357457876775989264462)) (leaf 4407759)) (.fork (.fork (leaf 47834058006599) (leaf 464584073995)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4260137) (leaf 1084509830141125496230477217846)) (leaf 4407799)) (.fork (leaf 4227417) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 441898509007)) (leaf 443509318355)) (.fork (.fork (leaf 99516339658901) (leaf 841863304062557166928214392852)) (leaf 53746059))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 56875785)) (leaf 1143928535577245169356555534414)) (.fork (leaf 70926889525345) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 911196409186092210184164016176)) (leaf 139103053652125)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66528037642313)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 45099130993)) (leaf 53330676293649)) (.fork (leaf 58384693) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1188499817268455151218130681952)) (leaf 52822711)) (.fork (.fork (leaf 64328477483107) (leaf 33538661785629)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571523) (leaf 70927023808609)) (leaf 96218475782191)) (.fork (leaf 4587985) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1138976170883411369896697168012)) (leaf 4506061)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 633)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4538849)) (leaf 4596271)) (.fork (leaf 53332287348809) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 990405230067978467210733617168)) (leaf 140202833862815)) (.fork (leaf 45636067449) (leaf 4358465))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 125908377215173)) (leaf 136903762026697)) (.fork (leaf 455456154355) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1134023806189564056888371396682)) (leaf 4342093)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4505991)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 26)) (leaf 53332555767885)) (.fork (leaf 693292364427837485998026178580) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4342045)) (leaf 99509627953173)) (.fork (.fork (leaf 444985893593) (leaf 141303419248833)) (leaf 56859399))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4358445)) (leaf 42336097181701)) (.fork (leaf 132506789388457) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 136905775325399)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4440525)) (leaf 56351433))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 62127843434573)) (leaf 141304224555201)) (.fork (leaf 118208171548823) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 7147429601283)) (leaf 105015105675311)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 585)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 48453926946) (leaf 131405666967751)) (leaf 132506789159081)) (.fork (leaf 57729259741193) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 50467438656)) (leaf 72019286728707)) (.fork (.fork (leaf 140202833862871) (leaf 141302345474265)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 131403384938543)) (leaf 141303956283625)) (.fork (leaf 4456905) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4440541)) (leaf 140204578857083)) (.fork (.fork (leaf 136905641205941) (leaf 7129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 673482905652448238364382052364)) (leaf 4571537)) (.fork (leaf 46734143692805) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 122610110881991)) (leaf 135804250415255)) (.fork (.fork (leaf 53330676293661) (leaf 137997098901595)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4489713)) (leaf 85214231765019)) (.fork (leaf 56482521) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 708149458509379421723259224078)) (leaf 4555181)) (.fork (leaf 911196409186092210184164016208) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4538769) (leaf 55040553)) (leaf 4473301)) (.fork (leaf 871577492225609516479488393248) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4211027)) (leaf 69826572574767)) (.fork (.fork (leaf 96210421899303) (leaf 128107668906183)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 673) (leaf 55237185)) (leaf 464315605771)) (.fork (leaf 4588017) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 132506252353741)) (leaf 129208120270947)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 56515293)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 67627817787491)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 96216999387271)) (leaf 96217938911367)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 18144022454287)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4563499) (leaf 127008828350631)) (leaf 931005867666333555936184696888)) (.fork (leaf 57416523) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 43891023967)) (leaf 45501833335)) (.fork (.fork (leaf 50601672770) (leaf 4506065)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4407755)) (leaf 4505997)) (.fork (leaf 105015105871919) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4407687)) (leaf 615)) (.fork (.fork (leaf 107211712913411) (leaf 135804250415303)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 42817151055) (leaf 56154801)) (leaf 629)) (.fork (leaf 4309329) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4522393)) (leaf 139103322218701)) (.fork (.fork (leaf 4440475) (leaf 871577492225609516479219892256)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53332287348821)) (leaf 4424093)) (.fork (leaf 140204713140347) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 42951385169)) (leaf 53778831)) (.fork (.fork (leaf 4210971) (leaf 118207768879239)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 87421577420827)) (leaf 103915996995637)) (.fork (leaf 11545476112387) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 55531042054213)) (leaf 639)) (.fork (leaf 15940171481205268579) (leaf 56711925))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 138005018534011)) (leaf 106114751766697)) (.fork (leaf 52883652708) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 133606166782051)) (leaf 106114751783085)) (.fork (.fork (leaf 4489613) (leaf 53332287234073)) (leaf 54680061))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 124807791796355)) (leaf 4325661)) (.fork (leaf 4473319) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4456895)) (leaf 132507192058031)) (.fork (.fork (leaf 58203051) (leaf 51129505521691)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 56367819) (leaf 42334217674757)) (leaf 95111044505643)) (.fork (leaf 655) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1208304440340565946931072008296)) (leaf 68726792233005)) (.fork (.fork (leaf 123709085573265) (leaf 53332555702301)) (leaf 54335955))) (.fork (.fork (.fork (leaf 56679153) (leaf 1257824460501553204927940493436)) (leaf 140200686117039)) (.fork (leaf 121509793800269) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 119311441666247)) (leaf 128106595147973)) (.fork (.fork (leaf 140204578660475) (leaf 4489665)) (leaf 4235779))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 577)) (leaf 136901614280857)) (.fork (leaf 138003407855771) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 134702322327605)) (leaf 4424165)) (.fork (.fork (leaf 57465681) (leaf 140204310323383)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1163730740281207899548793618518)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4325697) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 141303419314385)) (leaf 134705812644067)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 85218258296859)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 43756789853) (leaf 127005338443943)) (leaf 123709890928845)) (.fork (leaf 4424105) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1005271996146404661023355322390)) (leaf 4407703)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 141304224768237)) (leaf 122609573945543))) (.fork (.fork (.fork (leaf 55450203) (leaf 119311307448473)) (leaf 653)) (.fork (leaf 931005867408065628105368862776) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 466060649233)) (leaf 62129454227497)) (.fork (leaf 66526426865689) (leaf 4440451))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1049843277800703140339202981928)) (leaf 53582199)) (.fork (leaf 4555253) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4243797)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 135805190037703) (leaf 26940249612297)) (leaf 4268551))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 109411541508227)) (leaf 46843117578)) (.fork (leaf 53332555767837) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 95118829920301)) (leaf 48934106603603)) (.fork (.fork (leaf 70925010313297) (leaf 123709085573321)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 62126769446957)) (leaf 95115071070253)) (.fork (leaf 4210975) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 475188568873)) (leaf 99517413531813)) (.fork (.fork (leaf 453979579121) (leaf 47380054034)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 66524279136309)) (leaf 105015105904687)) (.fork (leaf 123709622509721) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 57809787)) (leaf 70926621139049)) (.fork (.fork (leaf 53332689936415) (leaf 4473257)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4571585) (leaf 64328745918563)) (leaf 140204444672231)) (.fork (leaf 4506055) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 467671458581)) (leaf 114912724033613)) (.fork (.fork (leaf 130307497500845) (leaf 643)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 123710025179345)) (leaf 822024830477183337389646970892)) (.fork (leaf 4588027) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 53331750363153)) (leaf 121509793849421)) (.fork (.fork (leaf 127008828317795) (leaf 53975463)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4440523) (leaf 4538775)) (leaf 1163737994057491022557568221270)) (.fork (leaf 55530505150469) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 13745036271621)) (leaf 57645927)) (.fork (.fork (leaf 106115691372719) (leaf 66528305913909)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 123709085556937)) (leaf 131407143362735)) (.fork (leaf 122609976533143) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1148880900271092483464258715728)) (leaf 4342049)) (.fork (leaf 1143928535577249675705230868558) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 117110136348821)) (leaf 1129071441495734758279361364040)) (.fork (leaf 35737953558581) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4505987)) (leaf 68727329169461)) (.fork (.fork (leaf 136901614280873) (leaf 121510330736797)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 467537224469) (leaf 58384753)) (leaf 106114751766673)) (.fork (leaf 58022805) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4407683)) (leaf 68725718556749)) (.fork (.fork (leaf 113811198697607) (leaf 57432909)) (leaf 4489627))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4440571)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70926621089897) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 26941189365801)) (leaf 468879565591)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 53762445)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1143928535577249675704961974350)) (leaf 4456879)) (.fork (leaf 128108608643271) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 478275953455)) (leaf 57088803)) (.fork (.fork (leaf 137997233119323) (leaf 103916265447477)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 30239724216359)) (leaf 67627280851043)) (.fork (leaf 55204413) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 124808731320451)) (leaf 141303956300021)) (.fork (.fork (leaf 31339772813353) (leaf 46173003905)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4424189) (leaf 57072417)) (leaf 114912724066449)) (.fork (leaf 4432411) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 42280214599)) (leaf 98)) (.fork (.fork (leaf 4587981) (leaf 127005338427527)) (leaf 4473223))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 461630923525)) (leaf 4555235)) (.fork (leaf 48856629288) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 96210421899279)) (leaf 141304358985975)) (.fork (.fork (leaf 53205321) (leaf 132506252353737)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4489723) (leaf 1138976170440675999679115264076)) (leaf 70927023743073)) (.fork (leaf 4538777) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4473305)) (leaf 58006419)) (.fork (leaf 53330676293663) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4506083) (leaf 990414902064898750246649167888)) (leaf 139105067180253)) (.fork (leaf 101716973658265) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 137997233119339)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 139105067245789) (leaf 86322064891931)) (leaf 58384669))) (.fork (.fork (.fork (leaf 460020114175) (leaf 85222151577731)) (leaf 120407194820635)) (.fork (leaf 641) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4309289)) (leaf 46732801122309)) (.fork (.fork (leaf 96214716899367) (leaf 87421711769627)) (leaf 172))) (.fork (.fork (.fork (leaf 4587983) (leaf 130306155323469)) (leaf 4456953)) (.fork (leaf 473577759523) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 34638307647519)) (leaf 141302345474257)) (.fork (.fork (leaf 130303739125805) (leaf 4465183)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4227393) (leaf 66528037642341)) (leaf 114912858317001)) (.fork (leaf 4407711) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 101717107974297)) (leaf 56171187)) (.fork (.fork (leaf 117111747322053) (leaf 4456849)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4571561) (leaf 34636696870927)) (leaf 69823350956087)) (.fork (leaf 57039645) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 123709890863261)) (leaf 4522421)) (.fork (.fork (leaf 123709622493337) (leaf 4555261)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136904835670185)) (leaf 87421443301511)) (.fork (leaf 137997098901619) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 138004750229731)) (leaf 40669405231)) (.fork (.fork (leaf 140203907735727) (leaf 106115288703129)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 53926305) (leaf 105015105904783)) (leaf 911196409186092209084383756336)) (.fork (leaf 4555177) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1084492905179650891422031331382)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 62125695672361) (leaf 135805726941411)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1218209169838954549289179250796)) (leaf 134705544077493)) (.fork (leaf 58399683) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 881482221023039860632889884708)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407767) (leaf 4588013))) (.fork (.fork (.fork (leaf 4407791) (leaf 97318390292525)) (leaf 4456945)) (.fork (leaf 139105067245805) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 47782756376)) (leaf 57449295)) (.fork (.fork (leaf 141302345490653) (leaf 1064700371882249584611597336622)) (leaf 4522465))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 119311441764563)) (leaf 955748349207967563039883952259)) (.fork (leaf 53823291506) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 29139004497941)) (leaf 4587977)) (.fork (.fork (leaf 100617059377319) (leaf 89619258433539)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4456857) (leaf 454113813233)) (leaf 55056939)) (.fork (leaf 136901614297269) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 62129722662957)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 22541666164741)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4489645)) (leaf 4473241)) (.fork (leaf 437334549187) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 85214097530899)) (leaf 70926620958785)) (.fork (.fork (leaf 44) (leaf 86322065875085)) (leaf 4522493))) (.fork (.fork (.fork (leaf 450892194535) (leaf 139104664461493)) (leaf 26939175854089)) (.fork (leaf 4276533) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 452637237995)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4424177) (leaf 53331750412305)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4260143)) (leaf 4522491)) (.fork (leaf 29138736029701) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 53332555735117)) (leaf 44535388905541)) (.fork (.fork (leaf 99509896388629) (leaf 70926889590881)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1242968575382764907675556167798)) (leaf 599)) (.fork (leaf 4497955) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53689057392)) (leaf 136905372803303)) (.fork (.fork (leaf 469013799703) (leaf 130304812884013)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4588005) (leaf 1267728283084220674327277469824)) (leaf 101717107974313)) (.fork (leaf 132505178595533) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 140203773255855)) (leaf 127008023060679)) (.fork (leaf 131403384741935) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4342109) (leaf 1247920940039705221737177874552)) (leaf 5218380)) (.fork (leaf 4440461) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 226)) (leaf 56531679)) (.fork (.fork (leaf 53017886822) (leaf 56302275)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 139103322218709)) (leaf 133605897429091)) (.fork (leaf 132503030833297) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 58384687)) (leaf 137997233119347)) (.fork (.fork (leaf 457201197817) (leaf 54499815)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141304224686305)) (leaf 139105067163771)) (.fork (leaf 4522457) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 136905775440055)) (leaf 53331750395977)) (.fork (.fork (leaf 4473317) (leaf 29139004465157)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 5218508)) (leaf 58383297)) (.fork (leaf 141303956250817) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1238016210762704572061983604852)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4555257)) (leaf 4424141))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 1109271653573455062323789299776)) (leaf 53331750412365)) (.fork (leaf 85214231748619) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4538781)) (leaf 35736342732817)) (.fork (.fork (leaf 16480603444543774819) (leaf 119311441272983)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 53598585) (leaf 35738356146207)) (leaf 67627683438675)) (.fork (leaf 130303739076653) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 123709085573325)) (leaf 35736342749201)) (.fork (.fork (leaf 48051224604) (leaf 980510172086854270676569718796)) (leaf 681))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 136904835915945)) (leaf 53332287332425)) (.fork (leaf 4555201) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4555249)) (leaf 138005018599603)) (.fork (.fork (leaf 461496689413) (leaf 437468783299)) (leaf 4538755))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4227369)) (leaf 52231030431771)) (.fork (leaf 140204578824383) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 451026428647)) (leaf 439079592649)) (.fork (leaf 443643552467) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 134705544192197)) (leaf 89620063739907)) (.fork (leaf 635) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140203907735759)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 44964896879) (leaf 35736342732825)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 841863304062557166928214507588)) (leaf 99509896388659)) (.fork (leaf 127007083520135) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 16476112489837125755)) (leaf 4497955)) (.fork (.fork (leaf 44535388905489) (leaf 99517815234611)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 114912724066501)) (leaf 129207851311203)) (.fork (leaf 119307280507029) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70926084087873)) (leaf 141304358772929)) (.fork (.fork (leaf 4489697) (leaf 138005287166179)) (leaf 5218911))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 140204444672215)) (leaf 4358529)) (.fork (leaf 95117218521101) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 140204578824415)) (leaf 66526426865737)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 138003542139035)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 69826975031351)) (leaf 119309428007063)) (.fork (leaf 101716973494325) (leaf 44533509529617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 128108474425541)) (leaf 138004481663099)) (.fork (.fork (leaf 53565813) (leaf 113810124972175)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 66526963769429)) (leaf 58384685)) (.fork (leaf 120406926319643) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53385567)) (leaf 95111849811981)) (.fork (.fork (leaf 4473267) (leaf 105015105872015)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 445120127705)) (leaf 452368769771)) (.fork (leaf 133605897822307) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 118210990497927)) (leaf 62129453998121)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 836910939368709853920291733522)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 97318390276241)) (leaf 136905372803301)) (.fork (leaf 105015642808479) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4506059)) (leaf 4440573)) (.fork (leaf 4571549) (leaf 4555265))) (.fork (.fork (.fork (leaf 55220799) (leaf 1148880900271092483464258256976)) (leaf 455590388467)) (.fork (leaf 665) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1247918824308831417896466317432)) (leaf 132507057627309)) (.fork (.fork (leaf 4440533) (leaf 1208304440598833875863278780520)) (leaf 4407803))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53332690001999)) (leaf 45631544647683)) (.fork (leaf 57613155) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 137997233135739)) (leaf 54876693)) (.fork (.fork (leaf 132506789404841) (leaf 4260113)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 141303419347177)) (leaf 250)) (.fork (leaf 583) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 54155709)) (leaf 54303183)) (.fork (.fork (leaf 51407077454) (leaf 120406926254107)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 54696447) (leaf 118209782145159)) (leaf 62128917192777)) (.fork (leaf 4506031) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 95118293082253)) (leaf 87420906365063)) (.fork (.fork (leaf 51132995575877) (leaf 140204577906811)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4522395)) (leaf 54122937)) (.fork (leaf 4432411) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 53328528793617)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 118211393151111)) (leaf 57269049))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 44531361898505)) (leaf 4210999)) (.fork (leaf 136905641238745) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 140200686117023)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 99515801968661) (leaf 657)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 96211495673871)) (leaf 467402990357)) (.fork (leaf 95111849844781) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 66524816023605)) (leaf 29140078370853)) (.fork (.fork (leaf 4473321) (leaf 455321920243)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 435992208065) (leaf 46574649350)) (leaf 99513654485013)) (.fork (leaf 96218744217647) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 133605898084451)) (leaf 35737953542169)) (.fork (leaf 56187573) (leaf 47245819920))) (.fork (.fork (.fork (leaf 57056031) (leaf 97318389293101)) (leaf 67626341195803)) (.fork (leaf 100615985488007) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54893079)) (leaf 123709622493385)) (.fork (.fork (leaf 44535523156041) (leaf 141304358904033)) (leaf 4301323))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 50064736314)) (leaf 16480616639220310139)) (.fork (leaf 1005271995260933923337441165334) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 127008962797667)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4334095) (leaf 1129071441495734758279226654792)) (leaf 55024167))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 625)) (leaf 1148876064014398190837610709072)) (.fork (leaf 112711552868493) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 460154348287)) (leaf 139100905971885)) (.fork (.fork (leaf 136905775554777) (leaf 4588033)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4522453)) (leaf 1188499817268446144018875940960)) (.fork (leaf 68727597867061) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 132506789388489)) (leaf 67627146567723)) (.fork (.fork (leaf 4522451) (leaf 55531042086981)) (leaf 55777923))) (.fork (.fork (.fork (leaf 58384741) (leaf 99509359386645)) (leaf 871577492225609516479488393296)) (.fork (leaf 1223161534459014884902752075886) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 69825498701903)) (leaf 55401045)) (.fork (.fork (leaf 132503030849709) (leaf 124806046703747)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70926621089889)) (leaf 51944013910)) (.fork (leaf 129207986053219) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1025081454921766890906921844766)) (leaf 98416693764227)) (.fork (.fork (leaf 4530727) (leaf 136904835899561)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4407775) (leaf 58219437)) (leaf 91819355463811)) (.fork (leaf 58384761) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 455858856691)) (leaf 457066963705)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1158785629363652716749034913876)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 107212249784323)) (leaf 111610833232003)) (.fork (leaf 4473335) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 47830836387863)) (leaf 4407783)) (.fork (leaf 141304358969569) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 58384737)) (leaf 4260129)) (.fork (leaf 473846227747) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 140204578791547)) (leaf 54532587)) (.fork (.fork (leaf 55614063) (leaf 106115557138605)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 35736342749209)) (leaf 4260161)) (.fork (leaf 4522497) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4555259)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 647) (leaf 931005867666333557036501762104)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 128107668906181)) (leaf 1153833264669796396540917596242)) (.fork (leaf 56908557) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4571565)) (leaf 58186665)) (.fork (.fork (leaf 42334217707533) (leaf 125909316690019)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 58384681) (leaf 140202833862863)) (leaf 66526426882133)) (.fork (leaf 76425118900227) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 39058595863)) (leaf 53331750412361)) (.fork (leaf 139103322218653) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 49796268086) (leaf 46734412161093)) (leaf 74225826193411)) (.fork (leaf 136905372803273) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 131404458745903)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 120407060602907) (leaf 66524279119897)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4506097) (leaf 443375084243)) (leaf 122608365592731)) (.fork (leaf 70927023825015) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456951)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 473711993635)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 649)) (leaf 70926889394241)) (.fork (leaf 4473315) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 132504104607917)) (leaf 40134925950981)) (.fork (.fork (leaf 42686259806) (leaf 1228113899115955198962762645616)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 57285435) (leaf 141303956299993)) (leaf 56892171)) (.fork (leaf 70927023611969) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4473337)) (leaf 1138976170883411369896697167948)) (.fork (leaf 136905775308983) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 56122029) (leaf 4440501)) (leaf 16476099295160590435)) (.fork (leaf 437603017411) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b844bb851d011212e2675cce719ca2c1c2b88a430bda23640628cc714f6098c0448ceb0a3a2bf45e882ba99d71b642b88a430bda031446c8cd0960f339467388d90ae203145808b0719d30aec5e6868899cf1b64672c22719c72b8c5708ce305c21ebc453834b04c629740448ba30a39338e25c8adf12ee2e6c5ce851d14ba1a941a587ae99c3150441e4cdf88ea0e4408c87cd1536183406e89e501e2243a66cc47517b22f4c66c4cdd8616325c1a04cdb924618dc4cc883d19a5336655e80390cd6335e3448afd057533560bf84c30d521504669c3f5186e086a668c689198e2f5c53d851d04c60222667c26500c133365008cc899971a84664c7cb08a1331e6638afd160a0aec5e78a5c998f1a245e68bd505762bfc52e4cc599163244661c46916fa1f7a5bfcb7f170a33062348c890fbd32fe65f8c8b170211a265fcb59061532f64d78cbb954a0dca65cc7410b2d32de1bd8596996b231c2cb4cb38ac2165a658c19f0b2d32be32c8596995b0a442cb4cab8fb2165a654c4630b2d329e2f18596994b084c2cb4ca387e6165a650c03f0b2d327e5368596993b1c1c2cb4c9b84aa165a64cc597084e074264bc59713ea074264ac597059a0742649c597103e0742648c597094a0742647c59712120742646c5970b360742645c59703aa0742644c597076a0742643c59708f6206a642c597018e206a641c597148e206a640c5970dbe206a63fc6030d2531f611e869298f71e2c3494c79882e1a4a63bc0590d2531d6548869298e7206c391859698e3206c1b0859698df206c459859698db206c2a4859698d7255440d4c69843a206a633c04510353196539881a98c71c3c40d4c618686206a62fc8a110353176298881a98b727ec40d4c598d32206a62bc82710353156256881a98a703b440d4c518ed6206a627c81b074e128a626c81b11ee128a625c81b0b0e128a624c81b13c2128a623c81b0d16128a622c81b057a128a621c81b101a128a620c81b092a128a61fc81b01b6128a61ec81b14be128a61dc81b0df6128a61cc81b065e128a61bc81b111e128a61ac59703de039a619c597079a039a618c597002a039a617c597158e039a616c81b10460ec2615c81b09520ec2614c81b01d60ec2613c81b121a0ec2612ca1f0d25308e18d8692984321fc3494c1f8a061a4a60ec1410d25306e4b38692983317d43494c17845e1a4a60ac7810d25304e2068692982301443494c0f87e21a4a606c693007a0b2a605c69314d60b2a604c6930e0a0b2a603c69306760b2a602c693113a0b2a601c6930a520b2a600c69302c20b2a5ffc6930c2a0b2a5fec69304a60b2a5fdc6930f2e0b2a5fcc69300da0b2a5fbc69313e60b2a5fac3b10156206a5f9c3b1145e206a5f8c3b10d8a206a5f7c3b10602206a5f6c53f01cd2fae0be80e697d318d40734be784d2039a5f2c3d101cd2f8e00e80e697c32b2c0734bdf891e039a5eec0e714ae24125edc0e7064e24125ecc0e70a2624125ebc0e712ea24125eac0e70c0a24125e9c0e7047e24125e8c0e7083224125e7c0e700b624125e6c0e7152624125e5c0e710520ec25e4c0e7095e0ec25e3c0e701de0ec25e2c0e712260ec25e1c7550d252f061c78692977f235c3494bbd876215bc0734bbb876206c40734bb9876227040734bb7876219a40734bb581f20ec25d9c91d07612ec62d783b0975f005c1d84bad8762051c0004bab876225bc0004ba9876217ec0004ba7876208d40004ba587621e140004ba3876210440004ba1876201540004b9f87622a2c0004b9d87621c840004b9b87620d7c0004b998e1607425cbc33f03a12e5603981d097270b440e84b9183a22b5c2cb4b8f83a21dc42cb4b8d83a216442cb4b8b83a227a42cb4b8983a20b0c2cb4b8783a2204c2cb4b8583a2126c2cb4b8383a229942cb4b8183a21bfc2cb4b7f83a20ccc2cb4b7d83a2225c2cb4b7b83a222a42514b7983a214ec2514b7783a205ec2514b7583a226542514b73889a0b2a5b8c09905952dbe35982ca96db212c1654b6b8946133c0e84b698946043c0e84b67894624c40e84b658946170c0e84b6393ba128a5b0c2b909452d7e251851b10352d76251815110352d6e251860710352d66251872b10352d5e25187c910352d560e8896912092d4e0e885f712092d460e8823112092d3e55c82ca969b06141654b4b933a0b2a5a4c63d05952d1e13982ca968b1ef41654b4388920b2a5a0ca1105952cfe35782ca967b0bc41654b3b90860b2a59cc2cb00de1a4a59bc2cb13ee1a4a59ac69505952cce16584a70d252cc6165859d0d252cbe16581d70d252cb616583b70d252cae16580090d252ca6165858d0d252c9e16580df0d252c9623b82ca964715ec4824b218376241258fc9d312092c7633e8904963712244824b1981a6241258bca5512092c56377890496272a344824b11920a025c0734b0f920a284c0734b0d8d622412585c9050216039a584c9050b82039a583c90507b6039a582c905004e039a581c905155a039a580c9050702039a57fc9051196039a57ec9050aca039a57dc9050a2e000257cc2cb068e1a4a57bc16f05952bd64c682ca95e718941654af184be0b2a577c7a505952bb621882ca95d71cf40004ae986ea0002573c8c500012b9600085df07612b8e000842507612b86000806b07612b7e00089f10761) (ReplayFast.packedGroup 6 0x35a452984870bc22b7460786570b29399660a8bc11856309c4f18e2f12c5398e4308a449cc32d9c5b28dc906621bf4021886b1cbf211c07e4e5d904a363472dc18f11e1394e7298e209cb3095c2788e5785ba1fca72acd9917022d9c5b2886b169a03f46f1892f129a394e6d080b49ca336bc5b48b67112a22ec4358257169a13c43f98b1b1349393e6b08d991b9226a41438195008601dc43588811336392a726c13f0a02182a725c1f51242294c3c9854e9c9312845b48b6515d618ca723c1691b5214b2722cc151b920afa721ce050d9e24d41c48dd3010a10e40b48e3d0f3939063b68e3f87ae116271ecb6916ca38ee0068af50f6938e649d86089c6f30546de81f51aee35f471ac8f10aba303a706c5451c1938ce4e883ba9c6330ac6138c7f0a4638ac43c4e2f948a38b64308ad29c570a8c6778e298af21692713cdaf1b320e9400680770bd61e747118523199231fc52284790fde20c452982af13a22b4c26084e513c607d41bb8d7d181d389643e86f69c4730ac613879d18fe08a2710cd991bc6211c4a68c7710d5387e5b58b6515f22f0c5df8b3512b61bdc59f8e1d9062332270dc861042d38666168c271b3205a46b280850e1207d42f283ab0201385e6e4824d1c2b1fcc12b4e138f2625e452989d112420eec0fa8d770d0d38463788e0f87560042706c6871c170f04280800a9c132b741d58acc9c0f2eac5718a5c9c0b37fc2178e03808e1e8c1fc82d517422e9c5d68ced038a098c68084d90f9a2a6c30680dd13ca03c44874cf995fa2bfc3448a5d0eae33e2700ca430bd937fe6fd84570e620924530868f0b4e243a6fec119072233943f585710eae17b426c8689038a2c145cf8a5d19da339e53d82629bf7175c6fd893f0366339a6fdcd01038a098c6fccb9f174a33b266eccdd1bf2206c11d84a29bf337e42cb850f03a137e625186b503a1337666e8df909460bd40e84df98b2e221c0e84cdd903617fc2514ded9bda337465f847d045a37b46f98de71bed33765ac8b8d19b937de10f80bb11a224d43e28a95111227645ab8b81171a0d0464784690caa138c55f8a490816336c2bf86f508361914269874b0fc604bc16a8c3d188a37d61fa821b1332040a6f9cb87171a1f7c64a8340997f1d6c2718b59170e342c18183ef197e0c2c32a8c911bdd37c6234830b19760c0c1f74def9bce1f7a6f6c21f0176234449a87c5152a29642bf8b5719aa0e7c248841b0c8a134c3a587e3025e0b5461e8c4519fd37ae271865508d137a657f8afd17b22f6c5ee868914ba33b4487826314f617b4521875702320bec3e681c515362eb430682d501ba179c4f287a301e1379e552873a997732ec0cd4cbd997a02b26f2c8d919cd33960628ce499c725846714cc984fe33226f1c0a51445378635d82f89bbf214426a4ddd822a24e26edc5d1040d37661f380329baf2adc3a84dd5871a23526e9c56d035937464df86649b9f0a7c3f34dcd88e203026e5ca3d0da5372618988749b8f13d409a4dc587f601226e1ca790e2537061a488a29b7f14d40b84dbd931e189a6ddc2610f5136e621a80829b6f03d448c4db58b5607b26d9cac50ec136c61cb88de9b5f273433a4dad85521ff26d5c573199936a60da8ccc9b4f272c6664da58cde33326d1c2a5199936863fa8ccc9b3f1cb430f4d9d8e5a1e6a6cdc72d08553666666844f0d25365e66680a30d2530966128ccc9b2b17346664d93840633326c8c3e31999363e0178ccc9b1b2acc6664d8b8e9a33326c4c38b1999361e4698ccc9b0b15ac6664d83835633326c0c2db199935fe666882d199535f666680f3199535ee66685a9199535e666681e9199535de66683c7199535d66668013199535ce6668ac3199535c6666875d199535be6668395199535b66668575199535ae66687d30d2535a6666845d0d25359e396807a9acb27f46664d638d3633326b0c2d91999357e3968aba9abb1cb428583b09ab71df46654d598806332a6abca7d1995355638c8cca9aa70d3c6654d51999600d41654b4f969e332a6a7cccb0ea60b2a6a6ca3f1995352e36a8cca9a9321dc6654d4789ee332a6a2c1371995350e4ae8cca9a83088c6654d3f87fa332a69ecccd0ec6332a69dcccd0732332a69cc8e1199534de6658577199934d666589cf199934ce6658677199934c666582ab199934be66587ff199934b66668485199534ae66580cf199934a66658a511999349e66586e91999349666585071999348e6658a871999348666582a10595347e66587ed05952c965928cca9a3b332c15b8ccc9a37124c6654d1981b2332a68bca5b199534561958cca9a27222c6654d118d9e15a42e487c504f624d40b488d112da11bc03b4d0f99be04ea686cbef17e6303a685ccbb154a0a3439d819b17022e1c6604d09999a0f8c47c86b91a0f0044682c3ab0a95333e4238ccb169e2d2c6674d03931e33346658b4f16d62d9461286270386276c3a68b37183e0e8c37b8b2515de2cd2680cce719ca15c446c8a43018a17b453d8cc699ff0fd4670821a99f7248c4cc821a99fb33945858b09160633f45848b0319ea0aec5e68bd119f61a2267eca5d179e2f5415d86890eae031267dcced0eae098c67cca4319ef17b453d4cf599ca0e4406287eb0eae17b43448a7b17ae33ce1318cec99e320e44354cef939a19d415f4ced95be)) (q (ReplayFast.packedGroup 6 0x2d3c5778e8d9a3e2cd2745c9010bc221843ba4e89999220c459f8daf09421e545b48b65044226a45788267149a0aec5e6868902623a1e41b89a49d0b35847344e839b222402740cbf117de34ec6a4859503fa02d273fc6bf182a366464489e30eda2b4c1e0832314a60abc0c081f30bc2182c6868ca7193e31dc1b48bf317e22d9c5ae8bed02720f3c31c4e7d9b3231fc5e083311a1a278c71685e09cf7389c1d14e7996d22d9463f8c770f3a21ac57b8a4d0c9e099a71cc4a116d22d9457a800d0c66385e6e48cee9cef243c49a88d101762eb416a85e70f4603c44f280dd0c1a2a6c3e6811907222e7c5d28ced04c62ea466f8ae314ba29ec2f687eb057637fc12e8e050d9e0e244128e2b177e2f346fd890f126a234405d8bad05aa179c3d180f113ca03743068a9b050a0e8c6ff825d104a353c3e6811919be366470286cf0ad2044c1c48b8116d22d9c2f684fb14861d5c344893b1cee31fc6538c9f18ee1e744358e310086385c6a78b6b16ca34ac57a8b349c2f09143048109162e247c58d80b510160c846b08e171c9539de5df8d4f17e22fbc6cc8d0d0bc2048452982af0eea13043658e77177e353c6cc82df03ea35fc6b0894d1016378c6a3891f0f2139de02182e30c12107469d8d49108e165405a81fd10d538c66a782e3108e1072715cd4f07222e7c5d28ced04c62ea46cc8d451cde2be45718a5d14f617b427d8a430fd61d5c15d8bcd0d1224ec12286090ef2247c021880b05be35840fa8af509821e741578c7f02423432663c3910e2a0ffc2f68a430fd61d5c6634e2796ce2d946f181830c7633c443580b301692cce6de8c151cb538ee60a8831121e234405d8bad05aa179c3d180f113ca03743068a9b1bf60a146ff825d1b322cf45a08b3b104a21ac1d181831b161a1c5f88bef159a121c56e89009c8f37fc46880bb175a0b542f3825d104a362c5f88bef0d0e2b342438add1201391632989009c6f31fc67584b915be25dc2b88ce51206366415d8bc3087239a46b08e371b5e38ba71bc6f7182a215471b89e3104a2cf47304e4f8dfa072270ccbbf1c47305442a88f89c9b2efc6cc8d611cd207d46e980851c7a05a2721c95b199139562a28183008626a472a4e699b322f0c21c81f49c5f15c45218ce31c4b38944054e6b97422e9c6764e678b0a01da70fc623121e20ac2c5849702ae018c32682fb072211d409d87c51c0a1b3c49a838911a211bc05d8d0109b21f344d38a9b0c1a03744f280f10f46262c2f382d517422e9c5d58ced1c0e0ffc53d81770bda13ec52187eb0eae387c67c8e671cd636643e28e05126a23442378e2f166e2d145a68b49074621ac4128d690306063c6c58583159a121c56e86e31cd138be57b8b4f0a4e2dac5b28d1f166939ae29387c5126a2344702846f0d9e0e24733861309421bdc6158c271c0a1b3c2b485c904f62bdc5a78d9917022dac5b48b651a3e345c5758b35166e39ac57b8b4f161e36645b48b6518fe2f0471782370a7a372415f8ad30782294c1578a45001621e465084b5008609940458825101636343434e6b92b61ed43198cc91ba629343fd8dc91062010c0b48b3d16821afc6d4882510d61a342a28c771cd6169270fc903103212843ca8d991c0a1b3c2b485c904f61f1408989350712234423782bb179a1a2470f8d611c8639345e18e2318fe2f0c6b08c2b184e36645b48b6716ca38645e18d611b322bc472781f518fe30ac6138b6916ce130441d82af13a211e451988791ca2010c72a836b1cb1386637b81f509820abc23c88791b920cc42918733008601dc12b82dd139209642978af50b0a14f42828169030e3862711ce2308f20abc26081f49c9b1f1470286cf0ad2172413d84a11c86044c49a838911a211bc3ce8e4d126a3814367838915ea1e72726ce4d0f8a24d470286cf07121e746b08c2d184e36642b485c904f62da45b28daf177e07d4490810114a6121c56985e51c8a18cc13382d71c8d393637b8e491b9226a41438195023a010c03b886b04ae220463b8c1713361a0453f8e4d0a9d387e2508b6916ca202c70f8dd3010a10e40b48e3b0f39387e68f84a114d2149c6cc8e1f185a309c6e68d651b5214b42f2848702022ccc5df887d0ded2cce6cc81f49c3f05a470f84a11b322da45b28b331a9e20947138bbf10fa1bda713ce25183e389c52580cb074601dc6c58e2b1c621ed431985051b92010c7068cee9c571e7471185231c55387e70f8e77165e2bd457685eb0f3a388c37b8cc918fe291423c87ef1062294c15789d10ed213042728e37104a247c6a38e389cef347c70f8b6b16ca2cd473b8b3714962bac06583a300ee38c459b8d9916d22d944ad879d0f6a18cc66485051b9220c40218b3d104a33bc6c58e0c9cef21f437b4e7593a20792739cd1315ee2d3c5878a4d011608da738cb6916ca1ed425582669cdf2dac5b28b2516762cd2736cbc118fe12d419888789cd725342bc80ae9c5f2f046e98a4d00860cc415f8e2f10f139a616385c500ed39961d58adc9ccf2d3c48185271b322dac5b285eb0f3a332463f88311cce2bbc59f8d1f1669399e2f58cc910621bdc35f8e67168221ac37e8e649ccf17ac66486f70d7e30545e0883116ce2d947328dc90662148c37e8e61008601dc435882501fa12fc0c78de3125e37642338d03016a0e8c3b48acd1b1e) (ReplayFast.packedGroup 6 0x3584710880b1a8e018271dccc9152a1f1449a88d101762eb416a85e70f462e7c5d28ced04c62ea448780f113ca03743068a9b0f9a046448184a10a4e184c70286cf0ad2172413d838916d62d944188c151c7639dc5a78cf90d7e389c5d48b9f174a33b4131890f11a202ec5d682d50bce1e8c07889e501ba183454d87cd023233e435f8c151bf60a146ff825d1b32381436783891cf234d45e08d0d0bc2294c56987691c8e36f40c78b3313b6362c73d4e479782209473089e29a6b38143678389169e2c3c48788d101762eb416a85e70f4603c44f280dd0c1a2a6c6fd82851bfe09746cc8b6b16d22d943ce8af7149a2cd473782671a6a0e8c327823710d6099472381831049389e0218e7d0f3a2bdc68f8b349cef24d471d8c151062243c46880bb175a0b542f387a301e2279406e860d15361f3408c8b9f174a33b41318ba915c6297453d85ed07221fac6fd828508ae1cc41248a610396240c40c8a690a4e057c6cc8e050d9e0e2423782bb177e39dc71387690016294c15789210bc20f046868c7f0f3a329c0fa8d651c7205a2713cd991c4e36f460a8ba9174a36646c58e5b1b1636dc6de8bf117de36645b38b65177e1a1c6f18c9f030633c46868dd9129639942ca4e5b8576396c6fe4e278746389c70c8d8f1b0602d40ef89c31a762c9460a8ba9174a36641258dd901661f74435807718ee12641a8822b0be621ec1918a5313a220242f081e51a1a2efc5ef86bf0d1938666de8c150d0d38de0e28e1f1c6e30f416a85e70f46097407889e501ba183454d87cd050a13642b88b0719d6379452184b919c62b7c4bb8b9b0a3a1a943168e191a3e149c5b58b6515da2c045768daf1a3e15c46728de51b4e31ec2938d9917022dac5b28dbd1d4a369c63d8b571d413a964ad879d19923a244188043167e304c2a28b35169e0aec16f894d1c5e139c6c68ea4960320946a78ea69c331bdc70c8b01038a243c46880bb187a0b542f387a301e2279406e860d15361f3426c857119ca307c67584b915be25dc68f8a4319c637ec1428da718f635ac70286cf071211bc5b58b6916ca2d5c75f876900160eec52982af13a21e7c1e088551d6e1e747118af50d1a2efc6e482bb0c662d3c7598b34960320c47218bc1183e36f45ce8b9b1b4e31ec5ab8831199221542f58eb113a20eec4c48a331602369c63d8d6b1b322e045b38b6516ae372421e86fd0c6201e4435894d1bb2378c1724b0196021db4569832314a620244908e4d1d6a202a580cc1f0391386637b8ceb09722b7c4bb8da718f635ac4128ea9166e2cf45a18b4b10620e8c4358cc910aa194c1c28eae9c6f149c48787c5126a3814367838911a202ec6ff8dfb19ba2dac5b28b5d1c3e098c73582d50bce1e8c12e80f113ca03743068a9b0f9a0a1426c8ceb160e12e456f8d1f1c6e243c3e2893511a202ec1318e6b05aa179c3d180f113ca03743068a9b0f9a13642b88ce5160e37ec1428dff04ba33745ae8e19121e098c73582d50bce1e8c07889e501ba183454d87cd09b237946fd828515fa1a2457b8b4f1602098c2938d991bfe33745b58b6516ba2f5c676851d173e2e843528c5105aa347c3168ad10bce2cd4191825d166e1db41d08eb9166e2bdc5a788311cde2cf41d18825031e362c4784eb99992256c75c8b45169a2d241d1886b104a060c0c78d8b0b053ae637b84d7178223e270cc2bb17a233b428e8b9f0d4a31443168ad106461db41d683a10246386457a8d1f0a4e2dac5b28eb9166e2cd46a78c1310493ae66d78af51a3e240c2938d9916d62d9475c8b4516920e8c4128d690ca6362c4804eb9966a353c4128e2f1b1a1a1c64f8ca11ca9386670c86f69c6f25dc2f5879d17362e7c664851d18a220c43528ad10c5a0c8c3b685b5075a08441d08e37169e2bcc59a8e6f166e2cf41d188251ad2362c7224ebf983e36f46cc8b6716ca3afc6de8d1f1b322dac5b28b4f15e62cd47378b411d713afe15d8bbf1d763af43438de30306389c678886b0746376407e82c71b920ecc73a82be9d7b362c6c683a31496202a75dcdbd1b322d0459d8eb9874621ac6c581830d0d3ade5e08c1f03ca23e2726cd991cba1a245ef8afd1c993ad66b580cb149601dc1d18697005601e2759cd6b1b7e161403c80770056233c1d18b4710d53ac65e08c1f03ca23e2757c95b039a3ab65e086fd1d570ecc73a81c89d5320946a78d1f0ae233946f28a690a4e36645c08b6b16ca2cd45798af5057617ac3ce8bcd08723324344883112763aa427386cb1466294c15789d115a61da4090883b1c6d3aa64a68de3083a09141718d49008609c405a4ea796922cd2752ca530ed21a1a751ce6512c93a866b583190dc60e8c03b8c191b1600ac34b82c700f21dd4430879e9d3f2bc42508b6916ca2bac3194e9d87ae0eb274dc3bb02aa25e274cc92110c21da274bc4b518fe36646de85451d2b1a1c749cd7912993a466ee899b0d0229fa747ccc910622cfc5cf8ba519da098c5d48ae314ba29ec2f68a430eae0e443f58a690a4e1e546cc8e890f3a31fc7478dc914561cdc45e825710d601dc60b86811d222fc45f78527169e2bbc73783a30b8a013c4b2848715ba0732748c2bb178634342f08a530be629fc02781830b8a209471583a29d1f20c459f8b6b16ca3a3c4188b3f1b5e2f343448131106e2b9c4d24e8f8576))) (q (q (ReplayFast.packedGroup 6 0x24d470286cf07122da45b28e0d1b7a366460986e30dee215475b89d107763aea706c79d15ea161406586e30c66202c37b8c131b92116c6c688550d1a38340214e8d80ee3a346d78aed167e2cd475e8b4f1c5e38ec15d8d611b661da45668a53090e24842a58e690d72256c3ce88811d12010a71dce3b16ce2d946f185450306010c435873701f938ee0e186c90d0d3a3637b8e8d10aa002c15783c1183e38ec57c88f89c77307c566800b090e0abc56e83c11c7623e47378bbf169e0aea746cc1f1b7a366475d4eb1988e071448787c5126a234405d8c4505aa179c3d180f113ca03743068a9b0f9a136467584b915be25dc2b88a4319c633946f28dfb050a37fc12e89030942184c70286cf0ad2172413d846f1062332460985eb12b62bd4758887d10163a347268d8d1b7a366472a8c9d063238ec56e8487159a1a1a72acc7f1b322e0418c8e3b0eea294c2738e551299393637180769d63304c6de8b9d17361bdc42a8bc11d6223e44e8876d15a60ecc1dd832314a620244908e4d1016032c03b8a4b1c7539864128ea70dee398459b8b3d16862d2c41883a310d6332455188551ad20a5c7574e618a4e33ac4128ea70dee353c25c8adf12ee347c2b88ce5120636645b58b65166a2be45798af505761e7463f84391cc23aa442a8c151afe07d44f18e2d12413a9e6a78d1f16d62d945768ea69d773aec75f8ebd1ad239ec3434e8d9ba610e425a82bb00862d3c68b87b1046d3a3e6e682d312da358c0b24e3b874635a46c581a7058d38de48184a10a4e243c70286cf0ad2172404f805d152a09ec3e289350712234423780bb1bfe37ec71b8527121e2a543e2893511a202ec6ff8dfb16d62d945cf8ba517522eb45f78bf119da0b5413185e70f46097407889e501ba183454d87cd050a04641c88ae314ba29ec2f687eb1c763a3c2f5895b15e23a342938b6b16ca353c5a48d1f16693a364128e8d18fe36645e18bf117de0c6460983a31a1a362c7454e8d85762d3c67c8e8d1b322cdc5a28b4d074621ac0c78d8b0306160c566848715ba2402747cdaf121e2a543e2893511a202ec5d682d50bce1e8c07889e501ba183454d87cd02322e9466f8dfb050a37fc12e8bf117de149c6cc8e050d9e15a4089838908de2e0466488311d1e010c74f8a950f8a24d44688e0508de1b3c1c48569022637fc05d8bad05aa179c12e87a319be37ec48780f113ca03743068a9b050a1f3408c8e8f199220c4534852700862cfc5cf8ba519da2a543e2893511a202ec5d682d50bce1e8c66f890f01e2279406e860d15361f3408c839104c62ea45718a5d14f617b43f58dfb050a37fc12e8e050d9e0e245b58b651d2612d45cf8ba519da098c5d48ae314ba29ec2f68a430eae13ec6cc8b0f179a2f0c3448e970b6212ec40588251ac23634609854503ea3a643434e97973e2e94676826317522b8c52e8a7b0bda290c3ab8bcd0d122cfc74b8c1118260e8c4128d4f127635143044e97973e2e94676826317522b8c52e8a7b0bda290c3ab8bcd0d122f0c5878c7f167e2fc45f78d99170234342f0812114a60abc3ba87690d963a5c4128e911c562092748cd4f12760e8c3048d3b12013a4e15d8b4f15de347c59a4e9f8f3a2bc474f8dc9050e065408e807710d6095c63b8e9318ee2e946cc8dbd1826151474885f3027e294c15783eb0bc2139c0058d0d1abe2f9474a4e93982e266c74888250be625946a78a53090e39bc1f585e109ce2b741d18d0d0b8a357c5f28e930b2938ee5cf8ba519da2a543e2893511a202ec5d682d50bce1e8c66f813b121e03c44f280dd0c1a2a6c3e68119198e05dc37b8e3b1bfe2a543e2893511a202ec5d682d50bce097448189ef103229a470286cf0ad2172413d8b6716ca17ac4ad8e2112b62f0463f85eb121e2a543e2893511a202ec5d682d50bce1e8c07889e501ba183454d87cd02320e445cf8ba519da098c5d48ae314ba29ec2f687eb1bfe09746cc8e050d9e15a40898b8116ce2d946eb84b50662305473f8d0d19f2048415d82af09821b2c73e8e69014e35fc12b894d1bc615144cd882510d62d2c4a280fc9c43010c7108e85166e307c611882510d6193c72f4e8580862f0463f890f126a234405d8bad05aa179c3d180f113ca03743068a9b0f9a04645cf8ba519da098c5d48cdf15c6297453d85ed14861d5c1c887eb09f637ec1428bf117de27bc16482511b322e0468685e10242294c157877509821b2c74285270c262d3c57b8e731cde202c74183a29d0b0aec5e686891d0a202c73480fb087231fc6cc8d7f1a3a35944a681691bc6141408283e50e9e2c7456483051a5e2b62710c043178231fc6cc8c151a1a17845298ad31c421afc47c4e2198fe36645e08dfb121e1f1449a88d101762eb416a85e70f4603c44f280dd182a343409082af0d9613041088323030220243068a9b0f9a04645cf8ba519da098c5d48cdf15c6297453d85ed14861d5c27d82851bfe097470286cf0ad2172413d8113170233e43448bdf0872388460a8bf317e22da45b38dbb16462c7c13680a704ae176c3f94e219c4207d46bf8d651ac225340b4880b1bc6060c282810501f621ac327874e9c4310e463f8d991782343409082af0d9617845298775104a353c1718e210996394a710ce210f222d0c5a583a31d0221aa710c4390d9613047348d4f1afe) (ReplayFast.packedGroup 6 0x2dac78b8efa9e370eac3784f1983ee1edc135810319a52dfe2ad845f0caa230c5bf4ef1842e01dc5298a9d1de13c5e5a78b0f16e619cc59a82370c321ecc2864efb96d62d3c58782010b962b9c68f8efb1a1a1434147861916ca2cd277dcb6b169e2c3c5818201126e172c3718ae915d62b9c68f8b5716ca2da45c38cdd166a0c2c30c89850a4e0a3c4d8855b0a1a101411b86331ba63bec66d840b1e2a292277dc0bb11a224d43e28a95111227640fb857f11da1bd452c804308360d0432289a31866323c64a84d302d23bec76d84690fbe1d2c10b88c30536294c3ea8077064a2524169897d07262a3c18b8c611e213c5655f8f1389c6330622f865511863302788ca8304d6086a729cd6b1ca53c3e7648f009abf2edc6af4f0d8fee21aa785c0fd10d53bce17b886f005a198a782c2fb0ead3c262f38f090f462fc476481c49e1337ec2f387a3122a162c24b815700c619346f48f0918220e8c1428a9b0c1a03744f280f1121d3c263d18cdf15c63c247824eb39d66160a784c7a31e123a747804edf8e963b7a780cdfb1d5e338c780880a9e131e8c7848b9b173a3bca784ce2b038a2e945d48ef29e0f33e46794efb8176234449a87c5152a22242bf88ed0dea010c20d864513463b6c2698169042e1d2c529829b064a01dc1698efa9e0b07145cf8ba5175233b452e8ef304c60c8c53d83ad09f6202c7468e83074537a65ed8de89d1b37ec1428a9b0c1a3a3406e4de99d4237a45cf81c49d633ac44f24ef39cf2389c3d18b0f10120604136890f17be169c078836704ba072c77981de9dd73bdc44a815b008601dc00f829b09223baa781cd9912993c067418eb707453a0e6b48e829dff0f5c1794efd85f6055c031864c9df725f411c4ef982ae018c4d34ccb9b72332a666ca5915293b866168c29184e2eac36785690b92027c3938b030afe3b847508341065229644768a9500861f1413d893502d2234476b846f042e01dc529897d1de13b862bf86f508361914269874b185a30a461380bb1db60a6c468821700ee24d452987c5064a2a5411c888912fa3b82665c4370f56332c0a18ccc9def0ba477accbf02fd3bce5a78b0f1b762f7c0c788251a7e1822778c32504713b6e05d88d11db624d2777c74b0fc53bb623a839105f63b4e769864c9dc702ec46889350f8a2a5452c839f0ece1244021841b0c8a268c26981690e963b8a775c74b1dd3106c773c64509a53b96468857f126a1bd43e2841b152a19144d1888909a605a4476874b00863b8e14d840f00ed33ee67d8ee191da010a76fc29b00ed32f61f78cbd01693b764e8887a9db719144d184d302d21d2c76b829b05a601da76cc5790e493b5e5378d7f0e113b56521857109b2269c769c063121e055c768c82b0b16125a767cafd17b21a244878de5105613642c589a71d9b125c0ab80629d970f5c0c04ec99bf638ac32983a31c1b38341424ec7979630b46198c8503b13b1608189d89d872bf45ec8689121e379407884d91d83279475cc7cd01ba183454d4eb5907a15fa65fc22d197e11f2759c1811c470f5c1d04ea195fa2f643448e77121d394e03c8a8f1ca61e7a752c40b197e1fda580cc3d187e0b540e285e70f4638aa70ccc6f079d33c673c85a7121d396e20589989c73377425f4e4792b617ac5a78b0f12e21e6411b8a09166934d603e83c31cf31a3c713ca6104921cc422b8dfa9cef379426c87cd1536183406e89e501e21e8c10f85e70c4620ac2c5849702ae018c32682fb0eae290c2f68ae314ba29ec1318e6b05a93a062bc81d29ca721841924e3592b633244188dbd184a08344a58acd1abe38d258fc41d104939ce59b8b4b168621ac73083a29cbf0eac4b24e218a0204fa756cb3d16962d0c418886b0746332414b8d6912b63ab47104e4f9782393a742ce630be539f65a08b3b10d60a5c1d14e7f9ad20732710c1cd07452f9613e8e95921e077c41588fa9c572b7c4bb84b919d613643e68a9b0c1a03744f280f1121d3a465c784289d2f35ac61f8c3d07421da41918a53110617846ae8bb71776303a67acce519ea1d5c52e8bd50d113a4e027886a9d3f0e8c32985949d17309466e8b5d075a2b7419184870c2e2b3464d854d11e134365a78d17149a08da73dcce714b93afe5e08af516d22d946e486310662148c02180770b0a14f42828a4d02d20aec6b281f49c5b2f0460f88f89d532da45b286330f393abe521857109b239563e6890f153603c430689e501b939366de8c2515a60f0452982af0bc2002c71a4e6995c22b7c48780f113ca03743068a9b0f9a13646758d01097218b44bb86a51c772e6c28e4ebb8bda1fac15d4eb7850a383654d860d01ba3a364f28eb181e2243a730c8550ca62f046b583850dfa3aac0e64e0f9c1e2b72583ce050d9e15a42e4809f00ba2a543e289350712234405d8dff1bf62d6466e830b1a162e1c5c08cbf08fa08b46f68a490fee2afc27186c708be19542348c890fbe243c46185271c6e311462382d5038a179c70f87a304ba03c44f280dd0c1a2a6c3e6828509b22c1c67584b915be25dc5cd851d0d4a18b47308c47038a243c3e2893511a202ec62282d50bce1e8c07889e501ba183454d87cd09b233ac25c8adf12ee347c2b88a4319c633946f28dfb050a240c25085271b323814367838908de2dac5b28dbd1d623a346de8d990f8a)) (q (ReplayFast.packedGroup 6 0x276479586e31b5e2bcc68b8b4f161e347c5ab8b5916ba2da45c08b8719ba391c78c830b100a1e6430c8527150628c41478cc1152e143427189a5046e2afc6e4811d0152374c52480c910d6102c66d857f14b22a543e2893511a20e24237879d00ee335463c85c50d2e3a4c2468c509eaf220450c4f6197023d8471b831910fa1b8c5798d17169e2c3c68f8b5716b22e1c66e8e470616330430c84e3051e2afc2868a49046e102c66d8cf1085e380c5818f09068215fc52c8a950f8a1b3c2b4811304ae2c3c7ab864b17bd3d5e5818f09068215fc52c8a950f8a07147ab8c27185230b47a94f57838a0b542f387a31ead3d4e678842f1c061b3c2b48b031e120d042bf8a59152a1f140898257126a374c7a98a4d1de13d865798b4f1a3e149c7234f5f8f8a044a797c21f1316097471585e717420b52778c7fb1e5e3bc27aeccdb0afd3b3e491857e9c6f2c0c7848341043e21f418c8b0f15c62e7c5d28ba9175a2fbc5f88c471896313c7508ced14ba0b5421782630bce380c53d87a304ba1b3c66f856909f61724746880b013e0e8c6c887271822240419483ad15ba276419184871012185c5668b5716b22e045c38d0b19fe37d4185857f11da102c7528a5914922afc27186c71982149c71b8bdf19363a9c02f8f5510493d6e0c78bde9c3b17ac70e4f2b90fa0c643718aeb15e6345c5a78b0f1606347c6d685cb126e080479585eb199220c4438886316ae2d645b28b81170e337459a830b0c322614293828f1362156c660850d080a138c11b8abf1492102c66d857f0dea106c32284d30e963d6c05d829b11a22ac403b8935109e3aa43e28257152a154c4448a5913b20d046fb8df50c463b3c0e24f5b96ae336c2bf8dd31c0a1b3c2b485c9013e1c9c5818f0906820ca452c89d9152a37d43e28f5b03893d5e70683a318223c3c1d68323101220d47158ec919e210bc70186cf0ad224d408988d104ae11bc7ab80769eb733c42178e030d9e15a449a811304ae3d4e678842f1c061b3c468838908de1e747a980769eab30947aa4f5998de31cc31c4f57973a2e6c79d880b1e122c3c56f8127096e14cc5ef4f559b7a23c27a9ce0d07463cec4058d910bd633246088d691062154c7a98c27185230ac66a86db148a0c8c52984590eea136c49289009ea738341d18c111e76202c7848b0f15be0b542f387a31d9238ac7878b9b173a049c1d68323106a202425b853317bd3cf60328f3c9ca71a5c7294f519b9a2b627a7c57903b93cf66088d690d02171479e804e9e9b377c3e84f4b8c8a213c12b4f49950a153a74dce9b0d0d3d1e487882b0b1532ee05a846919761b1a729cda30e92394a74ec7a71b013b3e4878afd17b21a2461a8c3117ba2f6c767882b0746162c608849702ae018c32682fb19f21d5c1318a4319da338c0938653101621647418e9d08b13d1618380569da3018c09781570c463b427a1c4e30fbe3d06461845e998b156c14683030eb60fbc271830b08be19544618cc499ab13fc606813c96f337345bc4e798b4e39e2713c1cb1c4d3bde77b801e9bf70a146fd4cbf997e335277acef50d513cfe65f85409bdb32fc6f64f3d9d460b1a79dc21f0c463bb45718ce309f63abc3d185e705aa2eac73d8e6a9beb30fc6238df49983156c6604f239e462522673ca49157e0c2a706c21f0c46383476a87a30bda179c16a8e6b19ce381a77dcefb151d3ce616a8f378bce1e8a79ac3ab0bc93cce6c88c190d72240478ac8b51e2f14040014ea19cf2169c4874f09843e188c7698de89e43323c6f98f2108d1391e5b28b6b16693c964a880569df7122c74089ec9e4f2afc5244f2b969e24dc2e58aeb15ce347c5b58f2b1e4e3bec2e5820116d621f418c86e31b5a2d6468f8ae715d22d3c5878f251606088432384b31a3e2b9c5748e471462147c78481c51d420d04678842f1e2e2d3c7978a9514b215fc5ab8b65170e337466d8b350616102c2938a490ab63c5267fccbf187e311c67f4f3191a211ba796cccd1e5f087c3118eed15c63cbc2f383f90f4634447964f2f85aa2e845d58e6b1c56297413187a314f6011c27d8d1110153cb67578ce310153a865ed8ea09e132eb45f98f0905a93cae5b28b69166a18cc794c98514421012772cee501753c9e77d85cb04022dac3718b591a3e2b9c5748b4f161e3c9465f80bb11a224d43e28a951112276468f8ae715d23c5c5a78b0f16062d5c5b28b8719ba335478c8b3506162a0c30c8527062e0a3c1c9850d129234347718341191e325479184689e4b1fec11b850d051e18645b28b349e471f7c790c8c30fa93bee68f8ae715d2172c1008b6b169e2c3c77d87fb046e1434147861916ca2cd25bccb7516f2001275bc0d51e3f05541d94efb96ca3bea778c6cf0ad2172404f8727065215fc4768a5900862a543e2827b126a044c0b488d104ae3b5c2378ef099c3372c7634e0d9c1a37ea77dccbf1df62dac5a78b0f040224dc2e5887d06321b8c6d68ae915d62b9c68f8b350f3218644c28a31051e26c428f850d080a08dc6868dd316ae2da470286330442191c2598ce115fa3c242f38bf317ee1e8c0e2890f1d923abc78f8eb71bf53c7e7158f0119c60e8c5ce80031016364473b82af0d1222d42998a1899c30b545d68c3d188a07141fa821b19c23b8278ec4b30c8e088277dcb591a3e2b9c57485cb0402) (ReplayFast.packedGroup 6 0x242721c8311c85330663c8b009ec32c945a78af71cde391c4188b37168a2d0c5a38cc900be1bdc412886b12b631e404a82b30dfa3d846814cd396ae334a66ccf090176234449a87c5152a2bcc5a78b031a3e336450e8cc11d37149c7234eeb9316209266dc28d0d8d3b8e0d388c113d933466128687029e23c276acc27185208e278cc32315a2314266cccd9038a3c2405d88d1126a1f1454a887d06322c0c78c880b1982149c7538ce31d5e37b4311898b121e3b544128cd1074532fe6d8886c9bef06445144d0d982636f46128acd12ca160c41f8a7e99a335a46098dbd184a338c5218afd15c22b7c776882b09f6162c24b815700c6193417d83910eae1fac3448cd1031e12e44788977159a194c73289009e3333640e28f090176234449a87c5152a22244ec887d06321b8c5798d17169e2c3c5818d1f16ae2d645c08b8719ba3c641858a831982184c29382371d4e391c6e98b37167e2d344188cc90bd6256c68687fb1bee2cfc4188cc912b62d3459b8cbf073e02ec46889350f8a2a5452c84911dc615fc3b3841b19b6010c32289a31d4a134c0b4886b1bda1d2c775829b1d3601dc78782d319e137de1a08c8f192a3b0c23487df1bce19546fb84e313162afc4128a490192102c4358cdb11da3b9402188951d3533065ac8cdd061622244ec8b571e322a0c18b839312922e1c5c08cc109c62afc524840b19b615fc52c8f2106813cb61d588fe9cbf397c47f4f0f966e2d24412898b1e1d3b861eb83529e93304c0c78f549d3736f46128a851d363d22580cdbd184a153404a82b30b063d8653f8e039c42002a746c4d91bca1a227adc2791ea734145664cf192da358c1d6877500060ecc1918a53055e27440748217116a035476b809d0472372c0d08ec69da300ac34b8a8e9e4b069c7924df598322f545eb818f1eaa0e845668323090e220c56e8d5d0ca63a0a7a2c1a71e89336678480bb11a224d43e28a9515c62ea452e8ba5173e33b41318a7b175a0b5443e8cd91bea3c2405d88d1126a1f1454a8ba9174a2e7c6768263175a0b5418c8d9107463b4467f857e99b3202c27d8cd919fe15fa77cc4971df20e8a6facba9174a2e7c6768263175a0b5478480bb11a224d43e28a95063237d41d18ed119fe15fa749c3d7017d3b4658186f514b2106c1a0864517b2134c67c890f0e9604643f18ed1134d37d66088ae3175229745d28b9f19da098c53d8bad05aa2fc45f78f090176234449a87c5152a21f418c89011bea202c27d8cd919fe15fa66ccb030dea296420d83410c8a3364269890f10ae1d2c32687e31da137d667f8df49d43358c4b686b89c6f0fbc14683029beb2b74243824716063c2405d88d1126a1f1454a8df50942184c5d28b9f19da098c5d682d517de2ea4444887d0dc62bac6d78af3161e15fc47686f514b2106c1a0864517b230bc61884d319f2243c3a58ab102321f8c14d87cd025e01dc54d860d01ba2794078898b1c6e10ec58987b1014220940218881153225f43ce8e35167210fa71bc57f0dea106c32284d30e960a6c03b80bb15622c0c46889350f8a2a5452c8341186230bc4d18003055e22d456e8487048e1dd4529821715e6345c5a78b0f046e38dc6eb88810d722a646b1897d02d21fec3ce4df5989e22244ec8b5716b22e045c38df5061633047934e379a2e2c3c5798b4f046e374c05d88d1126a1f1454a8889160615fc47686f514b2010c20d83411a1a0c7432289a3186605a4269874b15620a6c3ce80771db725b476d4f2996ca2da47238f290a7933fe5ab8cfe9ab3356456c4f0996063c241a0887d06322bcc5a78d1f1c6e10ec50e8ea1008e179c36782d50ad230f46228c4d0b92027c39383291d262762750cf09161e2b8c3d18ea1038a33c47068f3b1de23d4c7648f2f0746202c4128c111d06362c6128f5a9d431e8c66f8b0f173e2e945d48bef17e23a846768a5d04ba098c4128a7b184a304c27d880b1d1a36341d189011eb70eb456e8323090e20245668f5b11e138de5818f09068221f418c86e315e6345c5a78b0f1c6e0714678842f1c061b3c2b485c9013e1c9c19489d91ec22cfc5a48831199217ac4ad8b01187a31145ab83f50436040c79f8999107a102c2bf88ed14b22c1c2ad8613046e34347704b01838a33c479788251ea63bc47848e0d07463cec4058d9118222c3c16a85e70f463c3c1d68add0646121c4048acd1eb63d527b0ce37038a3d4c7788b031e120d04678842f1c061b3c2b485c9013e1c9c19489d9063238341d1887d1e76202c6c88c111ad22bcc5a78d1f1ec220243418323090e0eb40688901135a194c5808d5d189a3a4a770cdd30ff633c42178e0316063c241a0857f1e5a3b827a9cb9b174e3d4a778cb9d17563d4e79c8e2a9ec32c0c78483411c6e0714678842f1c061b3c2b485c9013e1c9c19489d9063238341d18af3169e347c7b08ec9135a194c3d18b010bce0b546268e929ec32c0c784834119e210bc70186cf0ad2172404f8727065227645798b4f1a3e3d8461e8c45189a3a4e5ab8b5917022e1c72383f504360c2c293810319822664793c4e31e4e102a661c4e308be19544618cc29ec30c6471b81c51c1a0e8c43e8f3b101636446088d6912022b7424389650eea294c52283ad06462b444ea8f611b8e2c0c784834119e210bc70186cf0ad2172404f87270652)))) (q (q (q (ReplayFast.packedGroup 6 0x2cb45978b371e4233242f58f6b166e365c6158c29184e2da45b28e57166e2f0c6e48f75128a083c2ed886b00ee010c63c8a0f0b8a20cc43c8e8506a1395e72b8dad0dfa21ac5a588251b163afc74c8cd09b5b36b459b8b2f178630ac6138f77169621ac63c8f791b5e29145298ad303913de643c8dd314063de429e4e57966e2f0c5e686891b2e2c3c5b48b671ee63dd46e387f31cae375402188331c262cdc5a5886b18f23da474288789c2720942238e1306d13dae1d18b43168e2094435854d0dfa3db404a8e0313b52c7e60a8b1f1b921bf439985231ee621ac12b8077164238e401489c8963f2eb40e2890f1056162c24b815700c6193417d8e6b04c6381c53d85ed14861d5c5e686891dda13ec68084d9134e1f3454d860d01ba23ec58f8d4f1ed62f0c6db8f6f0412077c1458d851ec93dae1d18b2515ce391a58fcbc3175a0714487882b0b16125c0ab80631cd6098c7038a7b1dda13ec68084d9134e209458f8d8b19a2002c15783c119dd2c7e5e183a3163e3634525880a963f334400582af078233ba7b8c8190a4e1e545b48b670dee3dc437b88190a4e1e5458f813116d22d9c6e48f6b106e2c6c02188bb1c293dae6e48131167e2bb44d24b1f963e304c7538824963f1bdc0988b3f1786365c4818a690a4e1e546158c27163e088432384b2963f2c7c6158c27106633545228a530ed23a9c7b54b1f808620dc58f8a53148a258c63c886b0e6e2bb44d24b1f906e2cfc5b38b650ed217cc58f88250a9a3db44358737097e3c2c1c18de3016a363c2c14f71906233242f58af11ee239245a28b4d16920e8c43588251b1633046e48e5106d639640214e498a4e1bdc2f58af11ee2392470b8dbd0dee2f0c6cb8b0f12061e546158c291b163a1c6d684f104ae23ac7128d6119a20e843b4832314a6116449084db0c6207d2743cd8b15e23a1c6c58db71ad236f45b38b651bba065425f8dd919e13a1e4358cc1112a372474380429c2f0c641d14e499d4e2092744c9030942149c702893511a211bc36783890ad2044c6158c2912b61e74744895b199220c470286cf126a0e243ce8d97161e2efc60a8e491ba6385c59d8b41167a0e8c43588251b16153447887690016294c1578921078207d46b281690a0a010c4088cee9c2f374c60a8bbf1c0a1b3c49a83890f3a365c5878e171c0a1b3c49a83890f3a353c7b14e17904a153457a8ebd11e21da40058a53055e24841e081f51aca05a40068e169c933814367893507121e74468846f0ad2044c5b48b651c92372457a82669c93256c66488311c92256c6648831185630a4613854d1c4615346de8c15012a276c00582af078233ba711c86b1682388c4358b411b7a30546d78b6716ca1f3c78584bf1bc6376423389db0746002c6b48d8b055e3a2c1e085950b72278a711c0771c4621ac6de8c1516ce2d9478584bf1bc637644ed8acd090e1bc43c34e49904a353c59e8f629d131bdc7448af1008639246e48287032a047403b886b04ae305c1598a0f12be0bf422c832304561c6c2e283190745340e16484a10a4e184c702857f171a0d0452c8a950f8a24d4468846f01761b3c1c485690226172413d809f0e4e0ca44768e6b04c6381c53d85ed07221fac5d58b6916ca0aec5a78cf91a3e2bcc7238b371a062bcc5a78d1f1c8e3df47908cc90bd61fec5798d17169e08dc6e68d1f1c8e2cdc6858b5919ba0c2c5248abf0d8e30ac6148c2716d22d947b0800d074614f46e487c70dee2f047208cef00ee004476a84871ba21bc456c87871aae24cc05a4f7d8f3a1fec71e4d0382d2340c5798b4f1a3e391c59b8f21199217ac7be8a4d1e121bdc2598f0e9efb2d3c5798d1f1c8e3c8466485eb1ec20e8c59b8d17046e3df45a78af31a3e391c7908cc90bd62cdc5b48b65178239746e485231cce14f272ecdaf09661afc78789e304ca022c1e0882510160abc612800b1cb93df637b86a708762d343d8880b104a21ac0218d9118f222545804d0392b61e746648f6110620e8c59f8b41167a017c37b886b104a02541598d0300160eec15789d1027e25e47be8dd3149a010c27c881106d13df6738826700ee37242e2871a9ef736dc7b24f6f9ece202c6c88dbd1b6e353c5e18d97161e33bc7b28ad30516294c0ef89211a7e1824171891f1edd3d9e6de8d4f1ecd3de600681689eef36bc4128d8b13c6382c6684f75966e36bc5e18257014e23ac26d845906461db44f14e5796d22d9c6e38e569ee72da45b383310e66010c72b82569ee32cdc6088c13074620945928d4f1c8d3dbe021880b106635840fa4f6d9bba31e4159809514fd2c7e6a78dbd127638c458f886b1bc631e41598a7e9ed720942238d97104a15344ed4f699bba31e41598a0f14fd3aa660a879d15ea385e70b8ea89ecf247c6a386089ecb35a44808e0f19dd3d8e68f8af51c8d388e2a68dbd182a193c4a2804304ae111c4af80a711d6046c4ed8e2308b13c8659b88311cde2cfc5a08b3d07461bdc435882518f21bf46c58b009dab3b547088cee998333044354e4196d22d943fd8af713be14f46e482870f9e116c10786f710d6010c12b8c11178213e44038a27023639044f14ee5877639d46774cf19d160b1a787c8311992256c5e086bf00be30ac6138043066213e42d689e30eda2b4c1e0832314a60abc0c08a450c1621e41b48bfd1956) (ReplayFast.packedGroup 6 0x39cc4124ea785762f4c1a08b070652156c6f389d911da149c1d787df020626642058ea514922afc3638ea71ef23a146de8c1f16593a1668f88251a9e3a146d78e729d0b2b9c7234ea78dee2bb475388251d0a384c56684870a962b7472d8e471a6634a47178db31ac236346f986e300ee09e435c8bb10e2229d444086eb1e02077c2978043016a1fc449780b3153d37ce742886b063235ac6f983a29cb735ac5a28b4d074621ac6c58df3870a0b1a739cb3d1ce6390a761cf27152a1f1449a88d10176243c6228c4705aa07142f387a301e2279406e860d15361f3467a8ec3188e07144878c4505aa3c9c54a87c5126a234405d85e70f4603c44f280dd0c1a2a6c3e684d919ea39a47578ce31c5638346ff8f2f1c0a1b3c2b485c9013e1c9c5c3855b1bce149c6f987df0652276408189991d4a396c62282d50bce1e8c62381c51cd2347c7578ce3121e38ac7788e771c1a37fc7978afd169e2bcc3448e47166e3c2437b8ebd167a2d0c764805f037e3a2275ecafd0d12209445b8d1f15e62d3c7238b37192a32240df8aa31d123af47378e7d1d160e8c6b48e9e9cb70aec72d8f79182a3dd442a8cc91eee382c58f4cc990aa2a8c0df8daf106233244ad8ead104a15347168f0714153dd67ba8b2c9cb71bdc75388251d0a384c566848715ba38bc6c68319074635a446089009d872c1c5e98ec305752c1e7938e050d9e15a42e4809f0e4e2e3479f883d06820ca44ec88ed02062c1c72d4b2d965a20927bcc00b055e0f047bc4f079d961db273ac50107813a2626b88311416332438e8e751d11381e4878e050d9e15a42e4809f0e4e33746ff8b8d170e2d7479f883d1c0e0b547938a950f8a09ec49a88d10176179c3d1825d01e2279406e860d15361f346fd8cf51e0e2f4c1a0832913b223b4081899908163a94583855b1bce149c3ef8f6f179e2f4416a893511a202ec2f387a319be04ec48780f113ca03743068a9b0f9a04646638ae314ba33d46fd8dff04ba381423786cf071215a40898b9f19da098c0bb8a7b0bda13ec5218757103212842938bef182a2f343448dad1c4a2efc7b18d4f104a2cb40058e57055e0f045758ea89c4b17ac3ce8cc910623dd44128ebd19a2002c15783c11c4a37247b94e25977e36bc15f4bef8dee3a9c41286f70a4e3a9c5f88bef1c4a36347428b2d159a121c56e8e989edf07146288e2b1d5e2b446718e6906461db41d08f790dee3a9c4128e851c253c1e70382d51bda188c487882b0b16125c0ab80630c9a381436785690b92027c3938b8d170e3cfc41e857f05762bf46f4834114b20ca454a89d911da1f1413d8103126a2664468838908163a9405d846f160e179c2ad8de70f46149c25087df19be03c409d89e501ba183454d87cd1bf604646638f0715e62d3c68f8e47166e0b542f387a319be37fc12e8aff17aa2f5c52e8f6f1e762e7c5f78bf117e633b4131817714f613ec7b8832303023dac7908af3169e347c7238b3d104a3af459b8f6107462c7c566848715ba2402790c5eb0f3a3c846644f7195e62d3c68f8e47166e16d41d08f7117823c8466485eb163e3bb475f86fd184a21ac5a588249ee32cdc4ad8cc91ee220c279dcaf3169e347c7238b371bfe0b542f3825d0f4633745ae81c518a238ac79d8ad106461db41d68e89199220c47378b3d07463b244128d691d7a24027b7cb3719ba2d747b78bd7166e2e7c5f88bf319da05dc37b8ea7167e2d145a68825074621ac61288b71d653dbe0e28c511c5639a400786f714a63a9c59f8b45169a150c41283a310d622dc22a86530566282a783c6891bca13640e28b9f174a2ea47834e138dee149c7538b2c9ef3305442a8f77977e36bc47c4e99863224041d14e8598320c641d14f739ee61ccc05e82569eeb347c6a78ae71c8d2cb66688d8b1b1a0e8c525880a9b5b2fc45f78dad166e2cbc5968e6f167a2c7c1d18825159a3af42438add120136b64188cc912b617ac59b8bbf17e62fc472b8dad14a6150c2f98f7510d60acc37e8c791d0936b659b8bf317de365c58789210bc2303c63c804d10d607d45a58d7719a22092742c7b9195e29fa7bacb3716962d1c4128cd11b160e8a72bcbbf1b2e1da40058a53055e24841e08ebf19dd3c9e5ac8cdd06162e345c08f3f107a15fc4448a5913b20d046f98103191e379c4cc84690caa3c9a67acce50ae2046426c81c5173e2e945d48ae31bfa2c4467a4f6b80be1afc1364b1f966e3dc659e88251d7a3342744c4d71b5e256c5e088f89d67362c04a82b31d661ee2681ce0f1201387e24f8d7913d53bb66d7805f0d7e09b438e8e7513c537a65ac8cdd06162e1c5c08c8f192a11a43ef8de70caa138c55f8a490816266408189d911122a543e2893511a202ec6f44e079bda188c487882b0b16125c0ab80630c9a2eac5d68e6b038a098c17d83911c0e29ec2f687eb1dda2f4c5ec8cf905753bb65d681c51bda188c487882b0b16125c0ab80630c9a0bec73582631c0e29ec2f68a430eae0e443f58eed09f604ec66381771a0213644d38ba11c56262c70286cf0ad2172404f872716b233741858d0b171a2e1c5b48b6716ca3cfc41e857f068229641948a9500ba276447687c504f6040c49a8113133223442058ea508de29245838abf0ab6379c363852714d2128440c89031c3e1f7c6818bcd0d123a247b88b1f1b2e)) (q (ReplayFast.packedGroup 6 0x3f4e0fb89d89fa3234405d4fcf82320e426acc475027537ee54d8dfa9e9336bc378848700221622739cddd1ce53cf66db8f3c9a1b37746864e4d98263932792cdc31e493b466e18ed09eaf36cc7ab4f5b9b6635fc6bc8f5b1e91394e6e18b5b18fa394a709cde11c253db660b8f6c9d4336cc7504dcd9b9a35627e6cdcd00093f2e6e888009f93377453f4fc79bba1dfa7e2cddd0e353f0e6ee84069f83375c1b44dc79b8e136a7dfcdc710b13ef66e389429f7737441564fb99bb213427dbcdaf0b113ed66d789e29f6736bc3464fb19b5e23e27d7cb3912e53eb66e489e69f57376435b4fa99b9218427d3cdd104dd3e966dc81329f472c444574dcf9b9e008a7d0cdb912b13e7e6dc85e89f3b37842aa4f9b9b9a14b27cccd9703e93e5e6f088169f2b37340b24f939bae1cba7c8cdd711713e3e6d9809c9f1b375c2a74f8b9bae2a627c4cdcf12593e1e6e785bc9f0b373c0834f839b86104a7c0cdc3151d3dfe6e182389ccf370c02b4e5d9b661ae2787cdc30bf92b9657284b697eb2fd40664ed59b7205ca720cde308953df66f086909c4737840714cf19ba219e2743cdd71569385e6d983049cb3375c1024e519bae173a660cdd707c939266f0836c9e17378439a4e159a7a236a759cddd01f93afe6ee85b29ddb378c4b54f219bae1d3a7b5cdd700613dc66e482c09e7737242c74e999b86190a7b9cddd10713aa65ad88f29caf36bc4d24f6396222392712cdc911f936b66b5807897df370c3c34cc79bba013a66fcdaf03913dbe5c88aa89d3f353c74f4e2d985e374c4c84ee1962214cc6c68455031e3d244578ee107413a166128e849d5b30c46ea87e89bfb36f46fe4cf7983e33da6f4cb4f1bd13abe6db8eae9eab36347aa4cd19b7a3342741cdb71d05333e6de8cce9daf373476b4e1f9bc2387a748cdb31de1359e5e28d669aa335447484d379b9a241c69b8598966730945994e0d9836383258fcd8d1e913dde6128d8d1d0933266ee83509eeb05a44d189349d3f36f403082810c1133a66ec884c975b396c2f68bad19d20bec0e24efd9b7221ca67ccc230dfa2f046774e6b9b7213ca779cc231b5e1104175868c9d833b043d1890f043e179c3118ef31cd620ac131858b19f2125c77e81c49c8b35a46db8e449d170eac3f24e7d87c20a6a7b3c93b167a3d9a737c52f126a1e343e24cd38eda35741eb8882998b371c08d4e3b8d4a0b845708e3b198937de4078891083e37da7b0c2f7031a090406b8f61073d39e673c890e9a030e7c2484ec1921e3b046794f2786aa023c79385b71a02110c6694f378e4e33ae04f8d358b9233f62b48e058d9e2eae5d5842f1c0937ce6f9816c9a030f4c793c6851e4e0534393809f0b9215a43678d01173e2eac21781e713ca03743068a9b0f9a046467e4f27829a1c9c04f85c90ad21b3c5d5842f03ce279406e860d15361f346798341029a1c9c04f85c90ad21b3c02387a31e4e34d418881a903fe286c28a83649a6b29dc69a4d01838a2eac21781e713ca03743068a9b0f9a136468082631cd6243c73c83f9085d2eae02387a307f23c9a715ce2b0f46179c5d582d49d7b3af45ce8cea9c573af45ce8e2a9d7b2ea40e24f279e4e0b525bfc75b16fe138a735ce6b05a93a267448f371d793a265d382d4974b2e945cd8ceb998a13646754ebd974a2e6c7154ba5974a0712779cbad05a93c9e5d68f269be737cc7b0839f01ae09040c68ef29a17342c18183ef19ba2d641854df3988a0b52717cde10589396e7358263175629ec5718a5c97432e846628ceb175a13640e24e139aae0bb42aa4b2d9bb2285a742cdbd0d0d30f66e385d8988b311461e8dfe9ef32154764c6531a053d862618ef51e7e334a681cdb71ad236bc68188f89ce7308c6d7801112ca1a34175804e9d4b1a741d44e479bc61efa672cce5057537965dc8bbb0c71335e6d982789bfb353c08b8b3d04893c065d082d50bce1e8c6d98b9f1e020712679c11917ba33cc5cf81c517ba2f6c5ec8bd309b237f46f28cd699e733e46794e2781e2389a763cdcb12163b1a6f3cbc118f2308c37e81c906a22c1e76e81e49bd32c3c11b4e77985e30d443c4ef18f8635dc50c4ded94f618b2753ca310f322cd261fcdb90c51311e6238c3f1bff2d5c1fa8dff043533d64448a949cd31f1449a4eaf964a092a65eccbd061538366db8e82998b12e456f897699ff2eb416a812f0fc61d2c269864508361bd467f857e96ff2dfc6624f2f8bce0972766cecd0c99381e6e18a8e99d30e4452187eb0eae33a2761cc251b7a23c2793cba11c56071267bcc251b7a276a67ccbdb17b22f4c1c88cf905762b8c3f58cf714b93b060788ec09c0b39e44874dff9e7e20f45ac8b87171a342c66e8dff1c0a0c2c36785690b92027c393890f1e4e2a5402e87c5126a234405d846f1d86381c61e8c3f05aa07142f38f2f1c1a1e8c0788e2b1d5e27947138ce31a3e39a406e860d15361f3467a84d91d4e37b43118ec31c0e30fc0e2890f1e4e2a543e2893511a202ec61e82d50bce1e8c7348d1f1c563bc473b8e0d1bfe3cbc6b5882b0b16125c0ab80630c9a381436785690b92027c3938b8d170e2bf45a78de915e61a241a08b070652156c6f389d90a4e1f7c0818e4713322cdc7528f090dee39cc7b08b3b1c3939ce7398dbd0746362c6688acd090e2b7476489009ce7) (ReplayFast.packedGroup 6 0x43de80b8ce3179a3c12585cb0b161243dc8868b03179a33945ea8b0b210a43dc87c510d97463a325d6c21f1e72188c7698baca217358472e4e5b9cb62e8c80951099c6e44068808df0a1ff2c0c67290ff16162c2483e8ebb1cb62e8c7778f050c463b4a87ed0ff161241f480b90191e0a396c7668eef21f9441e5e28bc719ad44165c48b832207336c65d9101991237ba5d1cba921f143b68768f049bdb37b45d186f70e2a05da5d1cb9d174633b287fcea510ae37dc7668cff99fe43f63118f46a1f7135c2998fb11a0e335a7bdcd6118362f0c7418f7b0eea18c487050f99cf637e287bce0116122c0c7e790eb20fd43d66c5909ea1e728ec86650f19b163044145827d21df427c7048ec2975b2c245818baca1db421c875cbcd1d7543a65c48b830ab63c4a77dcdc31ad23bea725cb0f1b2e392a799cdb71ad23cca684cc1b1b6634227b2cc1b1b6e3d9279ecddd1e7937d66db8d8b1be939866d78db71cc13dee60d8d911ef5439e6a78dbd07d21822580cddd182e2c027a2cdc31e893856640815507da38527cccb0f0b420b9c7cc4f03990e0f5c2408bf4971f2e3c43084e71e05439664088610eb238527d7cc6d10c214447d750e3990e21843fc8bf4a1c32c3c43089211f313aa669081cf1d51437e5c780af1e0543765c786cb1e05436e640803b1c29436663686f31f5d435e643867117e94356587883b1f31434e58781011f31434658784c11f313bc66d985331de1384e6a68e129ed3225460b8f689d57306c6db8d93178235a46d7852312663aac1634ee39ad236dc77150cf978e36c41874cbf978e32fa866cbc71b6204b2865cc831bbe1942864cc831bbe0a227a6cc831e99431e6418ddf032d43166e08c290529430e6e08c29034943066e08c290fb538c65a58dbd1c6142fe6ea8c31018542f65a88dd3036d42ee6e98c2f0c5542e66a78dbd0f2142de6a78dbd00c142d66a78dbd083942ce6a78dbd048942c66a78dbd0c1142be6418ddf135542b66da89409b97372c619859ea15730a46e0865ca15336f46128582a14f36f461289daa14b36ec1214e199bb63862851cdd51862199a850cdd5186211ca84fcd691b6e240273fcdb71cfd42766db8d69058d426e6db8d69058d42666db8d690b29393e6118daf1c9d425e6e98c2f02e942566178dd30f5937166158dc5186a20126b3cc2b1b8a30d41584afb9b962bec5334d5f95f214042ea8d5e9a3b347443087a11acd424e57c886107d6357a6cecdbf184e36726cfcdbf184e367a6cdcdbf184e366a6d6cb5b02aa26246d6509196b614043108daca11f2d6c1d5825b1b5942365ad88610f3e36b2845cb5b085a36b2844cb5b02d636b26f9c90f03be37cc34e876e9c4f243c71381de9d4b243c6f98ea49bf70e8c6fd80dd0c193c160e28f050d113a3674681c49bef37dc0e25087838a0bec1c85085838a13642b84ce38576202c3f58ce2a1070aec335813a9e4f0c2c4358f2707261b8271bce37061542061858393062d34061fa8043107a23b277ac3f506823bd46804e7987ea010c77a87669d6b3ad41fa4ec59d8a0fd2675c3410a5e33ac52c805c9def0d040218ef709213d7e1a084c31a01333666683409e6f3cdc19483409a6b34d413d816899fb095c7af8cfc9e5f0b544128f2f1cf13bbe16a8eef025d41fe34481190ead41f601c86889e473c8c2344f41816a1f7c7a0885c99b7336c05a4f618f1a14ba73ec79d00ee3d8473e507b8f3a01dc5d58ab108dd41e63ce8ab10175381670283890f393cc603b8f31175541de4cc821a9e7f3cfc10d50758086130c3b350738086248c4764b358f66186459a50718f660cd2837c7b3112534e630783cb1a71326e0aa889f193531460aa85a318a13a760aa8e9c981f05542728c0ea0db0554373506b82aa2b6a834c1551541419e28081e318a141962808121181d2b962808a0515c9357628088031ab9418e28080fea0c3140456a505f8a02239a82ec50107b9416e2808356a0b3140423c505787560c34095505587560efc6284d81875601fc6c0505387561a8c5725051875603446ae504f87560dba826c3ab04ed412e1d588e2a0930eac4105047875629c2822c3ab0531410e5108985166941065108546a07f288437c503d8b42217c607503b8b4206e46ae4f6f87ae00847b7503987ae185c64d503787ae13bc0954fa387ae0d4c7d14bdf87ae20245ef503587ae20d4572503387ae1562818c3d703e540be1eb81aea05b0f5c074502b87ae2752814c3d70e8d409e1eb8518a04b0f5c2364f638d9a0e747b14b0d8d9a09d458650238d9a2052810c6cd0a6d407e36686c0a03b18743208b0c9bd318744b88de8a037187440e5019901611d427d50179016290c6714e3b94ba1bdc1ff81769bdb297437b8ded1c75405643089831935404e430800f18a1404643089ff1b01403e43085e1181d403643082b517bd402e43086ed1ab9402643088a4a00f21840de500590c21c326a8c7771aa1400e19c8d38a003149c59a4fff93023d8a7fec1491bd13fee4428de89ff3184c6f44ff789923dba7fac9291edd3fce0b18c9a9fe30cf464d4fef8a56326a7f6c0b702553fae4888c509fd310cc6c04fe79296303a7f2c4091f453f8e5408fa29fc307045ef4fdf8d062f7a7eec9d717bd3f6e0438ae49fb319ec6ae4fd791ba29227eaca830f6d))) (q (q (ReplayFast.packedGroup 6 0x381483c8e691d8233345858eb91e723ac28d3cf391d6146960258d7f1ac638b486f51a3887243828d0cdd711023584725519f90d246765b88ea8a3370c747fc5199983e1afc58f8e0b1f69465e6b78efca32b363458f8f531d4144665b891189db33b647504ee5983e3b947bb517f9b0645fa8c9ce0d0b723ec28c8d0e10ee9463e0ad85c5199146367018cc8a2e345c47bb4d299a5634a48004ef399f22c1c6644e73a07e3fea887cc23221e39cc779909ea317351c85851898ff634646f451879c1e427a66dcdef19b53bce49285b91f922c1c7d94e73982e3a047328315002239cc7798fc8a30b3c5474151599c86353c3ca8a691cae26dc4319158a20338dc1bf85bf22013a7e5a18d451d3d460e4198bc31c9546066bb90e0a2ff09f4761517d9c6e1ab431d8ba4a2f720bc6f7514b9dce452c7e851799cea3ec28bbcd05221545d663b91739b422e3a7cccf9909d145c671990d49aa321c472b4b738dca2dcc5558d531aa145be60a86bf09f23ed47c8916d9c5214828b5d16b1c6d454657b9150a2d7266c5078ba4a2d3382c85351679aae2dbc24187451aa145966b280f71c95456e8ad8e36a2c712d47f85161831e429a8afcf4f1f3235dc742515d98263a128adc4470a8a2e92856d0ad1cb945668588d2b2001455e6c58e84a2ab02540c1835b215d454e59e8d47216d2bee63c8afaa2a334643fd8ff8a29f14147a8514d96a62d4472c514b9e96137c76f4d139a2636028a4c2b31f85451e7a790a8a28b42a47048bdea287426c75b8beea2833f147518bde9a5b29a45a48aef1a5a42da89fc0a719bd44f67c790ad9afe388a723c56307b224bc8814adf8f123aca7d7c6731a262bdc7fc4e2f96e63542696cd2d1ff12e965d28df0a18b3c1457e9128a15f32ec66d8ba596fa37ba6c0caf7149a3fe2651cb3d127642d2879cdef1bd542ae5b787891c71309e5718e3a985b421c7a38ecca1d73cfc75a501f967e04c472b4f039a463c0a832d0e115a63ec27bdcd691b2e2f0487090d11ef62b4c83287d71f612f7e14590989a1331f403a9090a12b2f5c5ea900aa17f1afc7d850d98a9a42a2614cbd1179e3572626c9ad21312e9e5818b091e0a3392615c3e9216532165c68b571e7e30dc77a510f981a300c6c88cef002234148838c031b22303467780111cca426c6298e290a42413456990091ef23d94145910f1cea1db4721892507aa26b42dc8bf118da32146158ba7189a30a486c8c53194e327c63b8f8d0642220459650d9a1b2265c2e290bf1b5e42546b180411a1142fe7e08c31217e13e45ef50bfa05e38fc8148ebd217d30a65d38c031b22399484d8c53209634148198c29192a32245ef90d9132e07f42e2901f1d220d148754c29985638fc6148dc7189a30b45d38c2718063644732909b18a63cb4826904b1e363414819902f1dfe40a481290ab21e6314c826902f1816301c6368bd92072328c63b8bf51b020e1c7d190a300a62a2459650f3a1e6335c5d290d903fa42bc6168c2b03fa171486250ab9c7e371c6299033205e3bfc81490251b2231b47488e5d1efe35fc8558bd9068a40e47a68c9f18ee38bc59650ab98a6428486690ab215e07f45d28fae990b300c6c88e652136314c290904b1a0a40248178eff1c7e40a48128c0b180e31b48058f19177a2f5c6428c811906322c6488c871b0243646b1899703fa171484a90bf218a3a4486690ab21420df46e34ebd97b240e280fd033203e358c1c38ebd19e1407e66b8a3b21d72fa48648ff69d7b1b5c7d14bf59a46321c1d582a717e92e966478fdca15733148558f84a18b358c1c38cf1218a21946e390a0a18b33148558dcea17f3e347e0835d217e43146e34ba197422e9475e900a99a73ae46fd8ba1174a3af46c88f791eca33bc5f88cd29cbf388c72f8cc8a17b3f3c85e8ba31c02406483f8a0721d542f68428e8d202e2f345038ce495f71a047e450239e6239a437a8ccd08363b047d3cee71dbd3f367a88fcd1f4e12741ac902315f52e4e5768b4909761e5470e81311cae29a449d90b51a8a34fc6a48d4f172642f43af81eb0792407c8208b6b20e2387444d8d1f15be400400c8fa91c8e052c85681f89f4f3d447e6849d1f4d44ee7828ce4a27316b44be82d31efe3b5c4338ce09a2342147468bcd19c92eae6888baa98bf317c0ae8a35218d44de38881991b2230448408367226d44b679c8f2f225a2e8c89c8eb11d7144e68428e1d15da347c6a78f0919ca2f3474684bb127642d4753851ea26f3a0c6b783ad226b3a4c77e50819822194c6c8909f1e2a335a87bd08721ed44be8978e829e473c8c84051339cd233f40938f3099831a7c6604ea796ca2dac75351319e0214cc897d035075944b67008eb11d72311c842512b97864382894d0871d75449e5b79000a24b3b9c7e89079001a3dd288ed0872239448e60891219b26427288fce8d210a2bf4672511d99c6447480b5083982a364c722507d9ab22af483e8afd2105447657e8f049e6f33d479b8e691fa23b0288dc9531d5144666ad8ea8a22f1fec57b843e9987156c66151159e7e41d2889cfcf22233ac475c4ba395c62e8a887c0111a0a1db481290f99ac22f34886ccd721e6442a7ebce43009a38725c5cd3f21ce0fa40a990211da9372e6428dca9f13219c7c450e9a1d22e2c5c48b831fae339c6458c911e45) (ReplayFast.packedGroup 6 0x33b400586531e2e43d2876d0ed1c01478e8d48ccd1caa33ca8e2d1c523c6311c8ef51879782148c8c38cdea3d7240c71c51df9e723ac475c91df160638ac7448e05210a38048d78ced08aa3c248d58c151782032c52590231bf6148c3298cdf0022399473f81a7005637fa8e1caa3238538467088f7ea3d33a048444d3996ea2dec69c51e39e72311c8f151e7906646028f2cea3213146066778f6523022b4a867ce6b1dfa02e486751e3a38a45bc8f18e891c5645bc8d78ced10aa292c5d08653182a38148888bc32352032c811852319be00447328e7f034e00ac6ff51e390fa46aa89cc40f2271406e6c58f78a1b7194c6b48bc1182a148c66f8ad3002207947328e451cfe35cc6698b17834e00ac66e8c50a3c3362c6814b8b9786359450190e09d93215460a8a4b1742362c764512d8a46219c66f9053002147168e2912d1e72477a896d1c5222644b46238f391c0a2e2c6098d8d1d8238ac7448e1d235244448b78d61178646ac8d78ced10aa471c8328fb1174220cc21c876d15a600440f2902b1c7e40bc7318d051c663b748368cd71cba3b0c7bb8cd114ea2ecc41f8ead23a611fc8114b8b9e7238147978e1d167a2b847608e2b1d1246a4888916f199a35845e18ae3235646bc60a8ced10aa46c48328fb11742374c501876d15a6004473a8d451a6a341478d8d1b08fe408c2918ae715d62e2c6c38e2707d2270c8f08d871c4e2c5c7588eb8962f38744e183e91d1a2c5c68f8e1d167a353c753892b16d62d9c0fc51e1a162054c196906f161a3abc6ec91cd1d2237445448cea971746a48118e891c5646bc7608ccd140634d468d8f1b1a0a351421c8dd31a3e33b45718d611b2e387459e910b19ae37443758db117621c445d98e2717ea0fa44e18b8b1d623ae47468b1723c2409c7658e1d1bb22fbc34b90db1fd22fe480d883f214a324c6488cb3206e396a8f0d0211d5d47668ec8fb0a3bf2bf459a8eb117463ae483f8e00a3bb2f041988ceea3b72f048eb91d99cea36340058ec2a3af148c6775179a2f2002a8e9c5230dd63ef47768c79198e267c4b18c711b8947567658d75201e31f472d8aa3060e18e481a8c5d239947466828f1b23a23a848ea86eb1cc62ec45d983870c722fbc34b90db1cb63fa42be8c0723a5475666b8d7f239e396c551830720a5474e6e285f0a3a339747488d7d17622ecc80786391cce31f462e8e5aa397472c7484ceb9716076c67551cf98fa1a5c6d651cd8b8e472e5d98e66a03738744e183e9167a353c31c8ddb1d4e24ac5b581f897170fa459e90b11716147c693901b1ea140864bd81592042406c76a8d271ea1444e79c8c4f1746444c80c4c4f989e405a896d1c5225a2bf459a8ba31e72380483f8eb11d7144b68e28c471e7244b47028ec11c563a248b79111235e33b48e3831917413ea67488bb31efd2cd657e8f3917e5435660790d4a0e31c447e74f639826363413e87111d8647267a98cd6a38f2f0c6b08c131b1a30946b486531d061dd47328f1719a643845668c87087233447f7512d8dc63ce47978e1d167e38ac7448e05225a471c5cf83191742472425d8bf2a3932e7c8888aed1a3e45bc6a78e1d167e3ac475c8e8d026247246cb8d611ad2364460886531d063c5c6438e8109162f0c3ba8cd3075a2b8c8d490231d8238ac6e48f6318fa31fc72d8ff1037e0c1c0d38f45206e17744b68a2d21b6438c7f44f639c3a2e7c8d48d691822194c74187751d623ae4746893b178635846cb8d1f1a9e3b048078b27210236c453a871119d6389c65d8153065a3d8c8388b350da202047d451c9a03e3a9c54b51c799da46bc623916ea1c7348c8714fa980323ea2643cc81190e3fa28c7cc79231d46865e1883312fa4682789c127050640d2888d1112371458e72a91b8a2df3804627d1112109312e6088bf18ca63a0a5f9ce551d192e867588dfa99a731cc636900ea38b47147848bcd2372469c75c4f6d9eda3c328e0cd6304663972680cb571a0132ee69f90e69f9f0dc477e4df5973e37d28c2cc110a66194c8c28e90a38b343c79c91ad238a3ac475c8fcf19763ce47588eb9169e38145e086bf182a46a47158e891c3a470479c8eb11d7238145e086bf182a46a41988fb519a62b4c0088d0517421afc5e08c1506623ed47148521002234143b68ecb15a63ac46698ec123522fcc5f88c4b189e11fc81188811d2245bc5f48be71f1618e425a916297432e84778888108fe408a8e0cc47210a38048d78ced1a3e2bcc8d88fb11bf6079459d8e33163e3cbc8e08f131d4e147a789cd451c3a2cec5798d1f169e3cdc858826516ca2dac5ab8b81170e2d6466e90010ab634042058f1319cd47165e691b9234e3ae265dd01720322e8c8424d01a0e618dc83b8c371a012dfe5bf82c90eb62de47a88dcd1aae32ec6458cbca3870c1c81a51c1982a1afc7d8876d1d2614cc70e8dbb07d2389c6c38371232e43ea8dfd0e5202146f65ba8b7b200546ee0d18deea2c732ac80a516f8d7e2f0460a83311f6a38a4290916f22c63e328dccce51f9e421475d8ba2a36f364468151b5a16246ce3bc90b2a36330546c88f78a35f2b8c73d4aff9de2341c7d84d0f9e72343a8d6ce2b1d123ce48d591ad1c022bfc7588e3b1d7233b45cf9084a35b46ac5e68ebb1f9e469c75c51ab95c637b28d4ce551615381637a841b1dce)) (q (ReplayFast.packedGroup 6 0x373423f8d5720461bac5c39102a40737445698bc11a2e2d3c57a8d1f1c0a0b2487d8d731aea35e46ca8b6520022c9c80787171fae31fc76390af1a6a355c3fd800d1ea147468d88dfa9ef72e348fb8ccd1cd23f4479c8eb11d7242147008f7b182a30448d5831917413dee5c691f7199a39a47e88f391d623ae48428b3519ca2f0c9008d611b2e47147448e2b1c0246bc57a8d1f19da38147bd8bc31ac22e348fb8ccd1cd23f447448e2b235e33b470282c9063246ac42a90651f62374c318843914060d340088d351a0a3c6c0068d1b08fe48148118c0b1f513dee5d08d691b22194c8e38f011e5e1dd47328f171a9e334c643901518fe10e47f38f7b164e46ac5a48b6520012fd65c691f7199a39a47e88f08981737443758f511aae42ba5f2cf1d238947866b090d121c239d40c58fb723a72ebc66b4f6d9762335a59bc71119ad436e25d901e9c0b102c5c38f431c0948068e28b8d23ee33347348fd11d1238ac9008f391d623ae48428e01235e2bd468f8ced202e436c6499205192232242058b6516d62e045ac8deb1be2156c06590231da22f3422a805f23722d3c43e900123562cdc5e0852319be1db400881e51d96399476e8f6d1bf6194c5058e7f037e00ac6ff4f6d96862d1c7b68f2e9da309447348fd11d1238ac8428e01235e34546768f3915c62cd47468ce51786292c5d08c110ca621f48d588550a46337c8c38ad3002234ec6c58d851e363cbc7138ed1123e16046e88e16a4032e348fb8ccd1cd23f4479c8eb11d72421470090172402474c5c691f7199a39a47e88eb9179a46e45a78e891c5646bc6768455238a2bd468f840b16ca2dac5c38b5919ba37bc7a18e37019640048118b37149637ec329887d23562f042918cdf23c200447978e6516962f928e9cb8d23ee33347348fd11e723ac475c9085166a33945e18e891c5638048d78ced23e610e4065902314962e84608865310fa46ac2919180a40338142054ec795a6386c3b6902d1f363b1c7ca4be59cfe171478651d59cd23f447448e2b210a38048d78ced1e722cd46728d971786292c5d08d691822194c80787750a8622347ea909f0f72361485252059c0a102a8f8cd8b213938165ac8cdd19cd436e78e91c5988e47147e88e6921b6381437a841b1dce47c45ec8bdb17ba30bc61a8c95192e32646798ae31dde188c7888f47235e33b49028d731b2236346c38ef9063246ac60a8bc110aa11fc76f8fb10a461db45698011204e398c78d90a50be22ff48ea5205a3e22f745ed91c51fa239a45ec86f508363b9c77786231e2246bc6768f4719e6326464b8c95191e30d461790db23c6381490291ab17822f940af920110aa2f0460a8eef0c463d1c6798c99192e32546478c35186230bc5ee8e1d23b23de47d88fd3107e3be43b68ad3002207946a089c3167611fc8158e3f1cc63c6c7198edd20da3abc76f8e851bb2148c66a869720260c1c733888123a5480677592011c3a2cf46a7815f235e33b442a8bc1182a2b9c68f8ae308fe351476f852319be1db4569801103ca39d476590272056398c66a85f10d2e2ce45fe8c0b202640048e182150e223abc8528bf51bb24742900d1b11df12f968e28fd11cd247c467a8b591e45481e6a09206a3b730545f291daa30735848c1520793863aba902d1c51fa239a437a841b1dce47c45748aeb15ce2f745ed8bd317b23bbc3118f11235e33b47a38ecd15c633cc64c8c97186a30bc86d91e31c0a387459f8cd90dc60c646728edf1df23c1460886531d061dd47408e63091648143ca8a690592481c6088bdd17b646bc67686531d063c5c45a8e65159a3a04527848b192a323c900897d02b6261c9018e84a40f3bac8fe893b1946407c8588dc91a5e335476882d31ba23dd47a8829d172548168f891c51fa239a467a8b591e45480e77686eb12663a445d98f82a40330445ee8bdb235e33b43298e831cca2b347408a4f062a122c1d690330eea398c64c8c97192a30d46178e1d19aa3b4434b899f021a220454486eb2026480464a8c8f098a0bac8548eed18f2331a900d0350e22432c761883f206d47fe13282e3227547f625d843b227547ee63c848d198d47e66b18db304663cca7e9cc1319e63ae474a8be522fe3d8c5668d6f1d1641c2791cc97192a323c5ab8b81170e3c8c7e951f7992e3254647840b16b2339c8f9cb81170e43ca86dcc470dea106c77390db23e23bbc5e98bd923e5433e8128e93219d47d663f900ea3e7188c769911ca3e347147e88e69171a33328d9c3e92366439a8f7cdd11cd2106c1bc85bb1ec23dd453a91ed9ac63e3a8bbcbc3106645da7a2c653213d2e9e2998b1f1ea63a428bbcd6122ee434a86dd1c51fa239a470286f508363b9c5718eef0c46032c43e8a4b1dbe3c448d58c151782148c86d8ccd17b62f746178c35192e326467991af1e8e33b477c88550ca6337c56980111cc6399478d8cd51cfe267c76850db8c462c2c7a38ecd1df2436c5d34f119c023c445818afd1e8e33347668bd91e092c267498f9f05fe40a474990351f3e31a4861512d9782255c896501b982a406a788cf11199a2c247a38ecd21d93c465e98ed32251436e42a90da974f3b145d38bd717aa3c42762cbd1179e3c468d78cec9fab194c87a4fd39fa63f547888c371d893b467688f451cb5477e6c58c1317ae2f540c791af1d86) (q (ReplayFast.packedGroup 6 0x2e82837d06f1d1a3ac475c506f9e6e41bc1718d00a0df270c1f48d451676370c66690b1065a41bc7578dd9239a3a446e88a8919d62eaa810cdd31b8635846cb910b1d422eac4409097204232946cd8d6b1fd140864e18b3b1ac2335c8858db1176637445f78dd92042481a8f0cbbf1b1a47846c68d61177e148c07088551f624194569801103ca40246828e331d423ddc6509096a3c33b9491491e119422b4c00890091a0a442c75088811e3a425a91bcbbf236148d66278e891c56483c8d78ced1e72444c8888a4b174248ac7978b3d1a9e471457a8d1f244e3a9c28f4b779b162dda919ce65002248c642a8cdea45f310c67d522d988233ea915cbbf203548a642a8fb2a44b06646c2909ea44f3d9c72a8e8ca2f3307c42a917922fd313e6278afd0dea106c7738e8d1dde188c9138fd11cd23c447a391ab244a188c7a38f111d9a46ac587887d2239489e59a8c4ea44b0c6466c8d911df13b6676c84e8a447049c7df5221824e30f290fc8811d212ebe5d88baf04d9313e5c68c4f1fa239a467a8ccd16b23c8a90ec12705063efa90dc97d11023e2a90cca751f11336e25889b51cb13b6e7e88f751dce3b6c76f4c4f9d823a24715920f235e3ce48d58c4f19da44446cb8d6119b63a24715920f235e313c79c91111ac2365c76091a923562b8c67692191e3a471290cd20d06321b8c5d090231ad236443298c11213e1dd41d68e811e2e401476590272066122c1dc88b5190e42048858ea114ea1c445d78bb30dd6220487190a5219640447ac90e51b4e366c72d81a71fda2fbc246857d1f59336e7218bc306322e846b48d910ca630447418e651f3610e48694b9780563faa902c9a91cad3b8e78b8ee3213a00ac8334b779d8641560058acd1e2e3b8c84e802b20a93a3e608909e9f332f0c6b08a031f323a3a906d1111ac2365c8d48d8d18260c643718f631742408c6b48fd50eea399478b90e3159a22d46438fe91eee442c7508899193a43928bbc88122ed485659f893b17eb12ec858520f9e7245ba627cf39189e2f9443e91aa9f371dd47328f1719a6321c7f94f959f2a3e6c31f8ce097cb3ce48b75201971a47dc6668e691fa248047218be5179a3ce47588eb9210a46e49078b8d23ee33347348fd11e72380475891c517ea2cf459d8f2f23be37ea5facf7b1a3e2bdc5a78e9aa41f2e348fb8ccd1cd23f447448e2b1c0246bc6768bcd1e723ac475c91b91c8647149078bf5235648547978b3d1c0a2f347588eb92372347c57b8b4f1d35483e7028bcd171a47dc6668e691fa23ce47588eb92372380468f91c515ee2d3c80b8a4b1bf6477c7978b3d1d352f969008e43171a47dc6668e691fa247145f28c15241e3dec59a920d1e7245bc8888ec5177e21548d88d1f15ea3ec45d081e5167638cc9018f2f1a9e3a6a907d20117ca30547218b8d23ee33347348fd11c0a057c3818a6905922cd49068f3922de3ac48888eb91ac23b145df8e8d10aa46c47d8906517422b4c00881e51ba62cec8048d051c66483c797893b1a8a42cc85882e3162a2ddc6ca8d871c4e48144e19207199613745cb8cdaa42f14cc60a805f08aa36448d886531c8a2fec1d68ecb1f4632d431c5215982a11545d38df5163e3b846fd800b074239d48178fb3127a11fc909d023151210848514bf59cd23f447844b77967635846d9910b19ae1c4471389c3240e332c76a847f15d62ba45bb84dd1a4e3f345d5520f9b1a3ddc8858ca1144a425c23f8ea120454836534920117ca390c5c691f7199a39a47e88b3522263ce48b78eb122223ae47628bbf1d1a3d9c7648f2e97cb48047218b8d23ee33347348fd117ca48347bd8b3514d23ce48b78eb1222246ac75c8d611d8a2cfc18c8e8d174242043298c110e223c047138e65159a480c907520d9c0a29a45f292011c862e348fb8ccd1cd23f447158b351e7245bc758911123563ae46cb8d611d8a2cfc7468319174235a46c8865318223c043ba8e651e2e2b3445a8c87210239743888e2721c6404437190231d421bac8728c9d1eee483e9078f2ea1cb405461c90e497cb2e348fb8ccd1cd23f448898f3922de21f48d55201971a47dc6668e691fa238ac74491c524022f9479c8eb11d72421470091af19da347c57a8f7b241a2f348dc8b4f17ea46ac5e084d7182a46c402f8dfb23b23cbc5a18e9a97eb3ae45e68bf5237148365c691f7199a39a47e88e891c563ce47588eb9210a38048d78ced24022cd46728bc3241a2e849098b8d23ee33347348fd117ca3ce49068ba11d623ae48428b3519ca3a347bd8a690f2a47147448e2b1c0246bc57a8ced2402485478e91c4a42b304432991c71e023cbc1d684bb16923b2c9088cfd050623ac5058dbb0e5242c469f8e26a42746c48d55211823a13c472b520f897632ea906cb8d23ee33347348fd117ca3ce47588eb9210a2cd467292011ef647147008af51a3e0c648d5920b1e5e353c5a18e9aa417358460f91d1240548266c38b36a407363466851d19786002c3b48e7521c218c46774f7ba40a32242ad8b811bd52f969008b8d23ee33347348fd11c563a2479c8eb11d72421470091af19da2f947bd8bcd23722fd48d58bc123a22e348fb8ccd1cd23f4479c8eb1182a2f0422a8fb103ca38cc58f8f2f15fe374475c8bcd2372345c70282c9238a2d0c90292031ac634d43fd800d1ea2) (ReplayFast.packedGroup 6 0x188c7a38ecd223a032c76f8cf31932325c6478c33185e489c7888bdb14d23c745258ef916be3fa489d4b5f8dea106c7738eef189e471457a918123c6347c5af91810dea106c7738eef0c463c445ed8f4719e6313c8e291e31e72489c5e98c2f18663b3488e80cb1dbe292c77c865310aa305468a8c99192e323c7e892011faa362c8788775075a3a047328e1b204a001c5278011159a48a47428aeb01c2126477689331da2483a5afceeb1a9e2cf474d4b17999a2c2c87f90fd0dea106c7738f3901963b7c5df8d971dde188c7a38a4b162e3be27f4cd69182a2e746128fd51b1643c43ba83ad1d02399478b90e31c3640942458007149e004456692291d0a038424c8eed12663b448028d1d1fd222646d18d9b1e320c1c7c14ed19da217e46d28cbf1dae3e5c4fc84e11e312b7e5b78b4115bd483e5e98f471d9a447420d8f7522a23394782920f19ea0b241288b5f1c2e34bc7a885051a013b4670d865310aa305481a91c3202636ac01589f9211a3b5c606884919bd2d7e67a81051a0144ee7758a071ece44ea913c6f508363b9c77786231e2246ac91386f508363b9c5e98ccd10fa43f2913cf471d9a21f488e5181989e0b248e28e691fa23a247158b3517ca3ce48d7911119da46049138e4317862d7c8898d611da239a47e88b351e7244445af91131ac22f94913918116f62dd47448e2b235e33b47608d1f189e400c7219111238e0c645d050039e5e353c18c8ae91742400c8408d3f0e22389a768d1ab182a21548328dd3140634d40068d1b16f12d7e7348fd11e72489c72191811d623ae45af91a9189e032c8118ed118e631bc63691d4a44f46047348fd1166a3ce48d48e891c562f948d78ced2222313c8e29227222648346758f2f246e353c68f8d4515d246f2906ce691fa2489c8898f39166a3a247158be5235e33b48888c4f235648349158f2ea30339a47e88b351e7246a47448e2b17ca46bc67691111d82471457a8d1f189e46048898d611cee2efc8e88e691fa2471479c8b35235244447448e2b17ca46bc6769181222639dc6758f2f167a2efc6b08c4f14d2057c9008c1510aa46c46528fb120ca2e840088d451a0a2bac57492091c4e0fa44e18cbb240e46cc8598d27162a2fca8e8ce43182a21548d891d11f6241945d0876d002239d43188833069a12f421c8d051e3647846b08d97190d47867978d4f16863a6a91bd2371741407680e85ee9a4f374c79b82c90e06332c76a84dd1a4e3f3469a80f71a0133ae60f8ceb23c2408a73bce691fa22cd479c91112302444c6b08d971d1238ac5f291af19da3b048d58e771cd23f4459a8be523563ce4888918122263a2471591af19da313c906922b1e5d39de7218bc306322e846b48d911822194c74191a38eea468c7cd522b94d22cfc6b08319174242043888e27197612ec72a8e8c9d93304478983ad1d05354659f811d1aa148367348fd11d8238ac90651819cd23f4459a8f3923523cdc7448e2b17ca46bc6769111189e09449008d150196408c43e91ab177e489c7218523182a215466f876d15a600447659027206239948c08bbf1d9146067978d471716292c69a8ba10ca6489473f9181214a17140d38833141633ec70c8179020a3c4c6d88e16a44f39a47e88be51e72313c43e91ab14d2489c59a8f391d1238ac5f291af19da44449158a4b1741489e9138f2e962f35a460a88551f622b4c00881e51cca194c6698b171cfd313e5ac8c4f16063cdc73b8f23199939de6278e691fa22cd2877cc150ca6362c8774c4f971a313a922c855178230547d881e520da3b740088f1b1a0a2b4c7318e291932325c6478523248a3bb464c8c9718f239dc34b8feb091a1f8466352458dd6394c7488feb1766197c7334c4f989e3f447348ccd16b239a47918cf4a2db22048b65243a00a326464b8c8f186a30c47128eed187a2ecc05890811d22396c6bf8d630e022f766cf908ca2db03847c5916d24512f6e37a841b1dce3b1487f8ccd17b62f7491ed1af19d948d666f8b97802238a47328e7f034e2e5a907cdb111de3d844339034989f47146278e891c56483c8d78ced246a48f47218bc11e7246a476091111b2e358460a8855236241948e88fb1174218c4419834d097a10e43b680111cea3b2c8138d051e36482464390a52482337481c524198e631bc0484c87a06240bc71f8ecb1b1a3ddc66b8bb114ea2ecc7568fbf247e40e46218c8708fe2fe4811844517de023470c523f98e631bc222523da226313c7448e2b241e46bc6768f39246a215460a91111b2e390c5e08ec114962e8491d8f791f6235dc3b690650872337481c4f2990aa30547218bc11ad2194c13685431d96403c3b6899319bd41be6bf90e0a47731bc6398d690ca6334c2a18444a467194c42a8c1517821bf47308e4f24661db473f82971e3148d66278e891c56483c8d78ced246a3ce48d4923b189e30548e29201189e3ce48d48e891c56483c8d78ced1d82333491a9111246e2e845748aeb1ac22efc6cb91e11e5e35148379111246e2e846a78b3b1ac22efc57a8d1f1b9221548328dd31e5141be914876d15a6004473a9005201243846828f1b1ba6482471390e307d23c748108d7519a641bc440921f01ee0b7c5d990391efe30ec6cd523b994a408a91ccb6f0c9e3aca652cf3922222efc8d8847f174133ae5df847f2036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39548424bdb9d22470c66b87c120ce35fc8464f1196e240028c0cb3d19752dde60c8b76989f1bd420d8ee71dde188c8e28c4f2302478c7888f3917b6489c7218b5f239646ac5e08b5519e63d1c8d88ef921fe2d7c8c086f508363b9c77786231e222f6c8e591ab244e471462791e31e722d546798f4710aa390c5e08c151f62079471991b11df230c46178af51a3e45b49228f771dd6353c5a18e9aa1ff11fc76f4b559c862f047888bdb1fa20b2437a841b1dce33345aa8b51161643fc7a38d6120d63be460a88551f6241940088631069a280c6828f1b1eea003469b847f1ba23ea476f51cba302478c79c86f508363b9c8e591c5189e1bd420d8ee71dde188c8c091e31e72489c5af92011ec23c445ed91a30ca630447418e810a420eb477f8e3f186a30cc6188c2f17a636447218fd119ea27bc76d8cd91db248647a5811d19b61bd420d8ee71dde188c8c08f1117b6489c5af92011ec2468c5e98d91185e390c66c8ed90ca630447418e810a4230c467a88372436340266dccdb243634028e5c6e31dbd486609382830aa63efa8d1cd911ad2390c37a841b1dce333487f8d971ac22f0c3298c1123463a0a7b0cf6116163d1c18c8ef89ec333346798f4706323be27cccb8b03163e646bc8ea099b70b742828cdb1cb23d846e8921896bf489c72186f508363b9c777918123c63ce45af8bc10c463c445ed91cb1836325c60d8e4317822b8c87f90fd1b2e032c76f88550ca6148c91d8cdf15a600447328e7f034e00ac66e8e5a992f33345e98c9719323d1c766911d10aa194c0658edf246b148c91a51cb8c461bd420d8ee72396188c58590fd1e8e292c77c51cb999a2f4c6798f471d9a3be4525911c96bf188c78886f5083646ac5af8ccd17a63d1c766887d22392d7e773887d21f9489e37a841b1dce3bbc31191811e222f6c5ce91e31e723f4462780e514d2489c5af91cb1ad2306c6c8906b185e30c46478c97193233cc75c8f8910aa194c72291b10eea0eb47408e651e2e3c7c5fd8c0d181240147658e93204e40c48198521002222d491492432382038412688111eea44946cf8edf1e963e8474a90e31f26364442a8653183639143ba8f1f236230341d68e9320663c5c45a8fa11cca00449148dc9159a36cc8778f77107e192438f8f331d2235fc53a8bb31ec2432c0ce82591d3237648468b149f273bac8528b3d07d234fc31c90b31c32378c61b8c671f2640d419091bea487471437a841b1dce46048f18c4f244e2d7c8e58eef0c463c445ed906b1f12490c7758d1f15ea2cf46a78e9aa37f0e1c8df4fa18e2248247488fdb1afe35bc7d08c5f18d242348095243983636447228e65002248a478b88b5159a3a0452783b9075a40cc71f91b1181230343ba865310aa326464b8c8f1ad22e748f18f391fa21bd420d8ee71dde188c78891c515c6480487890ef1eee438c41f9243183636447228e65159a3ddc878801124523c5c45a8e81149e001c24583ad20661dd48028ea109323bb449986eb1d22397453a8bb31afe3e0c7cb8d9b186e3d32921cedf248622b41ad8fd31daa2bd425085051ce13b567ba8d6319ae404453a8bb31b56432c58a4fd39a0233d258ad0371e313e2678e91c4a0d7364460d86f508363b9c66690ff177e3de289dcaaf1376404a8e5d1810dea106c7738eef0c46478c79c91cb23021bd420d8ee71dde188c89d90ff199a33cc7a38ef920d6460437a841b1dce43fc5af8eef0c463c445ed9227238a313c9008f89199a33cc75c8c2f182a30c48b691e319ea188c58a8b191fa62cec57a8d1f0e0635044e18ed51a4a3a6a7e9ce951fa60b8c6804fd39b0e3f4c7754f899db22d3c8e28d1f15ea2cec74d51cb9dbe472c87f8ccd19e63d1c23f8ef8a397188c5e98ccd16163d1c23f8ef8a0d7460437a841b1dce43fc6668b5f1dde188c7888bdb244e30bc60a8c3122da47148f18f391fa233d4627920115d241ac8c086f508363b9c87f8ccd16be489c77786231e222f6c8f18c4f14d247148a88ed920d23bac6c686f508363b9c77791e31e72471459d8c2f182a30c48b68c99192e323c6198fd10c462bd468f870302be3f4c6dc8d411386481c4298dd923962a247b081db1daa349474d506b9eea358c4b6906b167630bc60a8c3122da326464b8c8f1866188c534815f20d23bac6c68fd31ec6481c4298dd9239541ae76c8d811a0141a659d8d45127642c28e5c855182a472c42a8c15083612642108f4b017a41a46d88a751ffe02047b050699d220d8c4d08e3320d241ac8368eff23863ddc7c48f191e9a2c5a8e5cfb30022341478d91ca962f3bb46d18f96a2772f4c5c68ccc9db333947698f049db7370c7e88f751db23b6a5afc6f508363b9c777862323023c448d591e31e722d7c8e28f1d0dea106c7738eef0c46460478891ab244e2f6c5ce8b9b23c63ce47e88af5189e0b242508795227635a46c88c110ca63a0c3ba83ad1cca3c5c71f88b51d423dd48928cd9162e40346728c31186a3d1c7668f05243a12ec0508eeb1c6a2ce45b48632a43b354480f8f4b1b92487289dc6f508363b9c89d8bd3199a2c2c7a383191df144ee87f8ccd19e63d1c18c8ef896bf1b8c76f4b1797a6442c6668dd116aa2d4469b5227a302478c37a841b1dce3bbc3118f1117b6489c58b86f508363b9c8c091e31e7247146278bd31dde) (ReplayFast.packedGroup 6 0x2f9479c91af235233b48e28e4308aa017c90091ab1782305490b8c151782313c8d48c911926292c06591c91975485e9138533242e2bfc7d88cbb0eda2b4c23f8ecb20563e8c7319009204613e45208cb50a4625b48e18dc5012242ec72d8bfd0d2e21e2900ce691fa241545e68f092372469c75c51c5989e39a47e88f3923523a247158be5235e33b48e2905524022e848d58bdb1e5e3a9c7348fd120aa313c5f28f391d1238ac8d78ced174246ac5ed8f2f167a135c8d48f37238a324464992011496032c6a38cbb2046306c3298b971a023fec8104d019cd23f445e691b9234e3ae2753d227242e32ec23f90231d4e35147348fd11d1238ac8d78ced0a662cf479b8c151ff6410c6804ea7979a46e48d38eb897b7135c62791a91922324c60f88b721de32ec23f8a4b2046489c2998d8d240647640058769159a0e846068e751a0a2e9c5ed8fb2a0433404889c0e11f652e867348fd120aa2f3478491b9234e3ae281fcc7902b6171460e909d1d020c548c78cab198d32ee7588dfaa44f489c80b50559cd23f447158e89238a2cd45f28f39235e44446769055235632ec721903f1742406c79791652226408468f8d4f0a3e2cf457a8ea6a2cb2efc8d850219e722cd48888e891c562f948d78ced20363cbc7b38e551d1940fe6278e691fa22f9482a91ab197630547448e2b235e33b442a8e43166a3ce48888bbf23523cdc8e292011676292c8898d611f622b4c00881e51a0a38cc90492031c4e438c7978d4f15d62ba423f9023207e2bd468f8ea70a3d40fe72183e91a8221545df8c151f62004478d8d0515a640248028e751ac233f459d90b32366378c81f90211a02487c4409165176647347bf8c571b3540fe070903e9977313c7348fd1166a3ce48888be520aa46ac5df91a91e6e3a2471591af19da471457a8d1f2402215460a8cbb182a215462791a91922324c52580cb23922e8265dd1131ac2482c67e91b11f623cbc4198ba10022353c5a18d451a0a48247138bf319763a9c28f4bf384122fca8e4d1c9204532ee85890b30ef2340281fcb3d23663402687cd0524114726329923499fb2efc832501b977e406a82acc4f1cd23f4479c91a91d1238ac5f291af19da2cd48e28c9119260c64371887d1742408c88990551b223cbc67e8e691fa23ce418c8ba10dc639a47e88b351e7244446c88e891c562f948d78ced20aa3cbc5a48af51a3e324464991c918223b8c6878d4f1d4e2a5a687cd0f24223a347588eb899fb390c3298c111d063b8c3ba88b5200e359c3298c111d060eb471f8b49222246a457a8ae315c2472467e878f207e358465d92091c4d33f66a88cfd226623ac1418ec91b8e1c446e48e27203e32ec58681529a1f39a47e88e891c5646bc676865318223a0c1d68e3f1786358467e913311d60a0c2a98dc7097a43428e4c4bb1d1a3ac475c50559b2232446498c1920aa480a5eccfb71a0e3bc28f1cd7f19ad313e62791e31fa239a45ec8b8d19993d560c78f551b1a4722839d08d0ed146de6d3908c96bf225466451e3989e2f545eb8f3923c639a45f291af19da2d7c7588eb9210a46dc7218bc120e6343c8398b5f189e2f9479c91b7182a390c5e08eb11d7242145eb8bd5235e33b426b852319be1db400881e51d9639948988e431782148c8ef91991bf6292c80b51319e5e2d0c6fd8653247e39fc0d3802b19ba3142687cf311a1e3ac4877847f1bf5343e7978b431bf646c40659016a0e72d7c6278be51e7246dc7218bc11d623ae48428bd717aa46bc67691e31cd241cc5af8c4f17ca3ce48db8c151c862f046878eb11d7242145eb8bd5235e33b426b91a923c64714900852319be0044732913117ae2f548d78ced09ae30547218bc10a46337c0f28e331d62477c58f8dfb1496405a898cf2f2262135c60a8e431782148c66f81e51dba0044682876d205e370c68b8b4f1e6e2bd468f8d4521ce14cc57f8bab1512487c8e186eb0ff633ec1328d81231239cc7fe851f1b7634e485b8e9f199e3e8c6f184cb19ba428c7a08afb1e4d439e5259016a26337ec3298e7f034e00ac6ff50739e6211fc6fd91b10196405a739ce732161484e6ba8d7d21f546de6278f391d622d7c5eb8bd517ca46bc67691b7167a2cec79790ef1bf5410e070921f1a0e48a28dbcb5f182a471478e8c4f1e72343c7588eb9210a2d3c5eb8bd517ca46bc67684d723c646a479b8af51a3e2f345ec9201236e305426b8f3923523cdc8e29043182a46a45259017163e3b845d3800b074239d48179229127a11fc90950439e5e351452590170a663fec23f9023208648a43b680112386341490f907720e546de6fd865321de3cbc8db8d171cd22bd46a38a071ff644c43298c1509ae46a479b904324521db40088e291cca14847228e7f244a35dc6bc81a71c4e33ec873851f231237a469a8dd31d8e103c2668f8b17d240d2898c0cb1e6146de80b8533236e420489b918522623c046068d7f1ac6389c3ba83ad1d02399469f83e9205200447fd9229208648bc12686490d7a0d7486f90c31882310c75e522fa01248bc9168e2d1fe62e3c6f190b31d4e147a877c18f21dd410e0708d009ff7345c5a78af51a3e09945268ffb207e42c40928b652085343e6278f39179a46e47588eb897b722c45ed4b5f989e2d7c6878f0923592d7e6278f39179a46e47588eb8a44f)) (q (ReplayFast.packedGroup 6 0x31fc34b91b69e03056c63c82b3198d3fde7fb8e1f1ede3df427c8d7f1b4a335c7dd5135902248a287dc37106ce14cc60a8bc121f642fa57fcc1517822bfa87dd0fb0eda35bc89a521f8a66487a82ccb7d223d3a5e6b58e96a3cb387441f83d523ca3f0a7fecc7d1b463ff2701cc13056643647018fc29d2f1da474b8bc9978a2f24808505fa0be4164114877b0cfe37128fdc15b23f52fa662290950ed22c7a886cbcd1b1a35848bf910c9f1731f46d59088a2f730548bd503b988a40ea763c43b19c947de5eb8c2719d945a61718ca2a0772f445e7903a971b14cc7aa4d819a2e09946c05217971a485a884cb59170e2e0488450e9a1d241f25f6d0851c02405c43e91aa97d722040708c1f1dca3ddc6fc8bb70ed22b348068d05178e3a427c8cce320323b126fccc1f1bf23e445f58bed22d23eca6fcc60b0f2639d45d44e4b977e0b7c7258f8d1afe182c3c98b8f1cea300c6774ba9988a425426b8fb7180248a288ad115189d33fe6228eeea18b46ac8628cff1752309c6fc4f7f824e3dfa673cbd5179e3b4e76990c498931d940c98d671b8d47ae5b391eb1c093a766b58c3b18721db40f290391b32369c74e4ce5a1da3b146728f0516fb2f5c5ea923c970b2e145be8c8d189237c27a1d01923553c3e78d904909d63c3a702cb5916ae2e045c38f431c09330e7fd8c8d1926330a7a1cc8919163d0c6734ea39d4639fa872ce7b177b2e0c5c490f296a3401c7318dc510f13e564a782cf1f292d4e5a98b511ca132165ab8c849a331fec68c8f50990b313c61b8c851d69372e18c91aaa4273d1c76690c5063246aa887ce431b22443a7aacc131ea9460e6eb91829ef330547bc4de79b5e37746f34bff97fe484a57dcc1706d62bea8cfcd55038e467a5d5caef175546ce59e91b29a47364460d909aa1af348c86b4bcb979631146e550e39792438a6b3cc71177a359a6e2cc71177a3712584cd891611464e60d91929df736dc77d4e4b9bae392a8a0cc1122813ca67948e1ca477304491d5159969245628d2cd61234941965df90649a07306c68150bf982a42fa74fcc131d3d3bce37e8ef2a3cf0cc48f350219b464082729c5231ca547ee60b91fa99fb358467e4c81990247dc87251879836461a908caf1242141c66c3907095ff135c57f51d9983e47628e3d1f7238d475e5e091d69cc330747304bab9a322eaa69acc1f1d09466e68c919a9fab30447ea4d5195e235428c7cc1d231d34b621d8d2c989b30446264e4598363912615cb3d1855455e60c9156a1eb306487a517f982645fa8bac7bb22e92e8e60c90f4a23f2e8c88f51f3a3e63fea77ac7b11ff1465e8cb8f8ea18b43147004efd978e2f2477e512b9ac210e489552179ebe485c77a50eb989e30e462090ea9bd332147af4e05989e156c7028deb0c6e339c61d8eb49e4f3c9c8dc8f471df13c9e57e8f471df23a32627cc45189d3d062e291de9bfb35240d18dfca127424c8074ccf99e23a427fbc9470dae3fda5efcc111b0a2f7a8afd15f21bd42fe5e090be9d3f063c5e086bf23b13c466a490b29a4334847884d39832a3afa779cc2318f23bca5d2ce3710821eec5d2518996e2462273dd1f71cf53d768fb8e7aa0fb47dc73d4f9ba3ee3e6a67fccff20f932168fb8c849def47dc5c68ef69deb47dc77a4f0d9e1a3d72874d0e91eb93f768fb8fdc9fbf47dc7ef4c9ba3ee326a7f7d1f71fdd3fce8fb8ff29fe347dc7f85039a3ee40e280ad1f720293f868fb8fe0a01b47dc8064f5fa3ee3d7a673cce71eb945f67ae8ce722aa3c348be8cbca2332b3c88c51f7988a47da7fec697211934266d58d089e6b3c5c79a4b5f98f22d7a739c27d215146266aa8309077a3aa2903cb3b240d3a9e7538e2299f7216c32f8e1e97571ec48cd50e79ab62db447a81291d512f768028bdca3bf364484d514f9a3600348a7513181963b7a8a7cd57124e453a586c65b082a3dca764cc1f1f6544ce85483d5213140862b38d951c4541de0bc91529d9f30543298e7ea3ef47dc6278ecf20ee47dc6278637186e2d5c75a511b96da355488d4adf928a2b7a8d4cb3b0612481a670cd8f0e3e3a1276bcc771f913cd63b98e22a1b3304c86c5049a0923cd46708ed69d4b38045d08eb9210939ee6428f5e9bdb3a348428bd717aa38045718ded1cf643bc6764b0595fa2c1484291b91c0237b480d8ec4988741d46218f3e9bef2f045df907922232cd479c91109ebb102c7ae4cff90ae3b3467f8ea51bed2eb65d691a89ff72d6466e8f5d19ce102a7aecb57188a3d746274d0199623ab279bc87d23553a9e846859297b73b9c5258eef0c4630b480c831923552e867588eef1dd52ff65d98f7b9f06261c7334e059ef6381265acb572391408e10f86231e8d472673c9075242f30dc79f4d7b9af6335a783cf070c713f3680082151d5d2dce2ed89ef1bc62dcc8aa507f9e0e09b28bdcbc123ad397e6d28e5e96e72dcc743917b1bd545066c29140a3cf2efc60d91e697472e8c83f8e00985734fc6154c4f988e313a83fd07f15fa46e25bccb791f9948064408db31e65333660c8d8d21ea3c5c45a8ea0a0ab002c6684c959782148c7db4c4f989e325482a8b8d199947166488c930566331c46787e1202546ce69f91b2a35f306c42a8653172e3ec2734cc132405415682a8bcd1cd23f447158e89189e32446448c9315c6) (ReplayFast.packedGroup 6 0x3a147618cd122fe18ec8aa8ff321c630e46378c711882334c5e18be11c8640442628da50a4a108c44c8bcb1b36397477d8f711f0642847c28eff20522ecc7c390c29f0b3e1465f90349c830eb45d14fad8d5a43627c1d02f1c7e31246628a371d593bee1dc848b1df63e0c0938fac9a9b353404980fb1c2d32666238c9900162cca820d0ef16f92ef66b9909aa29b305c6b485c51fce39fc5c4c7d719bd43d678b90f497eb2d245fa4b83a2aa3dda82ccc47210a380482c8b039b1a442c7488533223d3fde6c68c029a732d345b78d38a397350c3f891ca9773305c5af50d39786434a744cc471d113b1e6238d49169246fc58c8ec69abb35745e28e5c9abb311c73a8d5d176f2edc5dc8fb09eab049c3408c4899d73a545d0909388764602648cc471e8e3b348438c911df2292c9224c91988e4214700901710fa46aa645cc4718da322c63d9066a14726e455591bc9abf311c8178e7508aa2f3467891c31abe428c6498c9120ce42443e0810d175233ac8494d5f9c86049c7898ceb124a403c62484211abd3fa677786231e8e3ae466d8ef91d620f147f44ec9988e2fa470289ef08aa2c7c0058e751dc22b346828ef11d9224f46e48dd11b5e2b8c5708dd5162236cc6de8ef716a6311c5f48b1f159a341477891050dd63b8422a800b1cea3b2449e8ef71d3e38144f78c131f6230346e48dd10a663d546d78f2d209641847a783a1162236346d98dbd1bc646947fb8b0317062e248a68bbd0802290427e8e25208237747204ff79bc6063c7af84551fed2d4e7438b531f8e40742004ff79e7e43940df85dd18c23fda7e3ce871626394268ccfd11dce3dd489290791aae346261dcc13173a2e6c61d800b1cee30bc6bc8fdd24363fbc63d8fc69dc7311c6098d8b1dc639de005915ca457323464991bd9bde37aa8f5cb6523d548de5ce8b9b1b2e3f72675ce43241b0ddc32b9034a3ab347c57a8e051a9e2cf474d5003887e18043da4ec1877a46725bacd1f15ea38146a78b3d1d352dee7778622a41f32246488df0a157381448190aa9da331e437e8cc89fd33b7c79c4ffb9a9e2d2c74d50f3a1e63fea5decbbd1ff543968728ffa974b2d645d2517d96b245f25b9cffb012a060c5b94c0b98163fea880cb59220142be8578ffa97272bf45c94e479c8e3fea71acb5922b545568aa8ffaa2d72d648b54df196b237c26f5cdeb1ff538de5ac8e36a207440c7fd4cbd96b232f290ecd612021344e0458d12962f18ec60990a89ce7360c73951cb9aae472a8dfcd49169242da660c69f198222ac7434e2f8ce6354e6a98e2e990b2f0c80751059ff644146428f3f1ebd2e7e5cf90851c0246fc80b4ed59ad230647f34f15983e475a91ec5231ec92c1670284a115ea2da43da4c439886445462090149bdb2c146f64bbb97762ee41364e2b94064342744ce891c562f9491e51f99e2a47e27e9ce8109163e027cbc07521192fc65f891651e2e33d258ccb19216d31a66ca81451c452c6658c90b298bf38ec67651bf90fa46aa58ac1bf1fd945b621c916ca197421470090599d8a4162739cc131ce5451613e91449f27358472e4c6198c6318481a4c5398a63a5a902caf1106e48127d0c5dd05de387a8e9cd61177e307c742800b159a39d468291d31f61470659c8c7920022d2c78652439c0a29a47b34c0998fa1db456981e51dba3da481c899b171d3e2604a818323e543ce04a818321e5323e6c4811f1ef9408681086eb028a367a64ccbd717aa357264bcbbb176e403a90dc54d1826429a67acb9b173a3f725c7cda7096a2e3a874d0e9242e467c6428f3f1ff644147af50df98f6086486f9089096a33d266dcf471c0a057c75c8ef9240e3a528c0ce0514d246028fccb9d1736442c74891b90a662ec477c900d0eea3a3a5facd3f04122fd28c8cbc310664642799cd8d182635845e78d971ad2194c7418f631e6647e43ba83ad1e2e3c0c190800b20223a149018c9d19013cce6d98f32a4333cbc79c91c719753b666328f7c9db73c5c00590a89f1701d47c54e099b1643647048c4c99eb246c6cf4bd3a11e259258dcf2116363942601cc1f1d093f1e16f90dc9f8b3f146018fc6a2831a048a04c33983a298c7518cc8986b305461a510f9022443a61ac855177e3ec28d1cd9318993d866c790d8a30722548c14fa9870a30746644b0d96822c3269bc297183a12347e1506b9b16307463b8385213a3c5c740800b062a42a441f8fc2989f35848884df7988a37da621cc43189d2e5e6228b96a46b311491a5111988a44428e4d1c9189d46be62291ae996b32d46274ea5988a3a925d0cc4517412f6e6228bdaa277311489d5233988a48ca5f2cc4517c92dde6228b769dc731147714df5988a37d259acc451669469e62291a6a12b311484a4c29988a30a273cce79189d41466229050a0eb41d46274eef988a3bba7f5cc451fd53c666228f18a02731148095067988a419a628cc4518a13f666228fd89d6b3ad46274d5d988a3572805cc4520153ce66228f389e5f31147975245a032372a8b6cc7f171d30be0c790a698633b8449e8ba6a1ff3ac475c8d1099e721546f39078a0cb359407b906496ab438c80851cb924e3c2a8d6ce0123562154700901719fa46aa8c8cd6123223a0a897cc11225d43ee6c390faa45b2f048d84e0f852e393c7078ecea45f2b4c731877aa36f))) (q (q (ReplayFast.packedGroup 6 0x46d2797cc47204630547448f391e5e215490c8ae1188e43bc65d919921de32ec79886fd179a3e2442a8e431676363468f8e0518423a140058e751f622be47588eb923722d3c74d51999496489a570d111177e406c65d8fb103ca38cc52592271b1a474c734818323e5486680e8c47190e3cbc90c8c2520463a2442a8f3915c62b8460a8daf23323ed46e48e51162243bc65d8be500161da456683a11e9e39d4830904f20963cb48298f391ca2408c74490ef19762f945668e8b0016418c82d8e33031e3ed442a8c1506e20fdc6c18f9f1fca32c48d28bfb0c72496c57251a59d12394479c902321de32ec5f2800b1cea215460a8fb0a0a7389c5259207244e37647d88ba71862363477085331eb62e346068dd11baa414c6f18d631afa14cc8d28d5f00a63df46418cb11d7a31047a64d5f9abe1b5c62190a3215d414e829866d10923892829d05315462d4c88a5031a062470c7898e18a4b7319c4e28e189ca3311c7da919920463a2442a8f39182a44445df8e51001639d47d84e51988e406c65d8bbf10aa305452592271f62363467e91d31cd22b4c00881e508a632848048d0520da425c776814522153ed6623919920463a2442a8f39182a3cc48888bbf20363ed465d8ad3002207948048d051c6641b452592271b1a33f48e98e69221628946509097028a3bb2798cc1521de32ec5f2800b1cea48a25f2cc4717c94666623921920463a2479c8bc12332311c8118bc11d12215479c8c151b92148c19887331e62311c8778cbb17ca002c73a90be9e634444798800b1cea3ec2798cc47190e3ce48118e89203632ec42a8c15175a292c23f92271f623cc46c68cfd23a639a4569801103ca374c6508de31a0a41b473d8eed2216106c6218dd100a63d2c72889171cdd46668cc8c4719ba3c745e08855182a406c65d8fb515a600440f28e75200a398c5c58d051c6641b48bf90e31496489c6c68cfd1ac2474c734912b22163a744198fef1dda31c463686eb1b3a258a8ccd11121de466465d8a4b244d2f9658f8a4b244d48668118e891e72390c90c90ef197642fc62381e51c662c7c5259226a433311c8118e891e72444480d8cbb2432292c913515f99ba002c721915d243635e48af8feea433482c7588eb8a047408c90c8e05188e347c5f291ab15da2d246a78e9aa43348647975023a0463ce492d8cbb189e311c74492571e72496c65d8c4b1e2e22d47848d911bea442c8884c4f9e5e46046278e26a4b7311c5f28dca9e13311c5f291ab1e12311c8118f391d12495c6278e2723023cbc6fa8f3322213c267848c471d12495c92d90f1188e38145f291ab167e2bb468f8d4f1d3543c67978df52142444287fcc4721fd496e6238be523562cfc8118f3924b6311c66e8e8924ae312c740831507723c5c18f800b075a40bc71f8775200e39943298c111b2235a46128df52222471c6b08e851ace43c49018ec3210232745aa525b9e5e496487fc93b21fd49668e890b11a924952627cc471d12495c6258f17116a44dc6279208a047311c66e8be51e723a24811925724b2496c7978c251826363459a8c4717ca372a59accbb1ad2312c3298df50eea0eb478b8e811cca43c459a9111200e38fc817800b063e0ee418a90e323f2471c6b08f331c82480c7618e852022359c8408c9d907e131464e8a3b17663fcc7768c811d5a31b48728cc7199a30f479d525b988e46ac21d84bb1a223ac475c5259988e2f948d58f3924323cbc21d84bb1a223ac475c5219988e390c79c8e8924ae36f490c8c4717ca372a90cccbb243237d488852579e7245ba92acb81170e440a74cd1e11b9a3d446ab9102994b32942c28e98a3f336448fc8f449deb38145768a4d1a2e3bd28dfd1d10a7246fa905cc4719ba390c70e90cb241636348e98daf210a35846d98c13186a21548d6876d002239d46508ecb1a0a3fbc66b8bb1247d38ae5e18d651c55321663c8c8496ff346c5bf4bf794162fdc35550df98b2316c62b917321be01c47dd520fa41e37ba849ceb10c46362c6c28eeb21263a52929ce051a3e2d3c5798e9aa4a333748848f0c962f33740058fad031e2c5c7f75163969e458a769cc471da5493e6238bd1179e402a735c85b1cd549360659018a49736847be516f988e45bc913887d235549265e088550662337a923c3af1c093c8e4818e04990f27bc70251e185923812693c4a11c0932960728e04a3a329a47024c618e06381280ec15f1c093f1e1288e049f0f1e547024f85978a2f1c7c750a1a03639027c1d0191b953dc62918ce09df706fc5518a0a97c3311c8428e0119de46aa8aacf4f1eed33865e09230a04b11540c78a0a9d83194c73f506f88722f0c742915f20de1da286ad1d71b95457e63f8bc30872457a661cd8f0c763a12865cc47219543966ec865321ca002c78b8ba2a1cb311c6498c8d21ca106c7738eef0c46330c1d78e41215e35943298c191b16365c6b490d518963a143ba8f1722fe33346f18b55116a34f48858dd11f3a350c7138e951e723ae476f86e31bd943566498c8d21ca106c7738cc31aca194c60c8d8b1b2e35a48bf90d5173e3ae47588f3920f22e8c3ba8b551a7a3b0487550d598da31cc6b28d971786280c86a4e418ca639043298ba319ba3a041dc8f17001622d43ba90051cca40bc77f902d204a37843298c191b162f346cb8d6919c2) (ReplayFast.packedGroup 6 0x30226a9cd531c0938be7178e04a38347047024d139a263812586cf2316193c9e6238f2697d7311c5f54c2ba3a230aa673cc4719cd2fb66238bec9753311c5d44df9988e37e25f4cc4717d12d6666e8b5922b64582909cc47242539be7378fd0a077311c81d4ce5988e3392688cc471a2137f68e88dfca2d347448b44d819b023812690cd211c0933ce6799022974b33745d2514fa3c2453a8ced19d1c0946268c48e04a2334464702519fa33e381288dd11b1c0948e67919238a1cf439c7024df7988e37da5d5cbab1c092e5e66e8c47172d37b66238deca46b311c66e9234a2fb33748be51c5988e31148e24c2d988e30b28d7cc4719ba46ba913cc47244d407680e9206a2773374623913a95bf3c8c56f4c0ba3c2302a8d9d1d1236547fe62391fe9d373a6c702519ba3363812919ccdd188e48ca5bbccdd188e2dda8fecc4723f948568e89214a4233e1c908511d988e4472876cc4721d935467c38d50a0d34744834518ba3a2462a694cd291c0945668ac8e0497272e4c7024e3599ba38d284acc4721292de68f08b7899474744651501f9f0e407a696cd2d1c0945468a88e04a2cf459c7024ebd99ba3af28a5d14b204545ae66e916a9853311c6145153a3a2454a7d7cfaf1c0937c666e8df0a0a3311c8284ff99ff238127bacf751fa141e683c90229cfb39f48114e8d988e3a3264dccdd19353fbe66e8fee9fe333747f8503999ba40e272accdd2029396e66e8ae31cb53fae66e8c471fd5404e66e8c472025419e66e8c4720cd314666e8c4718a13f666238fd89fff3ffc7024f4b9e963f428ddcedf2045402e623900a9e0b311c7825085988e4212843cc47210d332e6239128a1ef311c87b4e3799ba38da709d2471c25445e6939116a00340047024cbd99ba32f2892d12520453abe80e8eae9b9b47846e64c6198c2332a718d1d11c6142e68e890b8a16f474485b50b5a3a242d27ced2471f3942ce8e890b2a16347448584b619a4e099a5f9cd270a79486669387b4987f318461f4f51a3c23d42743cc871d0d385e7e38e169cb3321c72c4e49a48e3922785d2471e1538f66938e3c9d673c8c7594ebf9e463afa790cc871e413dae6438f6a9d13349c21f4f739e463dca72bcf871cad39c66938e70a0ef4744880907697332d5c90b4f359376468c6c987831e69442666e91091e193aa66238cdd18da31d48094ff399ba31bc1598ff29f4f38148118ef72392495420d919f1f4d3f6e2998fda960f33746368c771d79383e42a8e0e99c3056c8fd8b0719c12db67028b6d1c3a2d0468f84ed15d63aa45738b639a5e34cc5b14e399e463afc5cc8e389e5f1d247fe4fcd988e337432f874918a148167c392049fa33f44811510199ba44044238f0c975b36440c5877519ae2ec45d15111984231e466491550629408e81191111c862f045d691d1188e337481191111c862f047e68dbb1e5e3a2479c921910aa2fcc6238e05204644447218bc11c3a2bd47978e891e72347c6a78b61244e46c465d8b431d352fce85890b916962d0c65d8f791ae6364c91d92331e1a2fcc71b8cbd00be46ea888ce051e5e2cf468f8d4f15ce3a6a794cb711d693f367978fcd19ba311c7978d1f20463a2479c92191e522c9c70e8af5224e390c6399111168632ec9199250a223381470e8af51a3e353c74d51279c0a353c5a5912697e7311c8e88e8920463cbc79c921917e642c45a59250975b311c8118e891e72390c7138855182a3ec40088e65175a311c744911120452eb69138f67149632ea7b3cd851c89444668790fb22212d86623891f140e34447588eb8a43334fc90c8e269e53408c79c8e8910aa3ca45b090751ece2eb472183311ca92eb67028f2f167a347c6a78ae71d353f3659e8d4f1f993d9e80e91d1188e408c7978e891e723ca47b38b6120ea2eb47af841b1dce30546da8aa30ca62ec465d8b4314963abc575847f244e376482191b5230230ac49291d5203a41d48da8c15208636e43b68ad30022079473a90331a0a3a44190835d046643248f18f19187232346498eb5235242ba78cccdd188e40146f18855182a3c6483d8cdd1ad62f0463e8b8f181e326c91b84f91edd41ee83d8d9f211a2ce45828dd316263fa467e91b8a3ab49248ea907aa3c735e48f151b599ba311c42a8c151c862f04924876d002207947658d0524823c646b58c7d181e35ee6b98d7a9cab30546d78e4304da2f04765876d1caa2f825b0d0231d1221547978c1516c249448da8e8915f22a8c79f4af99c0a3cbc59e90231d122d849288f2910aa347c6a78c1516ae3a6c8e48f3f15f220442468f0719dd46d672191b515463cfa8dac26d1d961db47274b619a9e2d2c7e6ce051a3e2b9c74d4f679c0a408c74488551e72347c7978c151c4e0dc47b38e1d1c8609b457a8ecb0eda393c7fd92509ecf47446238f2f1e72389c74490231d623ae47b38f2f167a494a7b3cd1123723d9c9138d0f986a3584687801096c7381480e8b6316c23f32794d1d11e723a2479790231e522cf48d98e27243246d492990fe9e53311c79c8e891e5e408c7218f291a8e3514913922d19753ca670290231e5e38746c08f391d123ca46cb91b91d623ae2794ce05188e38746c08855182a3ca465d8b43236a3ac475c8d11237208247138c3506e241fa90ccc47182a351c6a29227197644dc5f851b5a3a2)) (q (ReplayFast.packedGroup 6 0x467c5b883bd2376400c24c8f551e952d8657a8dd32392453c7ba8b6516d239c45b09219237637242ed8dbf12da3dfc7a54dcda0f210e44198a03238a37347b69039239e3ee481c8b91182a471471f902b1d96432c42a8523208a106c7ba8d1b241a2ecc5d88a751cde38545d98d6b0d2e315470885c716a9385670a8ccf1cc6171c4cf901117f2301c31c896319722eba667ce111b7e3a642af92549f733ee463c86fd1f9232b462b89631b8a3ef451b8bb3199d473e6d990cb223e30546d79085235a10e461a876d1b2e35845df88551a1e2b4c7659027002234147b690391b9a07948e28a03239e447c60a90cb186a1db46d98daf210a46b421c8a031ba640e45c8904508363dd41d28d1b1d32131c92a51cfa376148c8e78f1b210a38048658bb3176247345f786971c2a396c5aa905717f232cc31c51cfa386478c8e7901298af315c6ce4baf9f7a3712906d1c31d22404c50a920d19b93db66498cd3214a35d47b68f589b9b447c6cb8bbf182a432c61a876d15a607946d98daf210a46b421c91c5140620cc0088d05204e3b2c6e98e291a1e21546b08e011b2a335c7c98bb31762374437591bb1b9a2fe46398b55066e368c1278fed1cb5373688f8d97210a380431c90a51966324c66e8e5b20ae3764235904508363dd41d28d1b1b9a3d446f88d5b1e1a47245a0855723d54716637873f207206fc8098cdd9ad631f46074e3da1963c746d98c151b5e42148d68dd3161603dc71e907d083538f671e8f7497af494457a8dd316de411420d8b5716d238f45b08f750c9e41948e450ab928a42ac56f838324a93ee67dc8c371bb20442781ce431e9a447c8658daf1ac236cc5ce9085182a215461a91ad1a1e1db456980111cea38a421c8f031d96409c6828bd71caa33748e28d9519ae2ecc5d88baf17f248dc19b8da3049e2c548094baf97622ebc65b8444a38b432c7a68eef238a305442a8e43223e36cc6d79085235a20cc5018fd71c3a18c461a876d1d963bfc008904b03ca3b748168bcb15a610e4687902717ae395466e8f5d05663f244208caf195232b46788bf714762ed46e74f5d9a0a46ec5df8d611b2e33c49288a3b19ae35d48078b271eb933767a6911f219630d45698e431b6630546d79085235a10e4687876d1d9621548138bd71caa079476e80111a0a38fc70e8631069a3f5c25e8eef238a46ec5df8d611b2e3a4472e8bb3176235d48078b271eba49441598bf71f92371c66e8caf202a31fc6508b509ebb2bd468f912708fe44b65d08dfaa38b390c70e911f219636bc6d99085182a30d48d691c500220d346e88d051d222ecc70851c5a196447c7218f990a4638745df8daf1b66365c5ce9085182a215461a91ad1a1e1db456981e51cea374c21c8fd7069a3c0c76590271dba2f5c72a91c5225a387457a8d1f161635ac8078b2724a22dbc8938eeb19762d1c7ae9001083634cc6988c5f1ee944b68098aa3060e470c0df8e11088a1bac2e38bf91c2a48da62fc00d1ea13d3674690851dde188c86590171e9a345462f8dfb1742351c48f92431c8630540658855237644b462f8f4d210a380480b8e8d1bf62e849218c152196390c70e80cb23763dc40f28edd00223c6c3b690271d962b4c68f8af51ff621545ea90cb1c863dc40f28edd00223c6c3b68ecb15a621548428e0106e248fc7c086971cb647ec9284bd597aa47ec9284bd597ae396c34b8f80a25b385c2c088ef1d2a0dc489690451cdd2f5e64990a524813e066e88523219638447c0830717ae404a62fd0851496405a5ebc8cf24a13d3684290171c0221f48d54e11982a148c7088f709efb22fc2c98e231efa21147a64e459c8a2f5c5ea8c5e9c8b43145e88bcf18bd41065ce8b9b1b16410480d8e451e3e3f8274bcda31d2d2f868428e0123562f045f0521d9a364872861c6231e8e3b3290ec4831b9948de5ce8b9b201a48dc90e4df3a30237ca65fcb0b20f9408600382191b46159c63a902121113eee2999034998733446619038a33b0ef48ce506b98420e1463a91f10eea3c5c740909300160c548548fc3196e41ac72a50938306025472a501f906e407a913c65318222e8c84f8c4b244e3b9c822841aa44f405c8428eb9244e34ec777862321263bac90a90f71e8e3b3268ed1ab248643b2838cd991ad2364c6d08b54a2c7353c77591629dc33f74812900a9e6b369479a51fb8fc247ea86fc297213141165ab9216a0bb421c80c924322a6281c8765023967a21f481190f70976328a811c43b19b234ec85b4f6f844a3dba898d1312045316e78b88b51b22442a62cccdd18b2316c62b8d6b187230dc6128d8f18263a140058769159a0e847198f4f1d2e4174822904b1e5a25e47be8e23108a437c6c78c5718b6304c7428acd1e5a388c7be8845184a316474b8b9d1ad61da464b8c37028a2f747708cdd1ad630e46b0912b16aa047c80a4ee1a01a3b846588d9518263a140c78b8d22aa2b346b780671d1641c47a680071ef9437e86f9015191e32c45aa861b17ba34747dd8bcd10662f0c65f8fc1201e22ec21e90c3241a38727e3cfc71a992fd68e88bf49e473c8c69c4ec7a3a23b1a68cd0231c0a358c58582c91a3237a420d51e1a046478468c4ee399ba3b8a801cd272005321e6438cc09637321c58d4ffb9ff6381258cd1d11631436e7c390da9e2347447884c0999ba) (q (ReplayFast.packedGroup 6 0x2bd48b291b9149a39c25ffd1ab19b2345e80f8d10973f44147a690cb210a2e7c68b911f17fe459442a9187202e032c8dd4bff9e9a2bd47778d1f210a38048d58bff1dd645bc68b911f219636446b08c4b1e2e3a0445a848b1d32378c5fe831518f234dc79f4bfda4a21b8c72391bb0dd624cc5fe8f8e9d33432c6258e81062a30446b48d17223e365c5e1877519a635846c88e99169a494437191bb0b8a40fc8fd8d7b1f353a668658c111a2e26a4746883715fa36dc77786231e8e48145908e871ba247e25cfcf4d210a38048658b9f179a46e474c8d91245a33648d54e99a19611547a690851c02405c74c918710fa46aa74cc0cb23752e7e7a690cb220a421488f8d9717862e7c88f8e8d182238748428e0121962fc48d58aed203e411445e841b1d3246ea5cfd017173e2d1406591ba9af746dc8094bff9a9e2d2474d4d17a19642147008bcd23723bd468991ab245a405a8c3c6531782461c6b98b458ca630447818f709d33432c6258c5b12da3dd437592551aae346c6e88bc30eea35845758f511ba643825c8cc0b17223a62795cd21239144165ab91c89e0735a45698cd3172d42ae5a090aa9e9b3d3478191051e562d1468b8f03168a2f048658f4d09ae3cac8828eef210a11fc52591bb202e148c2998bff1f6e1db4569801103ca34148f18d7b241a1bac87d918924a943ee5e691b921f63bac6c091c8a1f7432c29984d71782148c7db80111a0a35ec8f18ad30eda2ffc60a90fb2386334c71390131a8231f434b908f1bb2285446790351b6a3abc5a39250a41b387460a91c319a6404c9068c7d0d2e423a68bcdfb174237445e691b91a2e2c4484290bd15d637445e691b91a2e385c6c08ef708363e9c7ba87fb1ea2356c8e44e17979a46e470e8b3d24a542f680b90bd0196351c70b91bb1b62421480b90cb09ae2f348dc8b751c3a344c8bd876d238644527d3c96d028a3e9a7e0cf511ab647225bfcdd10dd625b45bf4d878c9e391c5b78ebe968b3bbc8428e0123562d148428e0123563d345e691b91b0e3f025a2ce1d168a3bac6e58cba9e5742147008f2b23763bc479591bb1e06432c7a6908501962bfc80b4ef18dc646aa795cf0321963d3477790851e563bc480b8d07210a432c7a68f031e563bc480b9105179a46e468b8af31622292c6fd8ba122f642f40088ff922a2374c86482d32092219c70850c99a263dd477b841a9a0f38746838bcd23722cf49294d079dd6292c65d4ef189ae3bc46838c949e573bbc8428e0123563cac7a68bcd237242147008d8723553cae7e08e1d168a3bac6e58cba9f83421470091ab1e9a2f348dc8eef0c4633ac6e58dfa9b0f421443e8cd91b0e405a882cf0321963d345e691b9210a38048828fc111022bfc8d58f2b1b0e3362795d0851c023d348828f2b21963c0c7e0888115fe46ac70e8bcd23723bbc3118ceb1b9637ea7e0cf4d220a432c2998f2b08aa38747818bcd23723bbc31190851c0246ec7e08eeb08fe37ec8648f4d179a432c8dc8f03220a42147008d8721f633648d550c99d2a33ac61591ab1bc62f041988c1515fe2ffc5f0832106ba08cc3b68ad30022079473a902b200a398c6828d7b19a6432461b8aa31b3a40d40588dc519aa39b401b8fa31d7943268199013219231f45c78cdd1d7a47142ae84f91fe93e8e02f8fa296ff2dfc7ba4fc188fe32ea882d085202e44148428e01202e21f48d58f0322f63c0c4be90851c023cac80b887d23562f0470e8f4d179a46e468b8af31dde458c5888d1f0eda2b4c73a902b1cc6182c5258dfb17422cf485e918b1ff2454c0928dd31bc640047e08b39027237142f85105819646ea795ceef210a3cac7758cbb220a432c7a68eef1e563bac65d847f23763c0c82590851c02487c45a818b1cea2ea46e551059496405a795cf4d179a46e4781904b2196345c8428e011e562f348dc904b210a380488290851c02432c06586e3202e46ac19084d717822f62882d1bb220a14248658bcd23722c4458584d7178232547a4876d15a600448168e1b1a0a44e477890bd22a23dd483e841aa20b46ac66c887d1b2a405a795cb452356135c5e08f2b2376032c80b85331f6e00446828e911ba208cc88287fb1eea43a420d51058b0a44147ba8b871d31441620d9105233e485a795cbc12196135c5e691b916222c2c64a8f490eda2b4c008902d1c36341489c921f217a45447ba8de908352d167818f4d179a46e468b8af3168a10ec7958ff903e2395a825d0851c0225f419891bb225b1b8c8d54b75979a46e459e9252a44704e49114f03a0f2390c7a68bcd23723bbc7818b751c853c0e7758cbb1676494a7a6d0851c023d348d58b451dde3c0a5a2cb49168a44b2781d0851c0246ac5768d1f1e06353c74d50d78e221bac7c74f039dd6372c65d4f4da23e3d346b08db31b2e432c5ce90851b5e2efc7818c1510aa30d48d68d0f0eda2b4c00881e51cea374c86b8ecb204e40ac71f90051cc63414825904d1dba37347a6911f219630d40088f2d1a0a2b4c804876d204e3b2c5ce8e751a1e435c6d98c151b5e42148d688551e0635846cb8e011e3a2f5c6ca8cd71f262ec40a28321212e32346448da11942429474e90111cb62fe431c8c5d1db12f5e92a8f03223e3d348658c1510aa36cc6d79085235a3c745eb8e3d197e106c57a8c3500223c6c6e98e2916c2) (ReplayFast.packedGroup 6 0x22045ab91c896d32d345b28b5716ce47247599177032a41e25f9c87d202d325664a8d7d1ac22c3c68890851c0233448d58aed0e6e407c70e8e4315d62dbc5e190e11ba62da45f94c959e9a432c8fc841b1dce42147008cd1235635f437191bb1ac23d8c6c6818b0ed22eb45818ea11cba45746e88a891eea378c7379255210a380466891ab23f2106c7738eef0c460c646ab8dfb1d2a2c4e6a187f11e1535f68428e0119a246ac7a691b910fa405c6c68cd89aef07947198ad31782307c612883321c235dc6be8c0319a646b2714ce7922364952668ccd1237238a47218b4124a5445e77390791eea449488b4e29a19638a466891b915e63d3488f818f210a2c4c80b8855183e47e420d8c25178232543b68ad30022079473a902d1e3638cc67b8b331aea35dc6bc8d8f19a630f470d8af31a2a44e41698f951ba63fe404591d8987b3dd48d68c3d0116466a61ecc3d03c247228d6c545088e3952714d0851626405c8fc841b1dce44c2668cb0f1a222efc8428b13202e3d3460f91f9083630948658c010eda2b4c0f28e751c6633448658bbf18020794719876d1c7e2b4c5878d11210a2c4c80b88551e9a307c8fc841b1dce30946e98e2921962efc60081e51c6639d456988551e9a307c61291ad1b92432c5df8c0103ca38cc008904d1e362b4c802876d1c7e4214589901710aa3d346d78ded183e47e420d8ee71bba309461c8c4119a635d4601906518e231bc6e48ee70aae1b0c8dd8f4b024e371a832d1150e3e20cc8328a251f5644c46cd8e06a35b46b46078dc90eda38fc0f291f908363b9c8658ca1193632b465591d90d863d2c7de8557024e46ea714ce2918de31c46468c9319a635d46018de3198a3b9c07d8b1b1ed628346ea82dd237648847a54cc59886114c419820b198a390c75690789c53374c7148e7503ca2c3c68890851626405c865885523f2106c7738f4d235a329c6f18ca1193632ac8ec80fb16363dac506810505ba46ec7ba8f4b024e38ac2108c4899a343446bb8d7d1aca300c6688cd31eea378c72a8cc3193e15147268e1d001a30f407d8505020a193c7904c3da4aa446c8e44ead95be3d2a653c1e51c6639d45698bbf1e9a307c6128c0f9d0a429c90d915f1aea157472a8ca7181d47665ab91c8a35b38cc16f8c9b088e486a589d0cb10aa3d3460f8daf23f2106c6ee90851b6636345898b0f179a482c8e98d61177e30d48d68d111bc647643b68ad3002207946e98ca1195e20fc71f902f1a0a41b472a8b0319ae31c46208dd1144a2ecc53a91151dda3ab458d8e5d187a452a589d0cb23f2106c7738f4d223e46e474f8b1f171a41e40058d6316de39d47ba9125162645428fccb0b20f92c4e7a68c1f219648a46e48af51d1230045898bbf237144166e48dd30c623a227a6cf4d1dce411420d4c0190aa30547d851759c5a45d2869c83321a5349e6e485230932349c928522f982a148c5e0922f1ee139766b08d950dd639727dbcfb718023eca7a6d0851c02432c7a69105182247e483c8dc32376316c80b887d235621545cb92291f6203845df90751a2646e2767cdab13f23e525cbc653182200445cb8e65187232346498ecf21063ad46ec90af1aab35548ce4c5b9c86421470090cb18b641d477a91ab22ca44bc8dc4dc3a10a380486580cb202e370c37191652355370e86590850196405c6258e6500223c5c45a8f1f0eea16146e1865318222c2c7af841b1c02447c8dc84550a663f6c3718dc1235646c48c292292102478c6068dd11b92358c6528f751bb2445c5ee8f28a3f33d34882908523f2405c73390851e9a44148fc8b9f202d399e06591baa3f330445858f5f083636dc6b490851c023bbc3118f47219636449168c4b23561dd478b8cd9116a46e46cb8bc31ac21b8c8dd8aeb15d23e64870920923f23dd46e98b551ba234f47a84b9fa1963d348c38db317d944167a690851c0244145cf8e67204e4214700902b1e9a432c8828b9f12fa36bc60d8be11e06230479f4f039782306c91e8d731e0540ae43e91aaa04f032c8dd4e67a02e364473391ab204e45dc66c91b8a04f42147008e6723561b8c8dd4e67a45a432a8d7cc1b1ad2334c8d7518790aa461a5cfd1051e9a421470090cb1822194c5cf8f4d2196194c6089079220a42147008dc91cce37247a690cb0ca6304483c9105210a2154914876d00223b2c813902b1c7e39946b38e831d9e3d9c80b9131172e41142e28c931eb2106c92890a5128a488c7a54e67a3560a1c0ca91bb24a2171473f8f171d0222d4245887d202e22046c88e6717663d5a5cfcb9f23562ffc86590851c022e7c8d588550ca6304483c8c4b17e2316c7328f1f230a3f6c8dd80111ba20c846e09135194a495451c925097ff405c89880e124522e5c6208f3e973f421443e901718b61b8c8dd4c5ba196312c78b88b51b22220462d85331ead316e8658c4b18b6447a882cf4d210a38048659105173e390c83c8c110ca62ffc77a91ab225e46e468b8d97177e372478192309a2f2e7c86590851c02441472190791dea46ac7a68bff15ea194c60891b91b2e2efc7819231093249445758d26a25f432c42a86531822421457e8d131d1a405c2999185189644bc7328849002248a2693cb6f16d2349c3194ef595ea3bd44d48d1697ff41e457a8e43210a38048dd913108b6405c6c88bff2196))))) (q (q (q (ReplayFast.packedGroup 6 0x106c7738eee95fb188c7a34c59866231626d5cb6f0c9e3afa8f4cd850056304414591e9213d3e5e6d58f9697a731d46d5807517a62d7a8a4c5f322923df2779ce451de6443a80bd0871f22406480b8afd16fa3c12887d10f1c89362639c8c8f1b121ca46b88e6a98b32f047b250918c76363c609818f21522b34796876922e640245e68da11c4642440388c590a1246dc7164c598c7631625f6ca4b1f05318e84d8c63213d3f865cd8b9d1fc13e862848fa098a731546294e0196f6421a842ceef0c463d1c7669086973335648438ecd1e8e188c7778ee71732106a89acc131b1626b484f4b7b96f63b325d9cf851fb23f845d98d611f1d3ade8ef8eb71ef53f4e7e9909a9baf334c83350cb9d723d367a68c132196375c89a90851c023d345f68d8d235633646888dcb23723bd48e38dfb19a235847b1905919ae37446d88a751cb244d48428e011bae46ac7a68bed1b1a33646888837208a04c420d8e6f1dce12c47778fff0c46214c74a4e599c3a26a472c84b1208a39ba5bdcb7b1e8d39667a68bed1b1a44d48428e011bae46ac66c91b91dea2f0c6b08d11106e3a1c72c8de31ba645c2668cf4d17da363489a90851c02375c8d58cd923723bd45e18d6119a22c2c0c583631c663a148be8b8b21c239ec6e9841b1eea346c6ab892715d63d4277ad0851c02375c8d591351c86411477a841b1dce41e26ebcf4d17da432c60f8dd72452372488f8dd7186a432a88fd11f23723a7c5c68ba71ac6374468c8ec908362d9488b4dd7a1962fb47a68c1f1b5e44d46eb8d8d19a22c2c3b68ad3002207947318d05209a38cc76e906d20b23fdc9018ec31ba2378c8be8de1235e3a3488f8d61177e482c90490e31bda3a746688f4d24a2424c6208f3e9d3b438441f8e9d1ebe3ad46e98ca108362c6c81c8eed1dce37246388c4118da331c6ec8ce91aaa267c4b19078a35f063c7a6513597da33447a6913524a246bc0f28ff91c663fda8d7d135235e3bdc20d8cd124a2432c5f68f4d183e36349148c31186a466c6e4911f23722e345998ba71ac63d3c6e891171a322dc48be9255204239e2618d1351e9a2fb460f90cb245230d4600911f178230c483c8ef71dd146be8658bed1e9a307c6c691af1a6a474c005911f1cea30c49145135a26a411420d5135a10a38048d59135223e3d345f68d8d19a23b9c5808ee7210a38048d591151e9a2fb46c68c13175a30841b18fb31c6646bc7424c21975a421470091ab1842390c59f8f4d21962fb489a911f1ac23d8c6098ee71dde188c7468aed1b1a334461290591d42335c72e8dd1151222047ba91251b62411468d8dcb1cde494492a8d571ea2374c8708c0516aa310c0058f17189637ec74a8d4310a61fc46308c3f042a34947954c439e9a2fb46c68e852406060c64051158dc646ea580d0790dc646ec7cc91771eea494463c815b160244546e984391886346c5f68f4d0316416460581e1239144567a68bed1b1a33448bb92511786358487085f323f6445290ec00d24392eb67a690cb17da421470091ab226a447c6b08c211ec6304c7738eef0c4636346688b0b03161da45d690591d423a146e88a891eea44946f1917d20fa48747378dcb1aae49446fd90f31d2a1b746a18f0a98432fb48658ee71dde188c8428e01235644d488f8d611e9a36346688f9922ee3dd477b800d24a2372c6108b831a362fb47a68d8d22ee2f0c6b0912b21c2374c7d98e5d172241625c1c18b0ed22eb482c92091d0a2e0c6fd8dd115123a546f18d57162639ba5c8cdd117213ece7a68cd124a230845f68d8d06c638cc7428fb3212544d67a68bed1b1a2f3466c91b897db2fb46689251226a3d3460f8f1519a24944579917d24aa363c742800b1cea466c8dc9085202e2c2c68990791dce37a420d4af399a2494489a8cd115e64944842901721963c5488f84d71e9a307c8dc8d13019639f488f8f4d031e33449288c1f15a6079471990a72126310479f4e7da452393c24c8e7ca3372f0437e8ceea26b432c78a911f1e9a307c8429017226a07947198ff9031e33da89ad229226a126477b8ee922613fe65698f4d150a424c7d9cc4122292bce842901721963c548dc8af31a2a33445858f5f08363b9c7d990750116344c0658ff9233641e48dd8dd31eea0b4c9178c7922113ece5858f5f0836432c78a911f09ae33447a691af1f6646bc7738f15223e3d348dc8ed701c22d646fc8bc1081e37448f04b59a196135c7a68c1f1f6207947198b589f673c344088c1f1f6607947198c2e9daf42148989016a35f334471a8f4c9e2b421480b8e011e2a421443e90169e2b46ac78a91af19a23d349288095030647ca8d7c0cb235e3b5c24c91bb1dce411420d4ed7977e3d3460f8c2519de2b4c0f28e331dba300c8538d7519a6486c41f8ed71ca946be66892509e2b3c54822841a9e2b432c0658e43210a38048d58bbf1e9a307c5878d111a2a33446128ee71dde46ec3118f1515a6079473a8d77235e2e2c7198f75149637ec8bf8e950b0245746f1917d1f8e384c83a8dd924a2338479f515da10a38048d58bbf1e9a307c612915d22be35d46694e35950a38d47864cd1a10a380466891ab17e632548fc841b1dce42147008cd1235635f437191bb1e9a36345b48c9523f2106c77390cb210a380466891ab0dc646ec7a68c131bc63ddc5668d051606) (ReplayFast.packedGroup 6 0x3b7c7739217083533ae3298d93182224cc84f87751ffa37fc6abcc110ca6364c84f8e81091624cc3ba8ffd075a115418391c31ef60fdc2848e95236639e2634cc6916153a9e34b8ea698d331a4356863b23e531a66348d5719d611fc8dd4ceb99d6304c6ae8a4b23e135766c78ff70dd6002c5668d051ab933ae6b186231b1e304c7168ed31b9539665a08d869de72b8c7794e019cb23802842ce5921092dee72c8b7b19952dfe7b08b7e9c8b2b8c72250cba19639646754c479cb2311c77786231e8e3b345e691b922523ae48d591a70dc63b7a898ce592261336e66d8f4c99ff396467f5045a08a39ba679ce5919e53a9672c8c471d492e8672c8ba121952f6e7b08c4717b5476e8ed90ca9fa341148f78fd09eeb3d847ba50fd9cb2311c87e50799cb241e271dcae31c75358e72c8eee9df33be47a64f4b9ec23d2a8ddce5923753a5674a90caa02f39647a68eef0c463d1c77c4c69961631a46ab90170d5a18ec8f950179cb2363c6098eef0c4638b47938dd9202d31a66348b0b0d5a18ec8f94c699aae2c2c72c8c13184a3bbc3118d8f1c5a3c9c6b48c691ac624cc4dd81fd237636945f48ff7019647c25f4ce591dde188c76986e32355358e7b08e5918d22d6c6b48c131b1e38b461291451ac639646098d8f184a2fa47b08c6916b6304c6c78e2d184a2ecc8d18f752232387479b8d8f18263aac2628edb21352fa68dd8be917823a5c7fb80cb23e12fa672c8eef0c46363c7168ed30dc646aa6b1d07922323dd46b191a3226247c25becae3210e2df45f48c99203221f47224df79cb2387483c8df7098a48d26d2cf6116b6002c3b48dd720ce30346498bc91e1a36948738f74a34735a46d285f91c461dcc2c98f171792468c7a84c69a02e26ec5578f3f1d69405e6098d8f21363c5c00591569baf002c6eb8768a3e33964777862323e2405a74bcd6900161da474b8f1719a6468c8334e9798fa3a5a6b1cda51ac631a45aa8592976724cc6b48d8f184a477c37587751e2e3c7c75b88b51766325c63e924518fe31f46368b9b06c626f48098e5509d6069c6338c6b23be0eb47658de50e52433474852458eea477c0d38dfe9e6f396477786231e6e47c67a38ecc9aaf355c92291f0992738dc6498b851bdd491658b9245223a491482d8cf71b422c2c72c8f1d15ea33dc0058e750ed221546098e8b08fe2bac5b884ed23762ea47d88dc901c212648828c0d1d1232d478691730dca37c2745ce591e9a33dc6c78f1d159a3cb4745800b1cea1da40c78db71bb243ac70f8fe91ec22bd42fc8ba9224a349a82dd19d1c85447672c8fe11c663fdc777862314963d1c766911c9b4339640058e75217e41e2922ce591dde188c9228ed31b952c1e5b38eb29923369463452459616396477786231c0236dc23f91bb248a2e9c6484fe9a3763fa42338b069c3f388c70f8da11b4639542ee9066a48b1bac5259244962f2c2c356863b23e52c1e1b883f7160e3e7a84ec4551496372c8e18533203147c66ab8dd9182647c47a68e591826355c6ec8eef0c4611540c78f471df2362c329909d075a3c5c7658f59162e2c2a8f8ce591dde188c67a8f271e2e47c273dc85b00d23e7a6abcd571cf6416c8be90ef1cb23bbc3118db71cb23d3483c8bc11c3a45e466d4e7b9aae39ec9208de322fa2d1c5b78b671ee543be6f18b4716de2d9c7b9505b9cb23bbc311905b1e8e3b3282dce591826416c8778b631fc238cc7fb8a4b2239416e721919d19ea3f8473a8e331ee23fdc8dd9091819644728ceccf7001639d485f4b639cb22d8c6db8cf700162b341d08e8b1616363c848919ca1df396483c8c1321de396483c8cf7001639d485f50ef99ea39d47b8847f2375490672c8eef0c4649047a38ecca4833964777862324823d3472c90871cf636dc5ce8b9b1dde188c8778b6319b62c2c739800b0ed22b341d0900d1d1642448ce524188fe46ec9208b0b1b1e416a920ced31b95416e22a818f182642a4005905b24822b3479683a10ed2390c79790671546197c77d90251d7a3194925519d88fe46ea5b1cb3b15ea347c5b1919ca12339647a6818f1dde188c8758cdb06e20fdc7cf885b023e37fc75e87491916424288fcccb235539ee73d9229161539ee72c8eef0c4639ec7698dcaa4531ab431d91f29cf739647a6818f20f238746db8eef0c46336c1b88e731b060fdc3b48acd1d163e7c5858e5910b637fc797847f237543be6c68bec960f43ac7a783a10016216c08f8dff22123fc458385672121355e6ab90ef1cf62c2a7a8cc6d20cd355e72c8f4d1dde188c7a38ef8a1df194c6c58c1321de33d478b909e9cf71ab431d91f296172e045c39102a1df194c6c58c13031e42a40058f17213d410672c8eef0c4641048778ed2a0d7362c835517199ea45c479350898e9242228b8cf1718953cde72c8eef0c463b4c79b911c9cb33b9c7b0d045083533de0c78cf69efb1da46c78e731ec23df282cd2431b7e454a6fdc4bb1bf5334689b8f1f1fc137ee21d8ce49e1f25f420785ad1e1d3bd66f1918f2201344610490b89c5b42543b48e849793493c64b8bc9201940de2be8951206d39ae8ef8ec1202d36fe5038ce4a2eb40248ba50899b4631f434b85091d4d4376423923898eb31d41c28f171d02399418a8fc31f523fcc6d390dd211236fc8824f059d62432a57ecafd208a)) (q (ReplayFast.packedGroup 6 0x347c6f18d630c462f9c29991971d2a34fc615923f1ade42cc7864be797362e746c98e011f9e1dd48068455075a3b2c3298c111bc644b48dd905d195648fc81850b39696449c8598b271b7609b28cbc3671f3e25fc8cb50319ade3c32655c4551d962bd468f8ddd224e2c9c222826d19562f9c818505d9ac6188c7a38ecd1c023ae482e4d6f8f76210472a4fcf8ca6304484f4e7b9ac6188c7a38ef8a24344844dd8aaf1bfd44866f18e1d18d2358c5d08c2b182241e45ce8b9b0c4644843ba900d08aa30448908f17116a0eb47658e930eea364c3298e9506ce0fdc7ac8e7b1f9e3e7c8098d6f12fe2d6c7978f8f249933466738cd11895339e70e8f4d20bb41748d54ee79dce405c6738ed11616342c8104ed19a16339c6348ee71616358c7828eeb1da22bf47664ed1a02e3b444dd8aaf1bfd3b4683c901718363b4480b8c8f1b2641e45e08e1d1d56148c2dc8f64991f46ec83c8e1d1836323c67d91f11a461dd478b8e65212a1dcc00891ff192247747ba90e72391323e80b8e1d1ac6188c8c08e9516ba323a768cf0d1da20c5474091209bcf306c73f87d71bcd42b669f91511a2334446724b659b26306c84d51079836426a6dfc91f1b7d2ede5db91071fb1408681089bb155e37fa810cc6920422d947668d630c463d1a5b2cc1b1b5e358c6348f051dd6458c5b28d9319f647c469187751e2e425445a877323fe42b45b54b6596ca358c31191811d2a37746c9828b17be1dd41d68f17212a22d43b98e31167a36cc9219077231633946dd812515ee45448678d211eea35c48e487831c4538c68f88c911eea4544672893b1c6242b45ab91c896cb2d9478650219c86306c8108e81062a45d48108e650022390c5e08c1b1ac63c147758b6721ba2dac1988ceea2eb3b4478650dd96964372810cd931836426a5b2cd630c4631a47828eeb23023a545ef8e81062a2d946378c6d1f852d966b1862318d23c1477591811d2a2f7c78e8b6517be3c5c3b983ad1d263a043ba8b9920423bcc648901322ea362472a4b65a3e2490c6728b6516ae2bdc8a88d1318ea37fc8e48f351ee92dae5ab91c8a15b0c84856514199f6464c8f84cfba48636fa673cce7161547f67668b9923fa36148654ce79dce2e646b1862319ce358c3118cfb1e8e3b3267dcee71732405c67d8e1d15ea358c6348f051dd645047224ce7a376339c7a38ecc99cf1b8c72251f79732358c31191ab1da6339c8fb51419b26358c31191410516347c5b551419d2a2fd466c8ce499f7364c5cc8d6318d23c14775862319f6450449991bb24963d1c76651419b262e646b18f051dd6188c7a38ecd1c8a432c6cc8dc9032a04747a59141221133ee5ab8b991ac631a43118cfb19263d1c76690cb191e26ec5578dfe99f733ec4dd8aaf1bfd33ee5cc8d6318d23c14775862319f6358c6348f051dd6357483c8c7d1b4630dc6088d931ffa422434b8ea723d245248e4907723e135768dd8c111b2635743ba909a99f73d1c7668e4521963d345ef8e81062a3c5c3b98d630c463d1c7669079231e3c346ff8cfb0bf214243758f752392421c423907722d2406487b8bab235547f65cc8d631e0a3bac7668e452196492c8dd8f1d17be1dd47409095062a47f46a88f4b217e2bc45b7819522b142fe786868100ca3f126cccaf121b63364672524b9c8a0a1c57890db19b23392647cc1120f2364c6b48bdf0eea0eb478b8e930ee6323c809885b1b12492a647d0951b4631f46478bc91b323952865cd631e0a3bac3118e451d2a432c5fa8ce49abb358c31190951da61b8c8d551b998362f045ce8b9b0eea3994806801109ae3ec28f6c8c923d93b9e5ab8ee6a497492c72a4ee796163b9c63491b91aba42fc83c8af51a3e358c8b18ba1167a3a6a85fd0831cca00445cd8b9d0eea42fc8064ee796163b9c6ec8b9d173631a47e091230eea3c5c80688b50ee63b7c6348ee71f823bbc75890789dbf387476f8533227a2e848c28c469ddf2e6c5ce8dd922461dd48068d630c463bbc7978ba11aae37fa777cba1167a494c6234ee79dce3bbc8dc92549dcf2c2c5ce8b9b18d23b9c5ab8d630c463c9c8b88d6318d2188c6ca8c691ac6188c7a38ba11df22cf46758f392356494c5bd4d959b2a41e2793cd630c463c9c63492171ac6188c7a38ba11c023be467591bb1e9a46ac0659018a42f3ac483c4ee79c3a3b9c90b8c110ca6312c3ba83ad1e2e403476588b50ee61154299923f227a44ec8dd8c911eea446437191ab1d4a46145bd51b99c862f048dc8d931ef146e66b186231e8e3be2777cb0b18d235748418e6500222e6c5ce8775201a347c6b19163217e41e457a8ba1167a3a6a6aecd630c463d1c77c512d8196406489651859b02461419091c8a42f358c3118f471df13b9e7e08edf8ca6364c70e8af51a3e2e847008b6b2376032c671901919b246aa5b5cd931822390c70e909f1d020c548c7925116d6449a7e0cd630c463d1c77c51ed83f648aa6cac5331b2a3d1c5d08ef918963c5c45a8773227a47b48dd8585188e346c3fd8d81230a37441908fc0a3db3dd40a291eca27b3654375893322793a9e63e8da31b2a1bac3a48ea69e731b8c8dd4f2799ea3c9c78b8c111b26194c84f4eb195ea347c6b18c6922c62e8459e8e9a9d73336443e8ce29e9b1b8c8dd524da37638049268f4d23561b8c75c8eb11e72) (ReplayFast.packedGroup 6 0x3bac8fb8d630c463d1c7668d8b15da398c62091350eea46b473c873719b2407c6724c97a4a2060c04a91f29f0b46ec75a86e323ee362c60c8f3f135a032c8f88f1f1c1932be8998d8b183232bc3ba87691f0a2f1c8dd80cb23e238341ea8ec29f0b47dc7c28d630c463d1c766802b187230946c58c191ad22e6464b8e6b16fa1dd478b8c7b20aa39527c2c6e323752f1e015909a995f30e46f191ad212649445a091c916ce48e259fcb3f1bc62dbc0ca8b671d6544ce89991bb0dc647dc5db80cb23e12ede6c58c191fee002c5668e331cea34145db4ca99dce3e5e5a087cf147247aa899d1331d6a3cfc89a8f170016455a899c02b187230646c58e2d184a35a4899909b1b4f3c5c00590d91caa31ee63d8da71791325e43e91f69e6f404c5694e639e7e3ad2726cd631e0a3bac72691e51732358c7828eeb1cc641e40158c7d1872378c3118f471d9a30946c58c191ad23b9c79b8c371e7d3cde5be8f3723be1dd41d68f171d0246b48db8c9717923e5c74988b520ea3fc48058d711eea32a46578bc71f0a3e9454492471d2939368dd907918fa1b8c8fb8bc11c9a032c8f84e4d9b1630646b48e4d1e3e464a731d0790d2e00ac63e8c391b1630642918bc121361dd47319009235a46dc7cb90bb0ef539ce4d690dea3cb41e46b18f051dd647948dd8e731bba494463c8c251b1630646b48c4d0dfa2f047048d0d1bae26b473290de989b47948dd86e323ed37768dd8e731d6a41e46128d8b183235a47738de11bba313470187751e2e3a04005818921b242a4596855d1882395463f900f17821b8c8fb4e039ce6358c3118c191b1638b47699079184a1b8c8d58bc11c1235a46318dd69c133fdc06591f0989b30646c59079184a35a48998f3f188231347048f171caa002c63f90a90aba403c5e086e323ed39ce7738d630c4639cc74a8e031dce41e463e8c191b1638b46128d691a8631546298bc921521dd41ea8ba29a8730dc79f8a391a8641e463e8c191b1638b46128d691bc244cc5e48f971a7a369c7ba8c81098e153486c8e4900160e847ce8ddf0fe23c5c7239045213241d44928f6e9c07380c1c291089c0741e463e8c191b1638b46128d691bc244cc5e48f971b4e32047019108a267362c60c87750ed244ca739cc251b1630647398c53228947966b18f051dd630646c5862320f247946c58c190056426c61c90790eea3c5c74091b7001643647f851e5a1ea3a548f28eb51ac63c147758c191b1638b483c8c251ad23b9c79f8c41034e26b489a8e090eea3c5c7328e55116a002c63f90a9192e2f246fb8fdf1afe36a479b8bc724023dd47c78e79151224bc92351e5a4a231e48c785c5062a47948a35247a08a491c8e550f59ce60a2c87a800aa2871a5c0158523228541068a78f749f9f362c7e74f599ac6188c7a38ba11c023b347ac8ef8a37b151422391bc9eb33d648dd904118d23d6459391ba98d33aec37191aa964f362c0658cd9208246ac8628df520313d663298c13173a2e6c7ea8775075a4034765818f08aa3d645bb52139ac6188c29992129dcf3b9c5938d6316862c94634916315ce3a6a593cc6917413b9e6348ee7164e405c69490b71616358c3118f471d9a3c147758b651b26306c6f18b3d20b247c478f91df01363ae48844b659836364c6b18f051dd62d943ba8e81075a3a4c7658de315de2d2c6a38f1f23e142de6948d6318d22c9c7828eeb202e3b9c6f1916323ee2bd45a48d630c463d1c7668dfb216e42d469d8d3f1b763a5473d8b491bf642dc6958d3b216a328c6cc8ce51a5a006c8004e7b98220a2c84f87751cf60eb25ddcf1f1a45351e7218d931ac6188c7a38ecd1bc6351c6df90b91b762eec6a38d630c463d1c7668dbf21720a2c4d68e95215a08242e98f7519ca3ebc915913b1f16404a5ddcbbb20162f1477e90711d2a08242e98ce51f5e48ac6f8903095df358c3118f471d9a306c8a98f1f23e1454e6a38dbf216d2d965b2809b22a62d2c88451538136378c75c92509cf73a4c7658efd1776402a800c125200134a66b18c69164e3c1477590171dce378c3118e1d167a30ac6948d631e0a3bac8b18d931cf6378c6c98e1d18562cf460890791ac6188c7a38e951d9a0a2c6fd9153194642dc85a91f119ca34ac6dd8125136e045c5778d2d2002395c5ca8ac124563a3c8dd8775075a3c5c49986eb1ffa3b2c45a8f851d6e404c8058c671bc939ee73d91f69a533d1c7668e951b0a39ec8fb8dfb194642dc85a8ce5024a045c5778d2d22062e546944be79c1a3c7e78b8e651e3e22d40088bb69cf7378c70e8c2b1822358c3118f471d2a3b34145905923e2383478b8e651e3e22d40088bb6964f3b9c5938be71cf52c9e7738de318d2358c3118e1d20f22c9c8908bc1174230ac74a8d851ef144868908b0a964f358c3118f471df12f9e6348be71615449e5a58b6f224e1f3c5938eb31bb611125f3cd6322c62e845f390832372347c57a8b3d1d3546e68dc8e4297cf2e846c98af51a3e2e745cd8de31ac6188c60886531f9e1dd41d68f17201a3a4c76588b508aa2f9c5d2905d0a66465c74a8d3f185642cc928505d9b2638047e7877517ce2e945cd8b9d201a0eb43298c111bc644b482e91bb1956494275ccb6f1bb224cc75f87cf23752f9e5cd8b9d1b263f3c3ba900d08aa3c5c45a83ad1d963a4c3298c1115ea))) (q (q (ReplayFast.packedGroup 6 0x2e648dd4f1f99f648b47638e431e3e3c348838e65002233e2883ccfb1c3a3b9c8838b6b1d8e48b478f8f0d1a92358c3118f471d9a306c86f8e951b7e47c46c891df1ce6379a5cccb991ac6188c7a38ecd019636ba6dfcdbf1a263442883ccfb1c863b1c9168f1f1e1a306c8838e81062a3da48758e811f52266c7f85107a1d633ec763922d1e3e3c346b186231e8e3b3460d8e431c3a437c74a910718360e1469191f11b7e42b47ba8bd31a12283c4cd8feea20f37fc4d682971cfd3c7e6b186231e8e3b3460d8e1d16962dbc8a991f11b223c7c8838dd916ce3dca916ccfb1c863b1c42a8ee7245a38748c391bb019638046718d811a164922730c0250346483a707ce0f1cc23cdc72752498ca6390c5e08c1b1ad22dac9248c590eda2b4c6b98ecb19a6449c0848f0d1c1e39846ff51279c86461c8dd86531c3a2bd468f8c1b224e48cc7864ec799f6390c70e8ee71d8e33ec7218ee7201a378c08484cb004a068c915920f1e1a2dac60e8fa9210a44b2806cd0b20193b1e8fb8c111d8e378c08484cb004a068c915920f1e1a2dac7d490df1ac6188c7a38e951d9a2fd46728dfb0dc645448dd8f750b8a463c5e982d30be625947879012a01b347c67d900d1c3a2bd46a78b4b1d3540367868c1d173a2e6c7218e1d1ac6188c7a390851d9a194c8968775075a3a048068ecb062a115491f91bf16d63ea47b4899b1d7946fe7738d81237e447a896cc1d189644b48dd85c51d8136be8f88d911b5d2f4e1c28bd29b5f306c6d78ef318c6379a67dccfb1a0636f460d8daf1dce37f46a48b991e3a41646f18109099600949078f0d16d62cf46b48d630c463d1c76690b115c6443a858d1f11b7e42c48c08dbb1d2a361414590df0eea0eb473290951d263b2c8678efd1ae235b48058bc91bca31dc7f94cfb9a0636f460d8ee71bfa41e482c8de30212132c012920f24563c345b58fa921be358c3118f471d2a3b348c08bc1183633ec8a091f115a630246c88e732025437e6c2828b17be437c6f3c3851bfd426e63c8bc1183635a42e2918f2136379c18a8d732079416660d8d630c4630ac74a8f471b0a0a2c766905917ce47c2681cd1f167a353c6de8d0315ea3a6a681cee71bfa41e432988551782340c0848025241e3c347078e611bfd340e6b1862318563a546c28d029b7b36f48dd8cd10dc647da668cb3d1a9e347c6688af51d3533466de8ee71bfa41e46088cd123763b9c6b1862302121b8c61591ab1da63d1c74a91371d9a339a668ccd11bc6132c012920f24563c345b58fa9189638048dd8f4d2356032c80c4fa9912a31e43ba8e81062a3ea45af8fc918ba404a668cd630c4630ac7a38e951d9a33426decee71bfa36f45cc8d630c463d0459e8d4f1a3e489457a8e9a9e8347dc7638de3021200949078f0d0b8a3d047a391fc9e8317146de90791822463c18a8e811e822f7c8f890cb0c5e37cc7664ec79dce358c3118ec71e8e3b32912cee71bfa41e432992250212132c012920f1e1a2dac63c85c51bc630ca912c65318222e745cd8b3d1dce37846b186231e2230ac6dd8e951b0a48943ba83ad1cca4034749903308aa0fdc7cf91c3206a3f8c6588867218d3d665ab8f5896e3378c5b8895322362d045868e591d7e2dac4748d53237939666f089531cb13ede0058e751f6d38d671a8b6aa41f483c71b4f599eb243647918ba11c9a3c5c7e74f239ac6188c7a38ef8a1b3405c6b18f051dd6390c70e90d91e46304c6c58d630c463d1c7668e6b178e3ad489a8c131cca00448eb5135a26a3cfa791d1bb1e4647dc6c58c131ad2032c8f88bbb1e3e2e8c8f98c99178230946098c7d18aa314c5e48ec315a62a9c7d851f398c63cfc75a50d99ac63c147758e431c3a43648dd91f3176e032c8f851f39c3a390c6b18f051dd643648dd8ee723ee47cc70e8e431ac63c1477590d9237638b470e91f7050e3b9c5a68a3923d538b67168385221138b66b48d8b1c5a304c84d51f39d6a47cc1438b4d147247aa8f9d25123e60a5c79f51f3a4a231e460991f30eea3a0418a8d371f8631bc80951f39d6a49446c58c131ce63cfa5ddcd8b17753c8e6f18ee71e4649440c1809523e53f4e8849143830602548f94f2394723c8a5e3c523178230dc0158697178e450c7e983ad1cca23348148011227e4302735cc1323ee39ac8fb8de316de06545a68b671d6539ae9288c790b8a056c0c18e6b1d02399418a8ff3198d39ae43e8e6a9c5b30e46098e2d184a369a86ccd8b1ad2436429191331d6a42a489a8f3ea1b3304c6b186231e8e3b348fb90d923ee362c6098ee716de06545a6887d23e244cc8ab800b159a3d3c78b8d05213644d47508dd91fd63dd471c91672455436692885c5231e0c54740887d1cd542a65e08c2518261dd478b8e811cca334c00580112152436466f8ff1136647d2899cc131b1638b46128d69187200ac84d8da79b4e1dd2726ccf50016362c60c818f1d853d666b18f591e0a405c7758e4d226632bc75a8b3f1952378c6c58c191f0a2b7c79f8f4b034e318c21089510eea3a04802848b1e4a2fbc78e81671b353e169288183012a47ca654d1bb195249440c1809523e52cfe89991f7167e49440c1809523e539366b18f051dd639347c291e51ac63c147758c971c9a3ad483c8d631e0a3bac6c58e6317823cfc4d6923c9cc739348f28d631e0a) (ReplayFast.packedGroup 6 0x3b126bace331aea300a636cba118da404c7738c6d2142403c8988d630c463d1a898cecd22623b9c78e8fd50eea401c6b38f1700160eb432990a1203631040d391ad205e3d2c85591572126494280dcee71faa3c5c3ba8af50ca6406c8508d8b1ac6188c6168f3f161648048cf8ea91dce42845a08b6f160e3c5c6c58c391cee2dc475a4b07a0ea193c7238b069d5344247548f3d1e963d142ed90f5203e3d0a7a2ce351ced467e7738b0f0ca63cfc8508b0b2402406c87691ab10fa43da898d1bb2262467c62086e31dce406c8508d8b1826358c3118c2d235640647998f44a01f3b9c636900f237641e48e3901b1ac6188c61680cb20321b8c8d550139c3a390c77390132376406c6b18623185a471c06590190dc646aa809cee71b2e471c5e1901b214235a46098d630c463f543ba8e8119a6122c18a91ad202630dc0d3830723f63dec6e892511f163d1c7664f8b9ac6188c6168f8b169a34545858aeb1c52193c72380fb1f8e2c747434b4da03246ac5a6819515d638a47239205106e2c847434f8b961e43b487b887d2355404e79f8b0b202641d40158f8b20813cce7738f331b223c5c1cd800b116a1dd45ce8b9b1ad230946fa8fdd1ac2442c8408f63147633c47348b551b5239528cfcf3f1616467c8758eb520d63e5c884502f979a40bc71f82830afa3c4c81b92210e86340287acd630c46345404980fb1f8e43d45b98e04a1eb160487a8e94a4033b9c6b09201199a410483a500fa0f2403c7738c41235a069c1838fd51d02122c7bd8f1707360eb43ba91c70ca642845bb8b8b107e13147e58fed08ca470a8d6cfd50eea46b47714c6d9ac6188c7a38ef89833362c60c800b07aa3b0a76acee71b2e2f0c60c8cdd1daa31b47f54c3998721dd478b91ad1875403e6cb8ee71faa1dd46b48c1920f22f0c669901318fa403c2ae8b76979b2f347734b0f961e3b9a5e7cbcf1dcd365e6cb8ee697a32f44773cee71eb22d0c6a78b2515ce3a6a773cf591dce358c8ca8c231e0a3bac80e8f591d76378c6ff8ee523193b9e23f91baa03b46546118d631e0a3bac80e8ebb1bc63b9c7ac8de12312476c8848b4708fe361c52591bb23922fac8f84c239742465461191951d76378c7ac8ee71bc23eec8c48e01183e2cec23f91db221246ec5258d8723922fac9298ce2983f358c31191951e8e3b3460f8ebb1bc6390c8ce8cf51fc239d47198f711fee42448dd5195974246547ac8b1f1d7636d466590c51c863d646f18dff02b644447008bec963f11fc8dd4db59eb236d46f18ee71bc2358c3118c13163e46ac76984551ee62e9c7bb853311020e848e191091e7e391c83a4db588fe46ea7b9cf591c022fb275dcd631d763dcc75d8c231b693dce7828eeb1eb23dcc6068b669ee711fc8dd518d949647c2606cf59228637fc7728a4b23e13b9624c8c1f1dca3fdc606918c96cf40747ac91db22122d1c5b78b671ee540767ac91db08fe40748dd51db9eb23b9c0599108a03b41e470e8f591ac6188c525901d23b647c2611cf5908fe46ec5d08dff2286215424c8c231c423edc67b4e2199ea39d47109231181a33226dacebb1f7636d47ac8ee71d763eec5d091090166307c6b186231eb236dc66d917f1eb22cec7738d4b1d5e0a4c42a847f237646240058e752226472491c91089b6b2e8460f8e431eb23b9c5ce8b9b1a9644240598b4708fe2dbc75791bb1ee636d47b88ddb0eda2b4c73a8ecb1dc13eee7ac9079182a11fc8dd8f7103ca38cc8848f591c3a3b9c6db8d630c4602cc66d917f17413aee75d8fbb199643145d08b81170e43ca75dcebb23ed46568fb8ebb86323d62879d0f31eb23804721847f237637fc0ad911117d943165d08d630c463d647a38ecd1c0211fc8dd8f1d1eb23b9c18c8dcb17da431475d9195174e37447b091e09bff1f844678dfe9997358c3118f591c3a3d1c7668b3b24a6332c6e54fbb9f763d645d0921316f642747738f591a962cec88480b316de3abc1498f7296f7390c5bd909d2212358c3118f471d9a38047ac8ee701662d1c18c8bed16de2bac8628ba71d7e07c45bf4fbba3ee2c7e18c8f58a42711fc8dd509d9ac6188c7a38ecd1c023d646db8ee71c3a11fc8dd909d2212484c059831917da336c8628b1f174e0dc422a83a1142a3eea909cf5908fe46ec83c8d630c463d1c7668e011bfe0c645f68c7d0d2e43149098b1f1eb641ca84ecf5906322fb48628b1f213a0e825bdcf591e1a372c7ac8b4724a62dea7accb571eb131ce6b48c7318de331c18a8e81177a40f2751c5c5135a3a8c8fd4f599eb2306c9168e65002233ec7218ee71e3e39847888cf91d8d306e6b186231e8e3be2916cee71e3e3984788922d1d8e306c8ef8ee71e3e39847888cfb1d8e390c739916b2136032c8dd4e739dce3c7c7308f1119f648b47638e431c3a35247398d630c463d1c76685c517822f7c73c8dbf1d2939ce06591baa3bf47c46c891df1ce60e146ff4f11a45a3b1c7888aef16964422577cd630c463d1c766915315de36448f84f119e3e33ec9168ec71c3a3c445a591089e23358c3118f471d9a3b9c6a48f111632454c67291f11c5e3834907828b0ba63a525e0cc7d1782306c6b4852300562f1c34b8e7f1ae635e46d6908f1fce07945c44f1f99f648b47638c1b1c863b9c78f8de30212132c01281a31e1a2dac9158fa92136)) (q (ReplayFast.packedGroup 6 0x347c83c91e71c3a358c3118f471d9a35a442a8c15177e2dac8d98e951ece1dd46698e0f1cfe41dc87b4bd19e8e3be280bd0171a162f445e78ee71a9e2e846cb8c15249e2b4c61491f1218636449218e430be61dd48288bbf1ac6188c7a38ecd16d6032c8dd85231dea454c5948b2b165e2d2c8e0914d1e1936465d08ee72486390c5df833119dd430e58790c298533b9c9278775185222d43308d911c1a0a2c87c4d1f9a163b9c6cb8ba11a9e2bd468f8855177e2cf478e923b1c1e3c345a58e9a967b390c6a78ba115ea347c59e8e9a95db2bb480b8bd1161e3044676908519fe21f47c84c1197a22f3c5878ba11dce358c3118c11249e1dd467690851e8e35647668c2719ca2fd474a828b1d05430e6b190c319c933fe5e78cff1c76188c6168d58a1a73b9c6b090d29d4746845b54aed95da390c6b186231e8e3be43298ea31ac6188c7a38d0b1d493a8e8dd8ea31a162e846a78e1d15ea347c7868b4b1d353a967738d971a9e2c3c5d08ea51df2312c78b88b51ad22bb47218bc318221dd46698653232236447668e1d15ea347c5b5845b1fa234dc5988b2916922d2c8e091ab1e1a43b41718e811bc635bc6438e871e422c8c37290b91a92440a69bcd4f15da387457a8d1f1d353a0674083151a6e31d47f54aed9a9e2e845768b3d1a3e2bd474d4aed961e353c5d09079167a3a946b186231a3e3d1c7668ef915da3b9c6258e81062a35a46088775075a194c8c891691dce2e846258f17116a194c60891911b222cf46b08d630c463a8c7308e7ea2d3342c6cb8ee7174224ec59e8d630c462dac73f91b322d20b8c6428e951bc649642ae83770e222bec5844aeda1da46ac5768e9a9cc339846a48d3f197a435c74a4e6197423b9c58c8e611cba32f273fcba116d63c3442391689d4b353c5d08ea51c3a2bd46b18623185a347c7a38ef91cfe2e843298e1d15ea390c68f80cb23763fec7518d0b1e1939fe80c91ab16923a6a751cee718222f0c63c8ea30b8a056c73f8c730eea0eb47408feb062a46dc78090389d4b358c3118c2d1d4a489c5878ba11ac6188c921887d235643b47a38ecca44f40648d586e31e8e2c3c5d091bb1e3a2bd459e8ecd1df243dc32992271276436c25d813124221dd41d68dc91e96401c71f8f130506049c6b38db11f7e37547ff4ea59ac6188c6168ea5203246ac3718aeb15d23d1c5e68b0f1dce2e848dd90fd20f23b3477c902321ee489c90a87751d0234bc6a48b8b062a3dd477a8b9316f13a966b186231a3a3d1c7664d1d97422c3c43e8d1c9a9f353c5d0cee717423a946368c290cc2002c45a910c98db2c3c5d08c6d1ac6188c6168a4b1f212e865d08c6d17c6304c23f91ba97c731b45f1847f2375304e7738b0f1826358c3118db7186e390c6018de1228630046b08d8d23a63a147b18acd1a0a3a848858cd71eea37445448db11b9648748228f4719b63a54766855121da214c63089c70fe2440a600cee7180630dc7218c131ac6188c6db8f83177e30048bc81e519b638cc76e8dd9214e494441f84991f89450e8a191089bc33b9c6018c131bc2363c8be8e0b1ea63e0a601cee7186e390c6b186231b6e300c7738c131b1e3cfc7a98d8f1e7e382c7c14c03980635847b18cdb01662c2a601cee71ac6188c6db8f83177e45e466d80b316153d4e72e8f531d09382e7738bbf1802382c6014c379dce304c61b8f711a3630dc6c383071826378432f917d20e9346e68d8f82986f3b9c6c38c37182645545748aeb168e36347cc91771eea38a48a7906e968f361c8aa8aeb14962d1c61b8c131ac6188c6168f832032486c6bb8de31c5236ac0598b16a29f453c58b51559b0e0c1c609865f1e7e41d683a86eb22aa122c7bd5075a4363e0a79fcde1162d361e7738c131b0e3dc479f910902b641d4773815b18f23cfc5018d652312363c1ad83df0bf2397a8c4cb0b23123ad46ff8d08a0eb3dd47c18d8d22ee41d48a78b0b22fa0f7c8884d1b9f323dd468d800d20de45f48a78e34a0df3b9c6c68d6117863a148378769159a43846828dd31722442a7b8cee718263dc490d8ad322fa38d45c590409a1334247674f839ac6188c6168a4b1f05361e6098d8716ae3cfc8758f2e9b0f3b9c79f8b471ac6188c6168b0b0166361c52590751aee40646c691769e5f3cbc75a4d779dce372c6bb90d4a437365c7738bc318263dc490d8ad303ca35d46694be397c648a4679521b9dce304c7b88ad303ca38cc601921b1af245b472a4cf3a0f231b4884815b0fc2450c67952299c3a358c3118c6d1b6e48a458580b319b645fc7738d630c4631b46db8e1d24522c2c0598cdb1b0641e4609800b159a39d46828f7117b6358459b5229a4522f8c32f8d8f1882304c742907918da002c3b48acd1cea3cb47b88e1f0dd62f6a5f1cc6d17c62db4884907902b631b47e98dff19e52f8e23f91ba99e733cc5f14b6d9e7e41e470e8d630c4631b46db8b6d21d63ad463e86971e5e2c2c0598d8b19b53cbe34b8c7d1b1e3cbc6d187490ed23df48458fad0c7640e25f1d11117b5362e6c58ee720f22f0c6098c6d1cea417c7b88be31ec62f6a6c5c00b22fd31b663690171d4a3b9c6c5924f0eea30446318bcf17a23b9c92787751852002c8288fd920763b547738c111b16493c3ba8c291832427a76ace431daa30446c5909f08c23b0a752cee71d4a) (q (ReplayFast.packedGroup 4 0x387457a8d4e982b30547738b6b19de11fc5764cef99de03848dd50c39a16430a722cd0b1c892e865d08d4516862c626a7cd4f164a2d0c74d52159a8a48545d0506995da41a45d04bbf8ef22e82773cbbf1dcd33be6778ad31a16493c7734d0b9a162d0c5928d4f1e1a2e846a28b431ac6188c6cb8b191e8e3b3461590f71d293c3670e8af51d35365e5768ba11dce365c786847f23762c3c83c85231bc647b488088c9021207ec5b59103106614247298e4b1f1a37ac305824712f237bc8338f2d1f9a3e82587cb431a8a2e845878aed1b2e11fc8dd90791ac6188c7a38ecd1f06372c5d08ee71bc644047514dcb963243b46e54d979b2e2c946a78b431c3a2bd474d4f839f062bb26cbcd97168635145d08d630c463d1c7668c2b16323a5487bcaed161e3b9c8768a4b1b96343c87b4d979dce365c60b8de320f231e45e18d630c463d1c7668f1d0dfa466c0f28edd1f9231bc39f848d19ba314278ecb0f15da2e847738f1d1bc631e45e18d630c4630b468e8dcb21da406483482e31ac22dac41990d32306468487090d1208e08cc2f9905f18ae2ee283ccb43164a353c83c8af51d352d0e5768b43174135165768d4517412c965928aed95da405c5768d630c462f447738d630c462bb48b28f471df12f465e88d0b1dce365c5d08b0f0ca6) (ReplayFast.packedGroup 0 0x70e90c320d2358c3118f471d9a38046ac92151c8a2e845df8c149c3b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080010000010000000840000000040400000400000220 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080010000010000000840000000040400000400000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  exact peel_all [5,9,34,58,66,102,107,136,160,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b51,b53,b68,b80,b87,b93]) rfl
