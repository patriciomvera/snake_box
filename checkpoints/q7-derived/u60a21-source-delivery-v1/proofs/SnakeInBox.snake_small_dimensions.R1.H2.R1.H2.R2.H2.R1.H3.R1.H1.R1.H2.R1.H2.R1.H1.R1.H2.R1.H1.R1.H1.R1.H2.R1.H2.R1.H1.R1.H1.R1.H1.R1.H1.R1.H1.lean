import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70927023808625)) (.fork (leaf 57613155) (leaf 87421577420827))) (.fork (.fork (leaf 141302345441441) (leaf 416125559561)) (leaf 34638307680279))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 48502539)) (.fork (leaf 4440461) (leaf 58039191))) (.fork (.fork (leaf 412769706753) (leaf 4211039)) (leaf 30238650343447)))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 698225385127853240133640929290)) (.fork (leaf 136901614297269) (leaf 123708011454617))) (.fork (.fork (leaf 112706183635021) (leaf 138001528610971)) (leaf 72022507970563))) (.fork (.fork (.fork (leaf 414648984323) (leaf 70925010083873)) (.fork (leaf 68726792233005) (leaf 4260113))) (.fork (.fork (leaf 54430859288579) (leaf 4588003)) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 4309291)) (.fork (leaf 437334549187) (leaf 16084304263614980227))) (.fork (.fork (leaf 48453926946) (leaf 1247918824308831417896466317432)) (leaf 4407783))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 136904835899593)) (.fork (leaf 792339658304644129070137081888) (leaf 132506252353737))) (.fork (.fork (leaf 100617059377319) (leaf 101717107974297)) (leaf 419212944143)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 99513654485043)) (.fork (leaf 4243835) (leaf 53025075))) (.fork (.fork (leaf 31339772813353) (leaf 57596769)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440549)) (.fork (leaf 40134925950981) (leaf 4227381))) (.fork (.fork (leaf 68727060930605) (leaf 846815668756377456688769843222)) (leaf 24740957888517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 40134926016521)) (.fork (leaf 137997098901619) (leaf 454113813233))) (.fork (.fork (leaf 70925010280529) (leaf 139104933028021)) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 54483429)) (.fork (leaf 68727329169461) (leaf 57629541))) (.fork (.fork (leaf 141304224751841) (leaf 931005867666333557035696324664)) (leaf 4555235)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 415857091337)) (.fork (leaf 56908557) (leaf 4358443))) (.fork (.fork (leaf 44535523156041) (leaf 945862961526514563876414799934)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 470893077275) (leaf 463107498759)) (.fork (leaf 62129453998121) (leaf 458677773053))) (.fork (.fork (leaf 50601672770) (leaf 70926621089889)) (leaf 125909315919971))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 5021748)) (.fork (leaf 931005867408065628105368862776) (leaf 96211495673871))) (.fork (.fork (leaf 47832447049751) (leaf 53328528793617)) (leaf 955748349207967563039883952259))) (.fork (.fork (.fork (leaf 673) (leaf 134702322065461)) (.fork (leaf 767577834835439090877182820374) (leaf 437468783299))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 1109252612881106658073752371264)) (leaf 4456865)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 137997098901611)) (.fork (leaf 1223161534459014884902752075886) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 56548065) (leaf 46977351692)) (leaf 653))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 141304224751857)) (.fork (leaf 408474215157) (leaf 50042823))) (.fork (.fork (leaf 96214716899371) (leaf 1138976170440675999679115264076)) (leaf 812149115899509319876720771140))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC false 21 43 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 7 (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4555191)) (.fork (leaf 4374813) (leaf 103915728511021))) (.fork (.fork (leaf 476933612333) (leaf 43354087511)) (leaf 105015105675311))) (.fork (.fork (.fork (leaf 47514288148) (leaf 51714195)) (.fork (leaf 52883652708) (leaf 456932729593))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 469416502039)) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 681)) (.fork (leaf 473577759523) (leaf 4407755))) (.fork (.fork (leaf 136905372803241) (leaf 136905775440055)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1267728283084220669928156954752)) (.fork (leaf 4407759) (leaf 405655298797))) (.fork (.fork (leaf 4276565) (leaf 911196409186092210183895384112)) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 50255841)) (.fork (leaf 123709622509721) (leaf 404984128237))) (.fork (.fork (leaf 58384741) (leaf 50467438656)) (leaf 4530727))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4260175)) (.fork (leaf 940910596906454227163330347068) (leaf 70927023824991))) (.fork (.fork (leaf 132506789404841) (leaf 762606125262424593148619816980)) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 56711925)) (.fork (leaf 4325725) (leaf 12644987756547))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4342045)) (leaf 50993211))) (.fork (.fork (.fork (leaf 50419701) (leaf 53188935)) (.fork (leaf 464718308107) (leaf 47832447000599))) (.fork (.fork (leaf 443643552467) (leaf 127008828350631)) (leaf 822053845287149898848545570828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 17 35 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC false 14 29 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(monoC false 18 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(monoC true 3 1 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 56859399)) (.fork (leaf 413172409089) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 1134023806189564056888371396682)) (leaf 107211175518211))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 37933755179011)) (.fork (leaf 51861669) (leaf 4506057))) (.fork (.fork (leaf 42686259806) (leaf 140204578824415)) (leaf 391694951111)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 66524279119913)) (.fork (leaf 4497955) (leaf 68727732084829))) (.fork (.fork (leaf 50599947) (leaf 1084492905179650891422031331382)) (leaf 4473241))) (.fork (.fork (.fork (leaf 4292893) (leaf 1044890913106860332580175134758)) (.fork (leaf 70926620696633) (leaf 402030977763))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 443375084243)) (leaf 72018749874179))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 88521357615255)) (.fork (leaf 140204578824383) (leaf 649))) (.fork (.fork (leaf 4227337) (leaf 26941189365801)) (leaf 46843117578))) (.fork (.fork (.fork (leaf 4522401) (leaf 1193447346517305449837751713954)) (.fork (leaf 122606352326811) (leaf 99517815234611))) (.fork (.fork (leaf 34636696870935) (leaf 1049828770395719859609753681960)) (leaf 53152120936)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 52346716252)) (.fork (leaf 85214231748619) (leaf 141302345474265))) (.fork (.fork (leaf 123709085573265) (leaf 72019286777859)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 5014111)) (leaf 124808194449539)) (.fork (.fork (leaf 4473319) (leaf 4374835)) (leaf 4506063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC false 27 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC false 5 10 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel)),(incC false 12 24 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 15976151900248694787)) (.fork (leaf 4522497) (leaf 123709085556937))) (.fork (.fork (leaf 405118362349) (leaf 132506789404873)) (leaf 35736342749201))) (.fork (.fork (.fork (leaf 4538825) (leaf 141303956119745)) (.fork (leaf 1059748007188411278803332268172) (leaf 50780193))) (.fork (.fork (leaf 453979579121) (leaf 53385567)) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1010224360840251973481186525208)) (.fork (leaf 53959077) (leaf 141303956119769))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 54155709)) (leaf 413038174977))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1228113899115955198964373520496)) (.fork (leaf 139100905971885) (leaf 4407695))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 40266702889)) (leaf 40133315338247))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 1049843277800734667185996234792)) (.fork (leaf 57416523) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 4473299)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 47961801) (leaf 44025258081)) (.fork (leaf 4227449) (leaf 130304812884013))) (.fork (.fork (leaf 50812965) (leaf 1238016210762704572061983604852)) (leaf 119309428007063)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 18144022454295)) (.fork (leaf 4473315) (leaf 112707257475149))) (.fork (.fork (leaf 88521357598865) (leaf 4489729)) (leaf 58383297))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 69825364353055)) (.fork (leaf 52229017165851) (leaf 114912724082765))) (.fork (.fork (leaf 138001260109979) (leaf 50616333)) (leaf 1178595087991454503742496538716))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(incC false 19 39 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1168690358751333830316596461656)) (.fork (leaf 130303739076653) (leaf 53221707))) (.fork (.fork (leaf 53926305) (leaf 38521659407)) (leaf 70926621139049))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 62128917192721)) (.fork (leaf 57449295) (leaf 99509896421429))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 127004935774343)) (leaf 123709890928845)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4506087)) (.fork (leaf 123709085196433) (leaf 58384737))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 53689057392)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4456929)) (.fork (leaf 457066963705) (leaf 33538661785629))) (.fork (.fork (leaf 53332689936415) (leaf 56154801)) (leaf 54680061))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 18143888220177)) (.fork (leaf 100617059360903) (leaf 15971647750865510403))) (.fork (.fork (leaf 55531042021381) (leaf 112706183602245)) (leaf 4440557))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4456897)) (.fork (leaf 4309361) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 68725718556701) (leaf 990405230067978467210733617168)) (leaf 139105067180253)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 103915459813421)) (.fork (leaf 4432411) (leaf 106115557138605))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4309289)) (leaf 400957104865))) (.fork (.fork (.fork (leaf 57285435) (leaf 119311039013061)) (leaf 98)) (.fork (.fork (leaf 127007083520135) (leaf 57482067)) (leaf 124801348558915))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 400554402529)) (.fork (leaf 29138736029701) (leaf 114912724066501))) (.fork (.fork (leaf 50976825) (leaf 4538829)) (leaf 56171187))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 124802288148579)) (.fork (leaf 635) (leaf 4440525))) (.fork (.fork (leaf 48322293) (leaf 51697809)) (leaf 4325755)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 475322802985)) (.fork (leaf 101716972740661) (leaf 64328745918563))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 846815668756404478836625522758)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 51878055)) (.fork (leaf 58186665) (leaf 70926889590881))) (.fork (.fork (leaf 70926889607261) (leaf 131403384938543)) (leaf 44535523156043))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 117110136316053)) (.fork (leaf 56482521) (leaf 58219437))) (.fork (.fork (leaf 95111044505613) (leaf 69825498701903)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 18143619719177)) (.fork (leaf 55401045) (leaf 135805726941411))) (.fork (.fork (leaf 53795217) (leaf 47596229)) (leaf 54122937)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4358465)) (.fork (leaf 91818818592899) (leaf 4473303))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 102814740275227)) (leaf 88520954929301))) (.fork (.fork (.fork (leaf 42145980485) (leaf 141303419363537)) (.fork (leaf 54876693) (leaf 4407779))) (.fork (.fork (leaf 124805644050563) (leaf 5218508)) (leaf 141304224751809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC false 11 23 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 8 1 (by decide)),(monoC false 26 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(incC false 4 9 1 (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 54431396159491)) (.fork (leaf 128108608643271) (leaf 62126769446957))) (.fork (.fork (leaf 4440523) (leaf 4243755)) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4309257) (leaf 51140685)) (.fork (leaf 56531679) (leaf 47380054034))) (.fork (.fork (leaf 444985893593) (leaf 16084238292916330507)) (leaf 53332287332425)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 61028197523471)) (.fork (leaf 4555177) (leaf 4440501))) (.fork (.fork (leaf 55614063) (leaf 1138976170883411369896697168012)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 56679153) (leaf 50386929)) (.fork (leaf 4506061) (leaf 44535120011273))) (.fork (.fork (leaf 141304358969569) (leaf 4489633)) (leaf 50403315))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 66526963769417)) (.fork (leaf 70926621089897) (leaf 69826975031351))) (.fork (.fork (leaf 138003407790235) (leaf 62129722662957)) (leaf 4276521))) (.fork (.fork (.fork (leaf 4424189) (leaf 409816556279)) (.fork (leaf 66526426767385) (leaf 51129505521691))) (.fork (.fork (leaf 464852542219) (leaf 119311441764563)) (leaf 25839664226311)))) (.fork (.fork (.fork (.fork (leaf 399346295515) (leaf 4522461)) (.fork (leaf 101716973658265) (leaf 123710025113807))) (.fork (.fork (leaf 130303739125805) (leaf 4391293)) (leaf 4489675))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 125906229502117)) (leaf 4342025)) (.fork (.fork (leaf 31339638497305) (leaf 4243741)) (leaf 96218610196615))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(monoC false 19 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 10 20 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1124119076506712518494186946630)) (.fork (leaf 132503030833297) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 4587983) (leaf 1124119076801887445271303995462)) (leaf 965653078595662189055595044870))) (.fork (.fork (.fork (leaf 52091073) (leaf 1228113899115955196763739390064)) (.fork (leaf 141302345244833) (leaf 4211031))) (.fork (.fork (leaf 47834058006599) (leaf 4260151)) (leaf 48588161060)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 57730333745161)) (.fork (leaf 4522463) (leaf 577))) (.fork (.fork (leaf 57056031) (leaf 34638307647519)) (leaf 1158785629363639204299945443412))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 64328208916533)) (.fork (leaf 461362455301) (leaf 1105924))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 55237185)) (leaf 106113677910169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4276563)) (.fork (leaf 4227405) (leaf 4424089))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 226)) (leaf 1084509830362490931464203714614))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 106115288703145)) (.fork (leaf 54532587) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4334095) (leaf 441898509007)) (leaf 44535120437257)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4440451)) (.fork (leaf 49527799858) (leaf 4260209))) (.fork (.fork (leaf 397735486167) (leaf 132504104607917)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 54696447) (leaf 24740957921293)) (.fork (leaf 99509627953173) (leaf 52631811))) (.fork (.fork (leaf 56187573) (leaf 61027123585067)) (leaf 41877512257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 28 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 38655893521)) (.fork (leaf 4473255) (leaf 625))) (.fork (.fork (leaf 4407775) (leaf 22541666230281)) (leaf 443509318355))) (.fork (.fork (.fork (leaf 154) (leaf 114912858316945)) (.fork (leaf 4342093) (leaf 53332555702301))) (.fork (.fork (leaf 4227457) (leaf 53331750363153)) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53957525620)) (.fork (leaf 4227429) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424097) (leaf 118210990497927)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 734096635537178628)) (.fork (leaf 136905372803303) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 14844279480323) (leaf 67627415068771)) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 4473223)) (.fork (leaf 62127843385361) (leaf 50960439))) (.fork (.fork (leaf 4391269) (leaf 911196409186092210184164016176)) (leaf 136904835801289))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 390084141765)) (.fork (leaf 35736342732817) (leaf 66528305913909))) (.fork (.fork (leaf 106113677861009) (leaf 48722395174)) (leaf 74225826193411)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58384695)) (.fork (leaf 105015105871919) (leaf 56302275))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 127008962797667)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 395990442709) (leaf 950815326183454880137596502112)) (.fork (leaf 1247920940039705215139034103928) (leaf 4555257))) (.fork (.fork (leaf 50763807) (leaf 4489713)) (leaf 123709622067353))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 85221614641283)) (.fork (leaf 120406926319643) (leaf 4358445))) (.fork (.fork (leaf 118211661586583) (leaf 440556167885)) (leaf 51320931))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 56498907)) (.fork (leaf 455456154355) (leaf 66524279119897))) (.fork (.fork (leaf 53330676293661) (leaf 70926620958809)) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 62128917192783)) (.fork (leaf 861672762837928402911926845516) (leaf 56875785))) (.fork (.fork (leaf 18143082831881) (leaf 475188568873)) (leaf 629))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 136904298930389)) (.fork (leaf 53331750395977) (leaf 7129))) (.fork (.fork (leaf 95115071037453) (leaf 4489711)) (leaf 51894441))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 50735906884)) (.fork (leaf 423508435741) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 4571561) (leaf 116008879808643)) (leaf 40134925950983))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1030033819615609698666218192928)) (.fork (leaf 1119166712108040132263515553860) (leaf 4473285))) (.fork (.fork (leaf 4522423) (leaf 52451565)) (leaf 69823350956087)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 4276579)) (.fork (leaf 4276533) (leaf 141304358904033))) (.fork (.fork (leaf 107211712913411) (leaf 4309323)) (leaf 114912858284231))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4334095)) (.fork (leaf 47648522262) (leaf 4276581))) (.fork (.fork (leaf 403507553001) (leaf 55630449)) (leaf 57269049))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 13 27 3 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 57731139264581)) (.fork (leaf 4424133) (leaf 469148033815))) (.fork (.fork (leaf 52418793) (leaf 47782756376)) (leaf 4440573))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 135804653068439)) (.fork (leaf 69826572574767) (leaf 464584073995))) (.fork (.fork (leaf 141302345474209) (leaf 417736368909)) (leaf 467402990357)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4424141)) (.fork (leaf 58384761) (leaf 50870140998))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 42951385169)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 95119232573485)) (.fork (leaf 53778831) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 57105189) (leaf 49125207)) (leaf 4309293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 8246941245443)) (.fork (leaf 51124299) (leaf 30239724216359))) (.fork (.fork (leaf 4342109) (leaf 51337317)) (leaf 4588001))) (.fork (.fork (.fork (leaf 4506029) (leaf 451160662759)) (.fork (leaf 39033266823171) (leaf 89619258433539))) (.fork (.fork (leaf 47421063) (leaf 26)) (leaf 135805190037671)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 100615582834823)) (.fork (leaf 136905372803273) (leaf 443777786579))) (.fork (.fork (leaf 58384665) (leaf 52232641470487)) (leaf 52435179))) (.fork (.fork (.fork (leaf 51681423) (leaf 62127843418185)) (leaf 98416693764227)) (.fork (.fork (leaf 55761537) (leaf 107212249784323)) (leaf 62128917192781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩,⟨⟨(monoC false 30 9 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(monoC false 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC false 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4522391)) (.fork (leaf 4432411) (leaf 58384671))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 55810695)) (leaf 47978187))) (.fork (.fork (.fork (leaf 56728311) (leaf 136903762043081)) (.fork (leaf 69827243729007) (leaf 4260167))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 396258910933)) (leaf 50010051)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 138001260044443)) (.fork (leaf 4211023) (leaf 52271319))) (.fork (.fork (leaf 70926889525313) (leaf 49256295)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 455724622579) (leaf 13745036271623)) (.fork (leaf 96217938911367) (leaf 123709085573321))) (.fork (.fork (leaf 58384725) (leaf 52642485)) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 140204578398331)) (.fork (leaf 4227417) (leaf 4260159))) (.fork (.fork (leaf 4342099) (leaf 688339999733882083300511727622)) (leaf 1138976170883411369896697167948))) (.fork (.fork (.fork (leaf 467537224469) (leaf 442032743119)) (.fork (leaf 72019286728707) (leaf 34637770743847))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 99517816152117)) (leaf 26939175854089)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4588013)) (.fork (leaf 55204413) (leaf 88521357615247))) (.fork (.fork (leaf 22541129293831) (leaf 4407683)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 767577834835439091427274178582)) (.fork (leaf 47235773) (leaf 112705378295877))) (.fork (.fork (leaf 69823216672815) (leaf 66528037642341)) (leaf 35736342700049))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(monoC false 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(incC false 8 17 4 (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC false 2 5 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 428072395559)) (.fork (leaf 1158785629363652716749034520660) (leaf 67627817787491))) (.fork (.fork (leaf 139104664330421) (leaf 4505987)) (leaf 136905775440087))) (.fork (.fork (.fork (leaf 4391291) (leaf 127005875364007)) (.fork (leaf 123709622493385) (leaf 426595820325))) (.fork (.fork (leaf 106115691372719) (leaf 7147429601283)) (leaf 18144022437905)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 55777923)) (.fork (leaf 935920755438411884356153589818) (leaf 97318390292525))) (.fork (.fork (leaf 4440533) (leaf 455858856691)) (leaf 423374201629))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4260217)) (.fork (leaf 4456887) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53330676293663) (leaf 45099130993)) (leaf 4301323))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 48142047)) (.fork (leaf 11545476112387) (leaf 457335431929))) (.fork (.fork (leaf 4538769) (leaf 131404458745903)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 402433680099) (leaf 48990863402)) (.fork (leaf 822053845287203943693542785036) (leaf 4571567))) (.fork (.fork (leaf 4530727) (leaf 409682322167)) (leaf 414514750211)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 70927023825007)) (.fork (leaf 70926889525345) (leaf 46173003905))) (.fork (.fork (leaf 54663675) (leaf 137997233135739)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 56335047)) (leaf 70926889607285)) (.fork (.fork (leaf 53823291506) (leaf 97318390276241)) (leaf 113811198828687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(incC false 29 58 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC false 7 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 123705863905425)) (.fork (leaf 4325697) (leaf 43435608825863))) (.fork (.fork (leaf 55941783) (leaf 400420168417)) (leaf 4260193))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1188499817268455153417690808416)) (.fork (leaf 123710025162959) (leaf 48748329))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1188499817268455151218130681952)) (leaf 4596271)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 122610110881943)) (.fork (leaf 4210975) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 35738356211743) (leaf 96210421899279)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 4506097) (leaf 62129856700463)) (.fork (leaf 50796579) (leaf 136904835899561))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4260143)) (leaf 87421577486363))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4424117)) (.fork (leaf 57727649128457) (leaf 53332287348821))) (.fork (.fork (leaf 4292987) (leaf 4407687)) (leaf 99509896388659))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4227421)) (.fork (leaf 4522421) (leaf 455321920243))) (.fork (.fork (leaf 4587981) (leaf 466060649233)) (leaf 53331750412365)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4374825)) (.fork (leaf 4342047) (leaf 128107668906183))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 29139004497941)) (leaf 4210959))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1064700371882249584611865968686)) (.fork (leaf 132505178546321) (leaf 95115071037483))) (.fork (.fork (leaf 4235779) (leaf 140202833862863)) (leaf 119311441764553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 4 (by decide)),(incC false 11 23 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC false 10 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 990414902064898750246649135120)) (.fork (leaf 631) (leaf 4292891))) (.fork (.fork (leaf 465926415121) (leaf 137997233119339)) (leaf 62129454227497))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4227433)) (.fork (leaf 124802288083011) (leaf 54843921))) (.fork (.fork (leaf 404044489449) (leaf 55974555)) (leaf 1163737994057491022557568221270)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 68725987057741)) (.fork (leaf 95111849844781) (leaf 5021876))) (.fork (.fork (leaf 53332690051161) (leaf 4555249)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1119166712108022117865006071876)) (.fork (leaf 827006209981051255601953816590) (leaf 4243805))) (.fork (.fork (leaf 4407767) (leaf 76424849481731)) (leaf 51541311568))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 26941189365777)) (.fork (leaf 119307280507029) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 52617515) (leaf 1208304440340565946931072008296)) (leaf 4407719))) (.fork (.fork (.fork (leaf 4538837) (leaf 4456873)) (.fork (leaf 35737416605737) (leaf 132507057823917))) (.fork (.fork (leaf 64328477483107) (leaf 411293131515)) (leaf 31339772813337)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 130305886822477)) (.fork (leaf 665) (leaf 53331750412305))) (.fork (.fork (leaf 4292909) (leaf 52078248024)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 56367819) (leaf 141304358985967)) (leaf 53332690001951)) (.fork (.fork (leaf 48731943) (leaf 4211019)) (leaf 96218744414255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(incC false 13 27 7 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 50944053)) (.fork (leaf 22541129293829) (leaf 46574649350))) (.fork (.fork (leaf 54352341) (leaf 4260121)) (leaf 139103322218701))) (.fork (.fork (.fork (leaf 4473219) (leaf 4243789)) (.fork (leaf 402165211875) (leaf 4268551))) (.fork (.fork (leaf 51407077454) (leaf 42280214599)) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 62129722466349)) (.fork (leaf 655) (leaf 40134926082057))) (.fork (.fork (leaf 4407791) (leaf 679)) (leaf 130304007577645))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1138976170883411369896294056012)) (.fork (leaf 1010224360840251973481320841240) (leaf 124801751212099))) (.fork (.fork (leaf 127008828317795) (leaf 85222151577731)) (leaf 4456945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 49895349)) (.fork (leaf 68727597867061) (leaf 53332287299657))) (.fork (.fork (leaf 55530505183301) (leaf 58384719)) (leaf 43432789811215))) (.fork (.fork (.fork (leaf 52828443) (leaf 55990941)) (.fork (leaf 4424161) (leaf 408339981045))) (.fork (.fork (leaf 58203051) (leaf 43891023967)) (leaf 67627280851043)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 136903761928345)) (.fork (leaf 4555201) (leaf 35736342732825))) (.fork (.fork (leaf 53565813) (leaf 13745036271621)) (leaf 405252596461))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 55417431)) (.fork (leaf 68725718556749) (leaf 138003542139035))) (.fork (.fork (leaf 119309428072601) (leaf 1257824460501553204927940493436)) (leaf 866625127531766708720460480542))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC false 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC false 16 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 68725718491165)) (.fork (leaf 408071512821) (leaf 42334217674757))) (.fork (.fork (leaf 43756789853) (leaf 472235418401)) (leaf 123710025179297))) (.fork (.fork (.fork (leaf 58384713) (leaf 57728185999369)) (.fork (leaf 397601252055) (leaf 22541666164741))) (.fork (.fork (leaf 62125695672361) (leaf 49485699)) (leaf 4571537)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 57731139051561)) (.fork (leaf 4424129) (leaf 4325715))) (.fork (.fork (leaf 4588021) (leaf 414783218435)) (leaf 141303419347153))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4342033)) (.fork (leaf 54494462076) (leaf 106115288703129))) (.fork (.fork (leaf 134706081079523) (leaf 419347178255)) (leaf 46440415236))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 139103053717709)) (.fork (leaf 405386830573) (leaf 70927023808609))) (.fork (.fork (leaf 4571585) (leaf 130305886871629)) (leaf 4325661))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 431025546033)) (.fork (leaf 434515632827) (leaf 112713163448397))) (.fork (.fork (leaf 136905641205941) (leaf 881482221023039860632889884708)) (leaf 473980461859)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 408205746933)) (.fork (leaf 57039645) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 4374801) (leaf 4292929)) (leaf 4456927))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 26941055115281)) (.fork (leaf 48934106603603) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 135804653084887) (leaf 397869720279)) (leaf 4506089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(incC false 20 40 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC false 16 33 5 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(incC false 9 18 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 43488321625)) (.fork (leaf 4456905) (leaf 48934106488855))) (.fork (.fork (leaf 96214717030447) (leaf 1183547452611514839356069363806)) (leaf 123710025179351))) (.fork (.fork (.fork (leaf 4399639) (leaf 4571545)) (.fork (leaf 131407143526567) (leaf 643))) (.fork (.fork (leaf 53205321) (leaf 4489647)) (leaf 250)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 49272681)) (.fork (leaf 99517816021045) (leaf 112706183602251))) (.fork (.fork (leaf 56122029) (leaf 4571553)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4276531)) (.fork (leaf 49305453) (leaf 127005338427527))) (.fork (.fork (leaf 140204578660475) (leaf 112705378295821)) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 125907840344261)) (.fork (leaf 76425118900227) (leaf 53331750395921))) (.fork (.fork (leaf 122) (leaf 128108474425541)) (leaf 123705863954577))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4440565)) (.fork (leaf 50370543) (leaf 414246281987))) (.fork (.fork (leaf 457201197817) (leaf 4473305)) (leaf 671)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 46732801155093)) (.fork (leaf 593) (leaf 53332287234073))) (.fork (.fork (leaf 123709622493337) (leaf 4424137)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 53328528777233)) (.fork (leaf 46732801122309) (leaf 4489665))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 118209782145159)) (leaf 122606218076311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC false 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC false 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC false 19 5 (by decide)),(incC false 20 40 6 (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1109271653573446052925511303232)) (.fork (leaf 48929945346057) (leaf 141303419347177))) (.fork (.fork (leaf 4571523) (leaf 59930430972003)) (leaf 4555181))) (.fork (.fork (.fork (leaf 50198970428) (leaf 66526963769431)) (.fork (leaf 1129071441495703231432567619656) (leaf 120406926254107))) (.fork (.fork (leaf 70927023349823) (leaf 70927023743041)) (leaf 112707257376845)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53746059)) (.fork (leaf 4424105) (leaf 125908377215173))) (.fork (.fork (leaf 53017886822) (leaf 70925010329689)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 58384657)) (.fork (leaf 1183547452611514839355532492894) (leaf 4473333))) (.fork (.fork (leaf 132507192107241) (leaf 1143928535577249675704961974350)) (leaf 97318390243373))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 467805692693)) (.fork (leaf 70927023611969) (leaf 85221748859011))) (.fork (.fork (leaf 134702591025205) (leaf 70926084087873)) (leaf 4260161))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4424081)) (.fork (leaf 468879565591) (leaf 119311441666201))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 58384753)) (leaf 807196751205625974773244248070)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 128108608643239)) (.fork (leaf 4506055) (leaf 113810124972175))) (.fork (.fork (leaf 49665945) (leaf 95118829920301)) (leaf 4596271))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 54319569)) (leaf 50333204542)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 119311307448473)) (leaf 49436541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 136904835915977)) (.fork (leaf 136904298930329) (leaf 141303956299993))) (.fork (.fork (leaf 62127843418129) (leaf 4456855)) (leaf 911196408632676376074215096368))) (.fork (.fork (.fork (leaf 120409073868827) (leaf 757673105447744466510940487698)) (.fork (leaf 4424149) (leaf 54091759734))) (.fork (.fork (leaf 42334217707533) (leaf 67627683438643)) (leaf 55056939)))) (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 460288582399)) (.fork (leaf 401896743651) (leaf 4563499))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1143923699357457876775989264462)) (leaf 121510330736837))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 470624609051)) (.fork (leaf 5014110) (leaf 54499815))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 109411541508227)) (leaf 106114751766697))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 172)) (.fork (leaf 4506031) (leaf 2163392811492445440261135065858036871672676356))) (.fork (.fork (leaf 49993665) (leaf 70926889607277)) (leaf 439079592649))) (.fork (.fork (.fork (leaf 4506095) (leaf 35738221977645)) (.fork (leaf 49633173) (leaf 141304224768237))) (.fork (.fork (leaf 4276505) (leaf 57809787)) (leaf 56138415)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473289)) (.fork (leaf 4506001) (leaf 132507192107217))) (.fork (.fork (leaf 57465681) (leaf 123709622395033)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 58384681) (leaf 41743278143)) (.fork (leaf 4587977) (leaf 390218375877))) (.fork (.fork (leaf 45636067449) (leaf 127007486189767)) (leaf 435857973953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 15 3 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(incC false 12 24 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC false 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4538755)) (.fork (leaf 47834326425623) (leaf 130306155323469))) (.fork (.fork (leaf 400822870753) (leaf 99513654517813)) (leaf 49239909))) (.fork (.fork (.fork (leaf 4407763) (leaf 4522487)) (.fork (leaf 106114751783085) (leaf 4465183))) (.fork (.fork (leaf 461496689413) (leaf 478275953455)) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1005262323854377006304043515926)) (.fork (leaf 55073325) (leaf 72018481422339))) (.fork (.fork (leaf 96210421899303) (leaf 1005271996146404661023355322390)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 132506252353743)) (.fork (leaf 668530540958600925356459376646) (leaf 4587999))) (.fork (.fork (leaf 53008689) (leaf 44531361898505)) (leaf 132505178595473))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4227441)) (.fork (leaf 58399683) (leaf 136904835915945))) (.fork (.fork (leaf 4506083) (leaf 467671458581)) (leaf 120407194820635))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4243813)) (.fork (leaf 48174819) (leaf 57432909))) (.fork (.fork (leaf 575) (leaf 451026428647)) (leaf 4473301)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1158778375661147563935220793428)) (.fork (leaf 1163737994057491022556762914902) (leaf 4366867))) (.fork (.fork (leaf 4489697) (leaf 132506252353741)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 4407727) (leaf 1010224359954776731096469012504)) (leaf 4440531)) (.fork (.fork (leaf 66527500738601) (leaf 22541666164743)) (leaf 5218911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC false 7 3 (by decide)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 136905641074869)) (.fork (leaf 47111585806) (leaf 51675545682))) (.fork (.fork (leaf 128108608430249) (leaf 66528440148023)) (leaf 138001394393243))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 133)) (.fork (leaf 35737953558581) (leaf 69827109511223))) (.fork (.fork (leaf 469013799703) (leaf 4522393)) (leaf 411158897403)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4522493)) (.fork (leaf 52615425) (leaf 46734412161093))) (.fork (.fork (leaf 44964896879) (leaf 4465183)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 48682785) (leaf 1129071441200555326253214793800)) (.fork (leaf 4301323) (leaf 418944475919))) (.fork (.fork (leaf 411561599739) (leaf 66526963769429)) (leaf 139104127393965))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 14844413698051)) (.fork (leaf 1188499817268455153417153937504) (leaf 4366867))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4972590)) (leaf 4456961))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 134702322573365)) (.fork (leaf 24740152582149) (leaf 118207768879239))) (.fork (.fork (leaf 55528894341157) (leaf 140203773255855)) (leaf 402299445987)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 114909770817679)) (.fork (leaf 6425) (leaf 51484791))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 56695539)) (leaf 55958169))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 57252663)) (.fork (leaf 4210987) (leaf 4456849))) (.fork (.fork (leaf 58022805) (leaf 66524279136309)) (leaf 35737416605713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(monoC false 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 127008828055651)) (.fork (leaf 95117218521101) (leaf 51550335))) (.fork (.fork (leaf 388607566527) (leaf 132506252353681)) (leaf 127008023060679))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4407751)) (.fork (leaf 4309265) (leaf 125909316690019))) (.fork (.fork (leaf 4489679) (leaf 132506789388489)) (leaf 4210991)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 40133315338245)) (.fork (leaf 140204713140347) (leaf 69825364418639))) (.fork (.fork (leaf 17043571204103) (leaf 48715557)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4260119)) (.fork (leaf 48857825) (leaf 103916265447477))) (.fork (.fork (leaf 35737416622125) (leaf 57990033)) (leaf 1119161876109595754168954421316))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 141304358969537)) (.fork (leaf 16079734143533146123) (leaf 400688636641))) (.fork (.fork (leaf 109411004637315) (leaf 48933703852041)) (leaf 114912724066449))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4522489)) (.fork (leaf 141304358772929) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 99515801968661) (leaf 4358523)) (leaf 5218380)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 53401953)) (.fork (leaf 871577492225609516479488393248) (leaf 403641787113))) (.fork (.fork (leaf 52232775720983) (leaf 50436087)) (leaf 47601309))) (.fork (.fork (.fork (leaf 4456857) (leaf 476665144109)) (leaf 134702322458677)) (.fork (.fork (leaf 439213826761) (leaf 123709622460617)) (leaf 476799378221))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩⟩,⟨⟨(incC false 3 6 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 11 23 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(monoC false 19 9 (by decide))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 891386950410734484999266435112)) (.fork (leaf 53332555767837) (leaf 4538849))) (.fork (.fork (leaf 66527500640313) (leaf 54628696190)) (leaf 52822711))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 470356140827)) (.fork (leaf 473846227747) (leaf 4260223))) (.fork (.fork (leaf 4473237) (leaf 4440541)) (leaf 42336097181701)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1208304440598833875863278518376)) (.fork (leaf 112711552868493) (leaf 99509359386645))) (.fork (.fork (leaf 66526426882073) (leaf 96216999387271)) (leaf 4358525))) (.fork (.fork (.fork (leaf 53420589164) (leaf 48551697)) (.fork (leaf 44533509398537) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 4292907) (leaf 134702859460661)) (leaf 470758843163))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1247920940039705221737177612408)) (.fork (leaf 1228113899115946189564484649072) (leaf 461630923525))) (.fork (.fork (leaf 4374827) (leaf 4243797)) (leaf 639))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 871577492225609515379708264480)) (.fork (leaf 114912858284177) (leaf 58384705))) (.fork (.fork (leaf 96214716899367) (leaf 49059663)) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 52074687)) (.fork (leaf 55530505150469) (leaf 48158433))) (.fork (.fork (leaf 4424177) (leaf 68725987057749)) (leaf 4407799))) (.fork (.fork (.fork (leaf 4260137) (leaf 4555189)) (.fork (leaf 4497955) (leaf 4292895))) (.fork (.fork (leaf 44531361882121) (leaf 4522453)) (leaf 767577834835439091427274276886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(monoC false 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC false 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 99513654550581)) (.fork (leaf 58384693) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 94018647187587) (leaf 51132995575837)) (leaf 1143928535060736335292688089166))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 931005867666333557036501631032)) (.fork (leaf 1228113899115955198964373258352) (leaf 4588033))) (.fork (.fork (leaf 4473321) (leaf 4456951)) (leaf 599)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4211015)) (.fork (leaf 48856629288) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 4424109) (leaf 66527500738633)) (leaf 4456879))) (.fork (.fork (.fork (leaf 4424193) (leaf 792339658304644129070137147424)) (.fork (leaf 4407703) (leaf 657))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136904835670185)) (leaf 4522465))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 53002939)) (.fork (leaf 4473335) (leaf 891386950410702958152473182248))) (.fork (.fork (leaf 49796268086) (leaf 47994573)) (leaf 4292939))) (.fork (.fork (.fork (leaf 54139323) (leaf 466194883345)) (.fork (leaf 114912724033613) (leaf 48497367))) (.fork (.fork (leaf 57662313) (leaf 55531042054213)) (leaf 4440493)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 72022508003331)) (.fork (leaf 48934106505241) (leaf 26940249612297))) (.fork (.fork (leaf 7194383321030331514884) (leaf 54712833)) (leaf 53942691))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 51517563)) (.fork (leaf 58384717) (leaf 4473257))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 123705863954585)) (leaf 56351433))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC false 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 440690401997)) (.fork (leaf 464449839883) (leaf 412903940865))) (.fork (.fork (leaf 70927023808577) (leaf 29140078338053)) (leaf 67627146567723))) (.fork (.fork (.fork (leaf 54860307) (leaf 4227345)) (.fork (leaf 4391263) (leaf 53762445))) (.fork (.fork (leaf 4358513) (leaf 141303956250849)) (leaf 1153833264669796396540917596242)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 124805778268291)) (.fork (leaf 583) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 136901614280873) (leaf 4571565)) (leaf 4210999))) (.fork (.fork (.fork (leaf 53598585) (leaf 89619526868995)) (.fork (leaf 99517413531813) (leaf 53332287348761))) (.fork (.fork (leaf 4522451) (leaf 57072417)) (leaf 4227357))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 130307497681093)) (.fork (leaf 4538777) (leaf 127005338443943))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 134702322327605)) (leaf 106114751766673))) (.fork (.fork (.fork (leaf 51304545) (leaf 57826173)) (.fork (leaf 51138609226) (leaf 52480950366))) (.fork (.fork (leaf 647) (leaf 708149458509379421723259224078)) (leaf 4505997)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 47245819920)) (.fork (leaf 138003407855771) (leaf 62125695688749))) (.fork (.fork (leaf 424985010975) (leaf 4489709)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 822053845287203942044074016780)) (.fork (leaf 114909770817677) (leaf 55531042086981))) (.fork (.fork (leaf 136905775308983) (leaf 70925010329693)) (leaf 1064700371882249584611865968782))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC false 19 39 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(monoC true 28 9 (by decide))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 48185458718)) (.fork (leaf 52212482138) (leaf 141304224686305))) (.fork (.fork (leaf 52228882915343) (leaf 54893079)) (leaf 4587989))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 70926889590897)) (.fork (leaf 132507057627309) (leaf 29139004465157))) (.fork (.fork (leaf 113811198697607) (leaf 85214097530899)) (leaf 96218475782191)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 69827109511255)) (.fork (leaf 130) (leaf 134705544192197))) (.fork (.fork (leaf 135805190037703) (leaf 66524816023605)) (leaf 4358463))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4243757)) (.fork (leaf 29140078370853) (leaf 473711993635))) (.fork (.fork (leaf 131403384741935) (leaf 62127843434573)) (leaf 4268551))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 1064700371882245078263190896686)) (.fork (leaf 85214097530891) (leaf 131405666967751))) (.fork (.fork (leaf 40132468775) (leaf 119311039013063)) (leaf 114908697059469))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 139105066262651)) (.fork (leaf 1064700371365736244199323451438) (leaf 423642669853))) (.fork (.fork (leaf 140203907735727) (leaf 139105067032699)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 42414448713)) (.fork (leaf 458812007165) (leaf 4260135))) (.fork (.fork (leaf 72022507954179) (leaf 1158785629216065251710269030484)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 4325659) (leaf 1242968575345848894931856703606)) (leaf 55253571)) (.fork (.fork (leaf 641) (leaf 425119245087)) (leaf 1242968575382764907674482425974))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 55827081)) (.fork (leaf 426461586213) (leaf 72019286745091))) (.fork (.fork (leaf 100616656707719) (leaf 4473271)) (leaf 57088803))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 80823165411331)) (.fork (leaf 414380516099) (leaf 119311441272983))) (.fork (.fork (leaf 623) (leaf 53332555735117)) (leaf 4456953)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4342113)) (.fork (leaf 1030033819615609698666218127392) (leaf 34636696870927))) (.fork (.fork (leaf 51173457) (leaf 62127843434569)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 97318524526737)) (.fork (leaf 54303183) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 44) (leaf 35736342749209)) (leaf 4358451))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 742796666782183246296282071052)) (.fork (leaf 141303956250817) (leaf 445120127705))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 124808731320451)) (leaf 48699171))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 49076049)) (.fork (leaf 4227373) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 54762930304) (leaf 39058595863)) (leaf 136901614280857)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 102814740209691)) (.fork (leaf 101716973494325) (leaf 57219891))) (.fork (.fork (leaf 132503030849709) (leaf 52058301)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1178595087880760525202285363292)) (.fork (leaf 132507192058031) (leaf 56924943))) (.fork (.fork (leaf 113809185431687) (leaf 53286355050)) (leaf 48317141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC false 28 57 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 132507191861423)) (.fork (leaf 70927023825015) (leaf 48338679))) (.fork (.fork (leaf 123708011454609) (leaf 52238547)) (leaf 58006419))) (.fork (.fork (.fork (leaf 50223069) (leaf 478410187567)) (.fork (leaf 80823433846787) (leaf 18144022454287))) (.fork (.fork (leaf 124802288099427) (leaf 48934106603545)) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 43085619283)) (.fork (leaf 50026437) (leaf 97318389293101))) (.fork (.fork (leaf 69827243728991) (leaf 43433863553039)) (leaf 4342043))) (.fork (.fork (.fork (leaf 51910827) (leaf 49649559)) (.fork (leaf 645) (leaf 53975463))) (.fork (.fork (leaf 112713566101581) (leaf 35738356146207)) (leaf 58384669))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 141303419363565)) (.fork (leaf 53332287348809) (leaf 4571575))) (.fork (.fork (leaf 55220799) (leaf 48933972287513)) (leaf 45631544647683))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 55530236715013)) (.fork (leaf 132507192074449) (leaf 141303419248833))) (.fork (.fork (leaf 52254933) (leaf 4473337)) (leaf 118211393167559)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4440517)) (.fork (leaf 419078710031) (leaf 69823216607263))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 407266108143)) (leaf 653673446877058986333161201670))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 124801751228515)) (leaf 411427365627)) (.fork (.fork (leaf 52232641437767) (leaf 1267728283084220674327277469824)) (leaf 54335955))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(monoC false 29 9 (by decide))⟩,(monoC true 29 9 (by decide))⟩⟩,⟨⟨⟨(monoC false 18 7 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(monoC false 15 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 23 46 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC false 15 30 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 472369652513)) (.fork (leaf 123709085556881) (leaf 4555237))) (.fork (.fork (leaf 106115288719541) (leaf 827006209981051255601953849358)) (leaf 45501833335))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 131405532487823)) (.fork (leaf 437603017411) (leaf 61029271330831))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 123709085573325)) (leaf 49930502200)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4235779)) (.fork (leaf 47617695) (leaf 55040553))) (.fork (.fork (leaf 141302345490653) (leaf 122610110881991)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 817101480593356630685620125706)) (.fork (leaf 4227353) (leaf 101715631349911))) (.fork (.fork (leaf 117111747322053) (leaf 1163730740281207899548793618518)) (leaf 463241732871))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 69825498701855)) (.fork (leaf 132505178595533) (leaf 140204578889967))) (.fork (.fork (leaf 50075595) (leaf 432904823479)) (leaf 136904298930377))) (.fork (.fork (.fork (leaf 4227425) (leaf 39192829977)) (.fork (leaf 615) (leaf 633))) (.fork (.fork (leaf 48895803) (leaf 47830836387863)) (leaf 140204444672231)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 132505178579089)) (.fork (leaf 47797941) (leaf 68726792429613))) (.fork (.fork (leaf 130307497500845) (leaf 4211043)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 851768033450251791294456725528)) (.fork (leaf 137997233119347) (leaf 140204577906811))) (.fork (.fork (leaf 4489725) (leaf 438945358537)) (leaf 51533949))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC false 4 2 (by decide)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 9 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 55024167)) (.fork (leaf 4276535) (leaf 128107668906181))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4211027)) (leaf 53554823278))) (.fork (.fork (.fork (leaf 601) (leaf 57730333745223)) (.fork (leaf 80814775779332) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 44535388905489) (leaf 4260111)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 4555265)) (.fork (leaf 4587985) (leaf 4505991))) (.fork (.fork (leaf 42682916941) (leaf 123708011454623)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 4227393) (leaf 51272843340)) (.fork (leaf 57645927) (leaf 585))) (.fork (.fork (leaf 51353703) (leaf 4489645)) (leaf 55433817))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 51370089)) (.fork (leaf 458543538941) (leaf 139104664461493))) (.fork (.fork (leaf 47814327) (leaf 460154348287)) (leaf 58384685))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 58384765)) (.fork (leaf 421897626393) (leaf 56515293))) (.fork (.fork (leaf 48051224604) (leaf 124807791796355)) (leaf 53582199)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 66528306044981)) (.fork (leaf 35738356211759) (leaf 124806046703747))) (.fork (.fork (leaf 134704738771141) (leaf 135805324288227)) (leaf 56892171))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 122609976631495)) (leaf 40669405231)) (.fork (.fork (leaf 4588017) (leaf 1218209169838954549289179250796)) (leaf 61027123585039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC false 24 11 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 3 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(incC false 25 51 8 (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c241898cc11ffa3ffc6f58df11ff53ffe7ff83ab13a22c2422083131a7202a476d86709fff050c3038b8d1f7237a46018ed31daa19c469c8867088227427fecded1be63fee6c28fb918063fe652f8b8c9fef392469f4ff587b6141c2df4ff39f820ae40748b3d175227b46bf8d350dfe3fbc29c87e70c32250c506818d07423dd415983ed0ec60d9c7b881a10a223fc63528a6a9fdf3f042e884a11fba06841b3876307d93fb61748a509fd737bc6fa89a504813fa67848fe29fcb16d45c2870b0bb23c240e280850fde2a247f24fe7972e1f5461a8a6b1fb53f966d7803f102e3f8e41b8e2706fd3f866f78df51b0a3ee4601807d171a297c7efc5630ce13f760f4860f10e61a947edc5111ede0aca7ecc8371f9e3c1c6b08671062602a27ebc31500fd3f5665e8fd09fa721847e8c9f10b153f3e7e78e2706fd3f3e41b8f0506fe38a469c4fcd8b463f2e7548a069f933aac7578fc78b463e8c5034fc587da3f0e73d8bce9f8334047dfcc591f7b36542354fbb820a32345aa84db1b893ee648d87a29f6f11c43894fb596621c4a7d9cc5f0e253ec64fe87129f5f1da43894fad9a961c4a7d5c713109a094a7d4c7130726094a7d3c7130252094a7d2c71316ee094a7d1c7130976094a7d0c79b10953e7e16f884a9f3b14dc4254f9b80f2212a7cccd7d10953e5e5e88a449f2b1dd45224f93856e29127c8c51314893e3e02b8a449f1b35645224f8b91e629127c4c43914893e1e57f8a449f0b1a3c5224f83996e29127c0c85714893dfe1d18a449efb294c5224f7b826a29127bcc97114893dde522883b0bd13dd652283830bd13dce52281150bd13dc65228d3b0bd13dbe5228ae50bd13db6389827902493dae38984d702493da6389801d02493d9e3898dc302493d965228a4f096d3d8e52285f1096d3d865228131096d3d7e5228b7f096d3d76674884a9eb7049444687129eb304941e487129eaf049454087129eab049430d87129ea710144254f51958a212a7a7c65710953d360d2884a9e972fb44254f498f16212a7a3c2cf10953d164c7884a9e8714ac4254f4180da212a79fc50910953cf6425804b071d3cee4258d49071d3ce642588e9071d3cde4258429071d3cd64258af3071d3cce4258683071d3cc642581cd071d3cbe4258c11071d3cb642587b3071d3cae42582f9071d3ca642589b5071d3c9e4258cad071d3c9625b80d914893c8e25b8cff14893c8625b889714893c7e25b83d914893c763e981249e3715c40924f19999a049278bc87102493c56092810b16e93c4e0928d3316e93c4609288cf16e93c3e092841516e93c360928ad916e93c2e092866b16e93c2609281b716e93c1e0928c0116e93c16092879d16e93c0e0928a55096d3c0609285f5096d3bfe0928137096d3bf60928b83096d3bee243884a9df312dc37281249def12dc11381249deb12dc63981249de712dc40a81249de3050425b4eef971612da776c72b096d3bae13d84b69dd3136425b4ee7803e12da772c4b7035a0002771c4b717ea0002770c4b70f26000276fc4b705aa000276ec4b7132e000276dc4b70a5e000276cc4b700e2000276bc4b71aea000276ac4b7121e0002769c4b708a60002768c63904a53b3e0bf82529d9b0abc1294ecb8a1a094a764c04f04a53b1e6a882529d8b23b41294ec3885e094a760c09304a53afe65882529d7b0e641294ebb9496094a75cc5ed04a53ade1298ddf0e253ad612989770e253ace25682529d63094c51e87129d5f094c2ef87129d5b094c47087129d57094c21087129d53094c57687129d4f094c58585e89d4b094c34e85e89d47094c0f185e89d43094c61685e89d3f16041c74e9d81860e3a74dccdf071d3a66441838e9d2f0f041c74e9594f20e3a749c5e90c2e094a748c5e902b2094a747c5e9174a094a746c5e90e86094a745cc990bd13a2641a85e89d0f0df42f44e85946617a2741c5e90f422912740c2e50bd139fe2f4853d148939f62f48d83148939ee2f48919148939e62f487e9148939de2f4832f148939d62f489ef148939ce2f48839000139c62f48381000139be6d4838e9cdb07c41c74e6b98720e3a734c7db071d399e191838e9ccb278c1c74e638afa0e3a730ccd7071d397e43e838e9cbb0eec1c74e5b94e20e3a72cc38f0122212a72bc38f195e212a72ac84f071d394e1c78395109539461c787151095393e1c78259109539361c784bd1095392e1c78ddd109539261c781191095391e2db838e9c8b1bdc5ba4e43846e2dd2720cc8f16e938fe1b88b749c7b17245ba4e3b820e2dd271ccd2f16e938de4648b749c6b35e45ba4e3396ea03040924e3191022dd2717cb7509e20492716cb75005e0492715cb7508ee0492714cb75166e0492713cb750da60492712cb750cde0002711cb7503760002710c38f0876212a70fc1d7071d3876611838e9c371f041c74e1986160e3a70bc9c5071d38562ad838e9c27000442d8b749c2300041d28b749c1f15d40004e0d816a0002705ccd10001382643a80009c0f24c40004e0588da0002701cb2d000138060008631096d37fe0008bbd096d37f60008765096d37ee0008049096d37e600088e7096d37de0008af1096d37d60008681096d37ce0008c0f096d37c600087b1096d37be00082f7096d37b6000854d096d37ae000808f096d37a60008cab096d) (q (ReplayFast.packedGroup 6 0x3f3e24488fb0a3e1dfc68b8a15129a3f3a8bcc7f916e145de46f8244a2eb2f647e851739db23b7c7ec51719df63e84301841f157145be1c58747013145b67048c48a2d712c46f351699e8a3bec7b18f5f193a455c5f05167953634628b2c3a9143d458e5e190d101c945860ce86510f4d457e4b9915d89d216428adc77b1fa1456664584c2a2af346454d8ddaa2ab1bcc391515391be2ae28a8cf9b1551453e52d8fd0a29b104c8a5ca9b055945264659147896200528a2cde70962374a808cee31dbe34e46fb8e2d1ffa19c480885631f9e30a44a6913f11f5450e89b85591cfa450602d89c3170a1c2c2ec81c5010a1fbc28a83a11db23b7c7718ee51fb2090418983d109123c2480a837f142a40443bf8e2d1ac234e280ace271c5220dc69c894d202944fe68b877ea26f09bc64f81170f52362c4f981671e123c34788913d06fe3fa47149119129a34e43128d1704821dfc76b9136a27b059c2448ffb142a1b9c4a6877f0c4a20dc1208e2d1dae44ee69c91379fb240066b08312a05b1d648168bb104524002816d02d04820c4c893ced71dba3f6289cd139225e16fc16591272262446c89b8bcea2732f3c73d83eca26f0ae40748b3d175227b46bf8adb192a39d473e8ead086e3e942d187fb0c5e36dc69085291fce1bfc46885390fce18644a18a0d031a0e8489acf711eea44ce28882b3186a0532898cbcf1d62281c7d48436a25f2f3c73d903307b6141c1f6512d8b460fb47de912b87b6141a894d11b140d449e15c80e9167a2ea44f68d7f1a6a1bfc5e78e751cfa3f7425085d10a721f9c30c8943141a0634892c3a122473dc47ba9026a2430d0c1ed85070b7e1e1c5e7511f8c5e1fec2d1511d857203a459e8ba913da35fc69a86ff0faa406430784a10ba214e43f38619128628340c683a11cf23f9a88dcd95125d3ef67de82109f7f3efc06d5119968a40027fdc0f51ff53ffe5ef8ffea22f246c6254fd186623f4288ac0cd19d9444e44883caa2232a0c30f510f82c22eb2886c7530535442e27e803aa213369c4a4510789062d0a882c6e10445440e6388812a2030d5c50850ff8b5e03c287ecd13115d43ee1fb8ab4a1f3191c0c850f78a32017287acd5f11ed43ce21e8b02a1e31a540ec50ef984a1f12876c30f139543ae2af80a4a1d304fc5c450e78e4e09da872c4d30031438e6df895ea1c3125c5a750df990a209286ec36b1451436e3758fd4a1b308b47ea50d798fe3f5286ac81b1fa9434e1b18fd4a1a328847ea50cf92361eea866c91b1379432e48d8554a1933f542c4884a9ebb3d747ea50c78e9e3f52862c2971fa9430e27c8fd4a18300dc7ea50bf9b463f5285ec9451fa942ee2408fd4a1732d047ea50b78dbe3f5285ac21f1fa942ce1d38fd4a1633f5452b8fd2a15f3f542fd8fd2a15b3f5409d8fd2a1573f545c38fd2a1533f543928fd2a14f3f541398fd2a14b3f542678fd2a1473f5400b8fd2a1433f546dd8fd2a13f3f544ad8fd2a13b3f542498fd2a1373f545a68fd2a1333f544fc884aa12f3f542cb884aa12b246c04e509390b23f52848c91b1b59423e48d8661096d42364c28fd2a11714847e9508980c63f4a843cd651fa5421647f8fd2a107110c7e950819fa600f41c74e6f9cde3f4a83fcfd312960e3a83ecd151fa541ee4588fd2a0f30fe47e95077956e3f4a83ac6491fa541ce0c98fd2a0e32f6c7e9506f8efa3f4a836c2c11fa541ae28d8fd2a0d33f544b08fd2a0cf3f5424c8fd2a0cb2d447e950639fa61bc47ea50619fa6321c7ea505f9fa6209c7ea505d9fa628ac7ea505b9faa17147e950599fa604047ea50579fa634a47ea50559fa623047ea50539fa619747ea50519fa635c47ea504f9fa60d6c1c7504d9fa6285c1c74e479c8e3f4a825cfd306f63f52824c5d31fa5411e0878fd2a08b34dc7e9504391a63f4a820c4191fa540fe56e8fd2a07b344c457811ca07722b436d874b13da0cac5d481d5167a2fcc81cc5a9013140de7f281969fdf2f545568a0d0742250c73c86191fde14e43f350359e3e3c8c79f50339f7a36541a1892f04223ab47588fc6a0633f5427c8b69111240be00a902589621ac27e0cfc11f7a3654023876307b60fb41a18211125e3f227ebca731fa639bc7358fd6a02312247718edf1db23c1c50a8d390efe37dc7fe88fb202219c2816d0011ff61b9c5a28d1701ea1dfc6b08fcea0573f047ba8f712056234437f90191eea3dc43c385bf205a3ef46ca8fc11eea0d0c108892f086e3f242e883ed09421d8c307836703424092816c3db008e141c1b383ed034240a2815cbcf1cea39ec28882b307da10dc3b185d106ce12845f48b1110e540a673b90278a223fc415950258d4a0aca80ccb971eea4062811c35714223d847b28b9ea0430a147bb901f86360aca80ecf7720372e5c80ccc350565405e6f78df51bf237ec4d250159a2e404e3bf8d60a02330a42b14e0d9c1a0bba783cffb091203d450a894d0efe20dc6b08f07201f0c4c7ec500d8faa1e1c2df8e770a0e0fb2805c6a505654026642882507093f666608fd91bd237ac60186710152181a7eccfb9171a050c52f80a9180637c433850039ff6400c37380f51fb2389c1bf4fd991661b9c68b877f01ea2d147ec500789fa00ec5538bcd01322aa40e490059f3a111a801cffb0dce03d4715837ea00322cc7fdc2c31fff) (ReplayFast.packedGroup 6 0x34fc1c3859b108a37bc81e86a71a5617ac9078c1b04fa126c37a836f118e1e5448887df077e1d0410c859d03021fcc0458841068a1c644118eb31d6e296c7e88bd9192634947258e6f1c0e3f0440f91eb0faa183c9208b130b8e119c7e087f7103e342c8f5882d0faa2b3c307899908aa02fc30a8d9b10060f9428789b924260e847af8f611ec6215465a855708462df45b65241a426061c1d08f3b14c630ac47e8f610266155c3de8855196a0824344854b0bde25e447152199f82355c40f8f6923d610dc3ea8d350c1e1bfc9099218a47f09bc73783091fda3d747ab8fa70e062d842828beea47b1bcc489523b80b622b436d874b1ebe3d947ba82b3179e3f041f6881f23d6406437f92351afe48e6195921703aa104c69582ad246f353c85888eaa46b2b6c69a8c95086e0a147d2831b0b4644ae4c58fbd2256288a919ca3715cd48c673787bf18423fb485e90bf146a48be7ff922d894e48ae68b85f7095628dc57385450d7a0f44244894d142a3fa2914caeb0c3201a44a18be506a6171c04c88cb00e9489e2ec81c50109489627481eaa44707f41e280351f3a28346368943013218640e486b300d207545f29221873e171c4658d7aa43f3e942d18ff5979e3ef47fa8786a43b2e148d0870b0ff21764253921b838a02148c95219a0320e8290bc05b115a1b6c3a589ed06562ea40ea8b3d01d216a43bb809907420e7c7b08532a42b2b6c64a9021179e262c80e8a230dfe141c69a83db086e3ef47d285a2a42712840f5840d15a61ddc0748b3d17523c5421b8d350ba2259c29c80550fce311c30c81d512860d4c04c8c09073e35ea908d0c91eba0b42907cf031eca3dac12d50aba15642bc79f520da20228e468180dd0bb60f742268dc11d423a947539065153241c488189dea417053464a51f19f3a12847b8909907421ddc0748b3d175227b46bf8f15086e34d42e8896723e146c673b8fc106ce44bc7ee8adb23ca32540a691b11f3a3d1c250877701d22cf45d48f15086e34d42e886ff12ce14e453580550fce311c3528aeb0c32075415989430b9e3e2c7cb8353234a02645f2839f0a5a171c4658532a3630e847ba82b3179e1a9461a878714d646c42df5209a3be270c184919b1e2a29447ff84371eba461451a5207a216319a902c9ed17522cf407482b91f820d9c8978e6f2406270c610805b0eee294445685a907423d7436d80991ebe3d847b18f651eea04cc3a581c91e2a215465a855718360acc62880c706561ef421b86a5011624540ea8a6b0846105c5ae8b6d00aa2df42968c1715fa28043b65203a3be15644f68ba9167a46848cd8f151daa3b647ff83a1146a145481d88ad0b521b6c04c874b06560754849839f018a31140fd840d1a5604ac156825b11d548060f584e9058d47fe4f981170f52362a8fec6ff1a6947ee21b86a51a6a47e653586fea25f0b2c0d0912f0b7d47de0f584e90945461669a896700aa2bac6408d6f230a20ca8facb230b262d64011814910da07942918abb18f61d6c0b680d50456118c1fe8133058a3ce434f8ae1198e1734306837509be25928f9c0e9167a2ea484c8f9d0dfe2d7446891f180aa14e457587e7188e18640ea8943012e436c1a98099167614b48f7c09b1af647168e289c0a3db3d7c7b08f6310aa32d42ab8d430736002a8f5c5290f0e44bc51151e99bde3dc47b991e7874209043bb89c32341477e713826f193e045c78487a9106e362c88c89f30c4947967e0881f1cee2b6c64a91e515b632541428fc1103e39dc18d91df23a147967e182b323be3dbc4ed91e3829a14428f0c14d0a5230d28efc78713163f9c51191b18dfe255c69a862f086e3e947d491b09f6714c41b78d2d081e0b5c416863f1a163e347d989f709c2119c2588b94a3bb443c30551db9bd2439c0b451d997b21dec7378bf9136e475e16c8cc91ca9475604f84cd107e34f417689210b1e40b28e9cd851805474673d8bcea39f075404c8c470b5247365d48b3ca3971bcc12a51c9905e05aa8e3d18f229b45346bd51c59536104a8e1c54114a147068c591a4a37f12c45f251bd8ca206728ddc0691e7a09128bbcefb22ed46e68428b62a36f425c12751b5849e129a8d9cfa71f5646c62d18a0722361fea780cefd1e023c0c8598af7235f271c89dc1c102f946868d08ded23361dfc7868f11227546b675a8550a357234437f8b9713b6262c6908db70c5e469c503911b22421fec3ea85a30c1e3e9425085d1086d46a65c88e510761469e7d18fa90b4610dc7de85d107b61284283860f0b7e1e1c3ea4f058bee25d41334f079ff63c1c4a68d391e0a20da8d2c0691551468e73790451a4a0b628d0d19b0efe3f940cb8b850e1617640e280850fde0f447e78c291b0a3c347888ffd2275467e8008d38a33b3a4474687d1137d466e5c2870b0bb2071404287ef07a2122468b8a15129a3fa28ccced30ce1465e3bf8a1506fd465637391191ff63fa28c9cc4f0c4a1b9c88c8ffb1fd1451e8a38de6a32339ec1f68ead1a4236dc31787fb1f4e168a8c6d07f209a3a4c7468e152319463e87f839f17e6424c0e7518d9cd239528c5d16b17c946266458a18a2db39a486f8e2b0aca45b44d2518789d212ca8c2c45b2307130c8c0c1c1180d45fe8538bc2a2fb443c61b882f1ad13f7e8618b709ffb37dc7ef8ffca2f741fc1d68a730a81))) (q (ReplayFast.packedGroup 6 0x2f646498a271a4a392c7038e031bde2aa48f3836f118e1e547988f351e723cf46b183af03c2003c3828133030e21542ab87bd0f9e35dc03289e70c9e29d440c802d129e0864546859d04122f242a5843111c60e6c3868de116fa178460b82f300a2118c1f280d5100611d40ab8cdb0d5a3ecc452909f21621314088875b16b231ec0118abb0292148c0f2886ca3cf2b842e6837523ca35fc4f68ba9167a03a48f389ed17522cf40748def1bd23b5c76c824107421ddc4e1919b1ffe28d48ef85590612145452888ad207616a47a186db01321d2c19581d521260314622840d14ba07ac1418605063a15dc1f48fb709c1479e8f4851123ce3f0440f91eb01d21bec011814910da0dbc463879512221f7c1df828f0da20d247378e051c0e37bc61a814d192a48fc8ea8e6f209a37bc6f68efd2162427485490ad1a72229426281330e0a3ecc0f281f50a4602fc55d861506be24e42818c651126342436182b1135e07448f683a11aba1ddc1fa89c3043a3f948d0829304823b747ec83131ac23c543258437146a105c84989150b0a075291fc11112ca137c3068cc7185e148c55d923f01d20ae47728f650482306c8d08aa31386308402d8a51115a16a47ae8f430db60264099800f0e9631ec0638041122a224c0dc86c3047a26bc02a91ed181210c43de523f87422f3c8ea8d5d07ea08741498ce508b23c5421b866d10621cd418d898b1446255c8d9862ea3cf0acc7ba8f7723cd483663e910d241a40f47598a991d9e01dc76291031d02277c7419113210a41c45b18c05221648fc7908241243a270c8558f21048248744e1805b14b63f445ec8a271bde3d1c7ce921714b63f445ec8f9d1e8e3c841208def1d2637ac7248d3f10820d1438c88231d663adc2ed83dd037e34948828ded22fe3d1c90e8a5b1fa22f6451388231d263f041f68367225e07a41da8dcf242248c40c6922305c204341bc84a1086e183c90f87d4a423296c7e88bd91f3a3d1c90e8a271a4a208c8828e492422270c3bb8a5b1fa22f647ce8f47245207a41da8dcf14b63f445ec8f471d2639247378e27243e10dc1bc82e1244606343df8c210bee3fb42558a3715ce151435e83d11e5e296c7e88bd91f3a3d1c0f791b521923d1c0f781ff0a4e20dc3c18be5129a34ac2e38d170c6a1ac47ff8bc3146a42c406251b58a4e480405b4f2f8b463ef41ed85070b7e1e1c5e752298faa183c2508f15086e34d42e886ff12ce14e480d80550fce3e5c9145211894e425c1c5897d1bce34ac2e3876717ca2b24034852715d607849088f3ea2ff0e847718f7522e634e41598bcf1f820fb418983671ac244bc3bf86a50c1e45fc7b08f9d24561efc15c8f15086e40ac69a853912ce1f9c9148054a2ff129c84b8f15086e34d437f8967203201543c38aeb0b7e01a4283878317ca0f6c69585c71f7a18d46f385a30716432461b917ea42f35fc4f692171752232c59e85c70b522f9404c81c900d142ae554923b07421ddc0748b3d175227b46bf8fc1103e47ac3ea860f09423c5421b8d350ba2447437f89670a721efc6109231203601543f38c471fda315c7cb861903aa129c4a1922b06a63ffc04c8a35073e14cc64085cb247a338a91fcdef1d2637ac7248d3f070e166c46a904d1c0a39bc6928a271bd228e468189bb21c2389c6f6839d149a02549068e811d06392c70385db07ba129488080dd108a40f454c844d2206277c8428b63221641c48898841068a1c644118eb31d6e09f424d86f506de231c3ca8a5b1fa22f646498e0316ca48fc52d8fd117b2392c7248f471f3a003c2bb818703d61a9c2068d2b054e0b1c0d385eb00d2149c6e48aeb03c2159c2ab8ae110aa17341ba86fb00460524436831900ca193c40c894f21562294696899908aa02fc30a893918ca34249078c1b0eda1ee42f784af1a8626bc90881331e7e1b0c8518cfb0e3d48fe554923f1e5a3cbc7988f331e823d0c382813315c2061c2538a510b9a35dc1ba89e70df629d4011814910da07942918abb06be253c54682090a9646d481683391b161ea408b8c9f04de0c243bb80e9167a2ea44f68d7f205a3f0440f91eb0faa183c19c8d8b0f52045c64f826f0612296c7e88bd91c923d5c9098876a36b0e8476c8ee51ebe3d847b18f650482215465a855718363f048d088e312f2207c61085ef23d644743dc84370eda3da46848d5709de319291fd02d1ace066c6f78e931bd6392469f83870b3623548268e051cde34945138de91472340c4dd90e11c4e37b41ce8a4d012a48347408e831c96381c2ed83dd094a440406e8845207a2a64226910313be42145b1910b20e2444c41190eb04fa126c37a836f037e296c7e88bd9192644140078577143a07ac3538b47081a34ac259850b0bd6483c60d923f2142428c85290a702661c148da8111114a10b419c8b591a5a07546c5802313321ea40a48b19022e21b44f38c9f03ca29d41378523005a156455d821918f6167402081811126074436189af23da0e8428a88ad0db61d2c1958d7f1f820fb440f91eb0faa485430782412426270c184919b1fda3ffc85f8a34a47f40b40f5840d034e2b4c25184b31bde3a4c6f58e491a7e21041a2871910463acc75b85db07ba06fc52d8fd117b2289c692871f10920f5425383391b161ea408b8c9f247e485c6bf92191bda289c7498deb1c92) (q (ReplayFast.packedGroup 6 0xae43df92190c9628d481d8d7f1a6a259c02a82d31596473a90cc5f7095628dc5738545040633d46d79218a36b1c3c906ca9b0c6948560748b3d175227b46bf8d350942259c2e880550a721f9c30c894306a60264604807515a6104c2068d2b02560ab4907920381d22cf49018ba8a3cf442c40350ab91a22d7485552459bde3c84120921d13863f041b3912f07da3d1c02d8ded248a3e445e782b30d4a183c8f38ee322e63c5469c8313086e3584816877f05721efc2fb922b0956129c51b8ae70a8a080c67a8daf242a34d46bf903b146a486432551e787421ddc8168f15086d49167a38e831e42090490e89c300b637bc7e083ed06ce44bc9228f9d221e3d7c7ba82b3179e1a943078f15086e479c7ba8ed91f3a443c79086ff12ce406402a878715d616fc0348507058e1e0c5f283db081a34ac2e38fbd0cfa18d46f385a31362432461b90972419479e69a8d7f13da2ea459e85a901320724908899aa48b0e843bb92451f3a3d1c887921f23ce1f54206860f058e01a457581c900aa02644b391b506a5491621b902d0c1e2f3c80683db1f7a3e9c2d152438fce063430c92419286283290cc5b5102e00fc7f45215a12e3e7488786ff12ce406402a878715d616fc28383db1f7a168c8648c37088e1e0c5f28d2b0b8e18d46f3920ca427009c02a502d81d22cf45d489ed1afe34d425089670ba242ae02a85390fce311c30c81d5128642aa8dac8d11e5f250c29c92298fce1862908c06922ff46fc4655217967a1bfc5d488d113da14e46bf87e7188e2b6c30c81d516ba250c02a90ab86a614b404c51ed9ed2487c040923fa036427e5ae80549f6748744e1877701d22cf45d489ed1afe3c847e08f7906ce3764897840d0d4a2b4c30784a11e2a10dc2e88d350a72259c3f380550c322bac4a1807524030d4c04c51fb8a0e3efc07251f39a6a259c02a52399eca3d7c02d88ad0db648e43a551859f3a443c5758447058e0674206836d044a1e9c84dc0810d723c6c079520599162af2901c7e7188e18640ea8943246e0d4c1cf8098a2773e2c7908ed91ebe3d8c4d888550aae425c090871b0e0a1c7c12587cf08462404045819b0fe628741ea8b46a3cf37645668f211e1e3c4c8478d931ef148365e190a70715476e2018bab1d26208c54e8a5b1fa22f646498deb1c9234fc51c8d0319ee254442083450e3237a486e8e27167e16ac87089bb158637b452691db073a025488090f9070e166c46a884501ba176c1ee84a5089a06fc5138d25220a392c73782950e9a22ec7028e07209a37bc906840317563a4c4118a9d14b63f445ec8c931bd6392469f8a391a0633dc42083450e3237a486e8e27167e16ac87089bb158637b452691db22020e7413e849b0dea0dbc463879521f2176c1ee886b127a37045138d25220a392c737874d117638148268def220e32ec68f8af505f63acc73b8ea11d4e3f04832906720d641c490391dd23ce3c84120913b1e42090473b8fc106ce44bc7ee8ea71d26392c703904d1bde3d1c7ce800f030e16ec6bb89e714ea00b410c920323e214448d88d7f240a18ac5a3848b143a13140cd909b12021f3c3825203938648246bf9202a2772aa440f91e523d635fc4f692031752270c59e805b01d222b43bb86db07421d2c7b88f75018e3c5428882b3122a10dc61a920b082d479e5b291d51ace066c7498deb1c9234fc42083450e32208c7598de91472340c4dd90e11c4e37b41ce8e051d4e413473785db07ba3704750906520e241ac8338a4d220209f424d86f506de231c3ca886b14b63f445ec8c93144e34948828e4b1c0e380c6f791dd23ce3d1c7ce800f030e28746bb8b4713ce18ac53a802d043244ec8c28a5b1fa22f647ce8f471d2637ac7248d3f10820d1438c8eb31cee3f041b3912f1fba128456d91e5192a05348f991fb13b6296c7e88bd91f3a3d1c7498e491f4a3ea42d18a07179e446c4c587fb1a4218bc5a58957152a16fc07287871fce30d45ae82b300aa173c2d28aeb0aee48048d251fb886e34d42e886ff12ce14e453580550fce1a9457586190566250c2e783530aee02640f58a09081a0b1c8d251f39bde47cc3bb83a11eea0acc78a91faa3e747cc4e191df23360c247ff8a511e2a28d421b8d350dfe29ac7ae8f471fba1a944b382b300aa173c6408d6f0aee47dc41951f384823ddc78a91fb056546166bf89ed17522cf4074920504823b5c76e8ee11dca3c7c7928f771fb234e41d08705098a0acc5e783131aba1ddc6b083f5138608747f282930c9628d478a8437230a32540a68c350f0e16fc4ab91b30c5d461620b8915018e16143a581d50db6424c6888111013247d40e4839f17e60bcc3de885515fa17845008de105621a24097513b9f3a39dc51391051bde14447b88f7321320e84120913b1cee47442888f730482477c73b8fc106ce06847ee8adb1a4a44148c28e77144e349441191f31fce1e1c2df8957236618ba8c2c77713860c248cd8a511ffe3d7451a8f15230a10da89dd1df1afe15644f68515175222b459e86db01d216a43a5877701320cac4e18b3b10a607548cd90db1ffe026c51a8c1f2276463a8f3cde91d2637ac7248d3f1472340c4dd90e11c4e37b41ce8e0510820d1438c88231d663a9c8268e6f0bb60f746e08ea120ca41ac8338e77149a025488090eb04fa126c37a8a5b1fa2) (ReplayFast.packedGroup 6 0xa547018e6f0bb60f743cb82d913762eac3a68ac31bda438452691db07de304c21588b9236947b66e79235876a479e0f4912fa25e3f041b35245a0d61e9291dce931c96485430787d5179e40343c383db1f7e207c7de8aa90b4647740a390c91f422f3488a8b3301ca43445e186351a561c3c08f90c1218a431c52884a7146a1a4c9158ffea3631f9c30c894301d2480c1a98b3d055a02645d48d2b0392311c20981d524970e7c16d52078faa183c7ce8f47221e142c16392030a72234437f8967203601542e78aeb00d146d66f48e931bd6392469f8a391a0626ec56190e11c4e37b41ce85db07ba21ac49e8dc114b63f445ec8a271a4a208c8828e4b1cde100c45d8e05209a37bc7908241243a270c02d91b51cee3a84753906520e2481c8ee91f11afe27b45d48b3d01d20ae43bb87bf074248647719173249634e4189903b236146d62018f21048248744e1805b1bd23a4c6f58e491a7e28e468189bb158643847138ded073a293404a9101070e166c46a8a271a4a208c88288bb1bde3a048da8def1d2637ac7248d3f070e166c46a8e811d0637a451c8d0313762b0c8708e271bda0e7487585db07ba24f42528a5b1fa22f645138d251046441472584031176381c826910f1e8e003c91d8e8308063c84120921d1386016c7498e4b158622ec703904d1bde37b47e083ed06ce44bc922910b1f162d8c15990850d4a183c8f38ee322e63c5469c8bcf062610dc6b0902d0efe0ae43df922b094e1d1c148809901ca16a47df8b3d0a0e2ea42df89ed0f0e35fc80c91fca3cf0e843bb80e9205a2cf421b8ba9243e27b480d8d7f0dfe42ac56d523ba476417483891e716c548ee7258a5b1fa22f647ce81871bde3a4c6f58e491a7e0e1c2cd88d51d023a0c42083450e32208c7598eb708063c84120921d138637a451c8d0313762b0c8708e271bda0e745268095220243ac6838b050bb60f742528dc1192609f45138d25220a39bc703904d15fa48ec7c882b3246a442c058856f16c61ef482a8c271d920d3c4b18235145e2b3c4cc8455017e185449c8c6501c247b47af8f631eca21542ab8c1b0a1e0c0489d871b0cfa092c2068423116a022c55c8f351e721c1409987cf18a22404315819b168e28728f6c3a10eee03a459e8ba913da35fc56d8fc107da3de41b38dd9002644bc2068d2b0d4a150c371860f23da10dc69a89672136015291ac2b31d262f3c7a38e8308063c84120921d138622ec6f792351d6e3a4c73788bb1c0a41346f78fc107da0d9c89786a50c1e48e46bf8adb192a0a1418d898b1a4236dc8f9860120ca42149248f9d221e3da47d2921f0b4640647de8b5d113201540728aeb162e111c8b08080a49310dc69a86ff12ce406402a8787230a16fc58b91faa3e73adc55091151e2a10dc8c291f2a46b3ecc1d0523b9c96296c7e88bd91f3a061c7a38def1d2637ac7248d3f070e166c46a8e811d0621041a2871910463acc75b8de91472340c4dd8ac321c2389c6f6839d149a025488090eb04fa126c37a8b050bb60f742528c931c0e413431f923b22162d8c82a8c2721da02dc3538b131a56171c2f58013084a119c9078c1b1f163c8482689f71a1620b456782d70d5a336c0ab8475100622846a9855322763de291dce4b14b63f445ec8f9d030e3a4c6f58e491a7e09f424d86f506de231c31f8bf708aa3d1c8878def070e166c46a8e8110820d1438c88231d663adc6f48a391a0626ec56190e11c4e37b41ce8a4d012a440468385db07ba37046498e6f1c0a381c701904d2476296c7e88bd91f3a3d1c88790ed0c0202dc83281eb0d4e3a1c2068d2b0ee20b1c2f5857f00d2483c0ab8dc903c2159c60d84750aae2b8442a88030b9a22841ba8d530df6154c011871b0292092c43684230632022c48087f303362a3450e8db11eb2131291dcaa1222a149c163840d03d63d5c05b51b5a36a3f041b3912f239e0e843bb8f15086e40b43078bcf201a0f6c7de8fa70b4546d66f78e931bd6392469f83870b3623547408e8310820d1438c8eb31d6e3c84120921d138643ac51c8d03160a176c1ee886b094a296c7e88bd91c96381c82691b522163e2c5b191dd0566415482e8aa9184e43b43aa923b1386016c45686db0e963a4c7248f5f1eca2f3c7e083ed103e1e1c80c86ff246a35fc4f6832b1752075459e923701d2142c15c840d184207ac1418a5109c23d0c05b523b87421ddc0748b3d175227b46bf8fc1103e3c548f58437203647f28dad21d13863a4c7258fc106ce44bc8da83ed1d26392c7ba923b24722f3c5548d7f23ba051c5e691151e2a10dc69a86ff20321e1c2df850707b63efc7de80e50b4643448648fa1178605e431a840d1a561b1c38789f7194946d61d087771e2a10dc90a860f0faa1a941598f95179e40343c383db1f7e207c7de8aa90b4647740a390c91f422f3488a80e521a232948da8bc2a36335843258a34a3e339dc7e08367225e3f74757921d1386479455491f123621442925cfc11cee48744e1805b115a1b6c3a580c7122a3dc47ba85110566492c73b8f710a223d947af8eaf243a270c02d88ad0db61d2c8d88d7f13da0cac5d481d5167a48dc2d49248a4972aa440f91eb186a053464a84171e2a10da924c2ad013234ac0e4924788260b6a8e7cee31eea45cc78a8d3905660c4c21b902b0d4a358429c860f205a)))) (q (q (ReplayFast.packedGroup 6 0x10da7c5cdef1d02296c7e88bd91c0e41347c58e831e8e296c7e88bd91ed63e948d885a307da2f3c29c8fbd243e234437f8b972036276c2e7898b0aee34840f58db7081a22648c992069f1710dc801924d0c1e46d28c0c5bf0f0d3ece6f6877713863f948f8922384823b5c76e8ee11fb234e48b08313081a3584259877f0c96345c51a8fe91fbe129a926d12f1d06296c7e88bd91f3a3d1c88786a50566173c5e78577201a07ac7df840d058e464c03451b58942174429c91b4a327442c2d28b63210a03927f4cb850e1617640e280851c4e313c0b38f07129a3fa28f8cb850e1617640e2808523e23d048c9509b9dae09028f5c1eb050613842bb516183d63d5c18e5003a46a2bac0e480550132009c1a98f2f8ba23cba917d0c91785496e54d8782a3e32e148cd870b1ffe176451a81c523e2021420684b324a147c60f58f57063949467ef9193a326129a7efd0971fbd46d63f3861912863d1c52d8fd117b203a41a98b3d01322ea40e48c4703aa0e7c16d8ad3081a07ac7ab831ca49344bc6f490dd1c4e37ac54e8e931c9234fc51c8d03167e16ac52d8fd117b2381414a8e031cde176c1ee879705b2324c5138823220a468c42083450e320e1c2cd88d512a221ac2528e4b17561d3420188bb1bde3c84120921d138649241d0877701d22cf45d489ed1afe46d48798f971de23c5421b8d350dfe2e5c15986a5186a183c25089670ba2015429c87e70c32250c1a98099181249446f783a10fce18644a18a0d031a1efc45d84031e42090490e89c30eee0d4c04c80e9167a2ea462381d513da35fc5618e07209a443c8f88e811d064964885874716c6129c834922b1ffe28d48c7850b081a2b3492d5251a4ba2aa48f98eb323a21e1c2df8957236618ba8dad249153a296c7e88bd91c0a0a547018e6f1d2637ac7248d3f0bb60f743cb82d91926289c41191a3236a44bc2018f21048248744e18def07421ddc0748b3d175227b46bf8e05052a380c7378e931bd6392454e8d3f0bb60f743cb82d9220a296c7e88bd9158622ec9288e771fba128478a84371a6a174437f89670a7201543f38c470c3207544a18a0d06a6063404c87bf18120e7c16d8ad3082610346958acd055a27049018f0324aa0acc3528a6b0a2242647cf90db245d49468f68fc108063c84120921d138637bc1d0877701d22cf45d489ed1afe37a486e8e271bd62a747498e491a7e28e46818b3f0b5643e470282951c0639bc2ed83dd0f2e0b648828841068a1c641c3859b11aa21144c980dd12a23434582854910d612942268dc114b63f445ec8e4b17561d3456188bb1bda40f47598e811e2a10dc1bc8d3505c21bfc0fe83c5006a203c55692511f8248744e1877701d22cf45d489ed1afe10dc69a86ff21ce43748868ecf00ee3b2c7e99161200549469288a5b1fa22f6479082411bde0e8478a8437243a270c3bb90f91bd247ac7668c7d056a440484d912f221e1284926860f1f22402a84dc5d10a72492a8f5cf21048237bc1d08e831e2a10dc90e90e721f239bc7028e07209a37b46f491eb23da44bc52d8fd117b23e747a3910f06f20b844e1877721f237bc6f490eb21363f4c63e90ed1d921d5415a910102ee277c889908520e2363c88592150c1e1a9415985cf179e02dc911900d03d606341ed840d18423ef41638a510b4607bc29351eba3d644bc887921d13861ddc0748b3d175227b46bf8a5b1fa22f6478a84371a6a3c8488391611f220acc352860f12ce01545758fb31ef202c43909181010147ae63e82b5220205dc4ef908516c6081c8329051121549469288ec31d9a051c63e8aa9056a207c88091eb24763e2c80d52519f8203a459e8ba913da35fc69a86ff1d063c8412090f91c96381c8268def1bd2494463e82b5220248ec0bb910b2372277a8f9d0f900ee47cc0a3525d9f82207c8f5525b9e1a3c44847525981d22cf45d48c4703aa1f9c30c894306a602641cf8d7b15a610346ec8f78a41b30dc0408bc3241a26a292bc4e9077948be8c7809b146a00c491752559e42364c788908ea4a7302416d52519f82439c7688ec71fa6051c801524b81d22cf45d487e72362311c30c8f0304b607544a1812b06a6103404c8ad30392492a801caa9103e47ac80d911d18ae364c49687bf094e300c13385f70c0e25d480185d90c4a493e0e28085189d458621b89c30eee49342e8853922c1493691a912f14b63f445ec8f9d1e8e1284013860f00aa1a9457582b31f1601a4163840d03d63d5c05b516194b63f445ec8f4701d22cf45d487e7188e18640ea894306a602640e4839f05b62b4c20681eb1eae02da7e9d0eb1fa549262018deb153a3a4c7248d3f1c0a0a547018e6f0bb60f743cb82d9144e208c88291a3117644bc5e78a5b1fa22f647908241243a270c02d8fd520321e1c2df8f751ee20acc3528a6b0a2239dc1f6850707b63ef47d385a2a3e73b1c63e52399a6a35fa84dcecd1da23f4a7eacf651ec23d7c45686db0e96031c48a86ff1e2a10dc20b8d3516ba35fc02a89ed06562ea40ea8b3d246e16a415680991a563024923509f8dfe234429c87e70c32250c7b28f611ebe03a49018353167a0ab404c8ba91a5627b42098d7f05b62b6c604909e9fa715844e68fd303523f5289dd101055146d68738de921ba389c6f58a9d1d26392469f8a391a062cfc2d590f91c0a) (q (ReplayFast.packedGroup 6 0x38147018e6f0f2e0b64513882323460e1c2cd88d5117637bc74083a122c2499c90f8437205a183c5e7900d07b63ef47d385a2a4cf1f54307902d1e2a10da8edc14715513ece1e8894ca053075404c86b306a618644a151618eee45844e18f21243a090290fd21f07d949268978a9d14b63f445ec8e05052a380c7378e931bd6392469f85db07ba1e5c16c8a27104644148d188bb24923b647728f711eea09048d089c300b63f548148e93179e296c7e88bd91dca090476c91a11386016c7ea90190f0e16fc1f6850707b63ef47d385a2a49349247498deb1c922a7469f827d09361bd41b788c70f2a37a486e8e271472340c59f85ab14b63f445ec8e05052a380c73785db07ba1e5c16c8c93144e208c88291a310820d1438c83870b362354422899301ba25445828cf710d6129422681bf1b82392c5d5874d1586100c45d90df209a37bc1d08fb321e6476c8b080e9167a2ea44f68d7f24ce39dc7508ea71d5e4194833909b086e34d437f8fe71d5e47443c385bf12ae46cc317526788062b0c6f783a122c243cc45d90df1bda37a481e8eb324ce05a474081ed15fa43cc0748b3d175227b46bf8f15086e34d437f926901d22cf45d489ed1afe10dc69a86ff16ca43cc87c8a5b1fa22f647378e051c0e380c8268ded221e3d1c7ce9003001e061c3de924d1aee183c4f384a112ce29d42e88055005a14e44d082190fce311c3468a010c32075415889430d120d4c09780991bc22a9431d839f203621542f082f31d963d1c0078a5b1fa22f647ce8b651cde3814701904d1bda441c7668ed11d8e3f4c92c8f1f1e4a1c1448584c5179e0fb48fa8787022216fc85890a90a0e0f6c7de920d0b453b2e63e910d1d9e3b2c76285771fa607ac92c840d1e3e3c94152850b0a860b1c382890b098a480c6b491f513fe35bc0888d8721263c240225269a3e62aa492e87d52036183c25085d124d13ece8978def074249247498deb1c922a7469f8de921ba389c51c8d03167e16ac87c8a5b1fa22f6470282951c0639bc2ed83dd0f2e0b646498a27104644148d183870b362354435893d094a392c5d5874d1586100c45d8f8b1f6603a48f88b3d1cee3abc5d48fdd13da12846bf91e51552498c21b91930ba234d456984130a72259c2068d2b0fce311c02a8c911a3218640ea894306a602641cf8c091f6e3cc47998ab91df228c28f8d1ed1bde3a4c6f58e49153a34fc1c3859b11aa392c2ed83dd10d628e46818951108a21041a287191c060a543cb91a31bd243747138b3f0b56381473782d9220a208c5138a5b1fa22f6464992491d023acc6f6903d1176100c561874d175612946868f8b07423c5421b837905c207f41e28035101e2ab48f88f41094e48ec0748b3d175227b46bf8d350dfe2e5c4ed925d0faa447480e83ed0c1e1efc12084a1232648ac5e785d108263ffc4c585391a5628d451187e7188e0ab4283861903aa0f6c4a18fbd06a6168c04c90d9231d48ee55491f3056a440403b923aa3e310dc7498deb1c922a7469f8841068a1c6470282951c0639bc2ed83dd0f2e0b644118eb32492289c6f490dd1c4e28e46818b3f0b56468c52d8fd117b222ec8f8910d00ee15dc55481eb24ba10343ea8ad30c1e464a8f8d12f1f8210dc6f78e931bd6392454e8d3f070e166c46a8e8110820d1438c8e05052a380c73785db07ba1e5c16c88231d6637b45138845207a296c7e88bd9192644146f490dd1c4e28e46818b3f0b56468c4a88d0d10d6392c5d5874d1586100c45d91f1081a2b4c8c9860f0faa1a9492e82b315523ddc8f991dd04820ad4885925ea3e3392454e924921ba07ac7ab831c9f671ddc7d989c31e822e14253870b0bb207140428c4f02ce47c41208f091e1a3c4476b900aa447426486d8b3b23dd426e0748b3d175227b46bf8adb192a3c2c7878f131ed23dac7d28fa90b46281c5e7911b0ff618bc4ab85bf0f0e3f9c37f8b5d11a2015429c87e7188e480c30c81d50a160ab44a1840d1a560d4c56681fb0ec2104c4d4809918120e7c0408d871af614140228f8921260acc0628c351dde05348478f730a214586713877713862e1438585d9038a02148b08f41094e313c0b38f091e1a3c4441b901522320c4c312909b1fb145864e18fe51bda458491152599bde0e843f38619128628340c68f471d06296c7e88bd91cde381c826824124b246848858c2116c6417460292311fda3d747ab8d6f063a47dc38152698a7226843f3868d0c3218ec9325267a1f2440465d82a91d9631f2903cf4714b63f445ec85cf1f1215dc9129206a2c3270c8b0918724a149964a19200a4a32e1438585d9038a02148cd8fff24a228d28f5c36d1a613ede0f58577063a44347db91eb23ba051c7c2847918cd498e7b58fa51f5246e42d18a07179e3f9c930d11b0f0e1fec2df862f12ad402e80a900ea4773f048978e4b23ba442c91d92150482183c7bb900aa4bf440491d519381d22cf45d489ed1afe34d425089670ba2015429c87e7188e18640ea894306a6464a8dcc0e9167a2ea44f68d7f15b61bfc5ae88d100aa14e43f38c47240618640ea82ad128634ac1a98413232702641cf9252a3632e5c8dac98b13b53e2e8978def0742296c7e88bd91e8e3ecc7c58e771d5e3f748da8f6b1f4a3ea48d885a3140e2f3c29c911b11a21fec37f862f1fce255c8c051b5a36a) (ReplayFast.packedGroup 6 0x426e4fd8d2117762d2a924c28513b60c6c0a68fda9e533bdc31789570b7e1b2473d8e771fce4484793c7871f893bde36485990ff62cac7e452639a6a10da84fcf651ec23d7c0748b3d175227b46bf8adb0dfe2d7446880550a721f9c623861914fe07544a18303246e0d4c923c2ad013234ac6c69246a4e744bc7ba8f711cde0a545d5874d117638147038e03209a39543da8c15068a316c331852505b2468c88292731cea3a4428882b30fa21a94535909ea4e7381414a8e031cde41343a68e550f6a0d1433182d9220a468c33f86c9175622ec8909019213e2f649398ecca4bf39bc74f882324e3395416c87b513aa198a93bd2671cde0a543a68e03209a37bc93b91a30f2e198c1ee834515be1ed472a8e8d1d3a3a0293bd2671cde0a545d5874d117638147038e03209a49dc73a8e8d1d223ac472a83ed0f6a305433f834518b61b24331852505b249c43e85277a4ce0a545d5874d117649dc55785ff0fd60afc7668e591d3a3a6491d91051e2a10dc92f925d15524964181926300aa3bdc8f38aa913563d1c0748b3d17523fb428888730942174429c8c4703aa3c9c7de83db0a0e0fb2793c5a3219245f461b90d924613bde2df8787179d49de9338e6f1c4e0a545d5874d1586100c45d90dd1c0a380c8268def1bda37ac6f48a5b1fa22f648ec8d03167e254466285ab24d20f7451f8adf001240f475992771dee3c9c7948f2b179e49248808cbb213603a459e8ba913da35fc73791051992324c72a867f0d923b2c0748b3d175227b46bf8adb192a0a14059806b21f23dac7d285a307da1fec3178db71a4203ec4c589db06362e5c37f91b916ba234487980550a7231f4901910d00ee0ab455482b31a562bac7c4878323493b2e21b8d350dfe2e5c4ed898b1d9634840748b3d175227b46bf8d350dfe2e5c1a183db0faa30d430784a112ce174402a853905660fb42839214a1370b6433183450f6a395474e8e80a49341347018e0524d20f7456f8e6f1bde492473791051992324c72a867f0d92426c21b8ecb2499492616c8663068a1ed472a8e9d1d0149de8268e031c0a39bc6f79277209a380c7028a5b1fa247646818cc512a234345ec8e6f1bde37b48828cc9192639542a782fd0cfe0f742cd86c9147e2b7c6ea903d2492440465d924b06860f6c52d8fd117b203a459e8ba913da35fc3ea860f0942481c21b8d350ba21bfc4b38539172e01544ed8c3505662f3c1f6898b0a0e4854690524986860f6c52d8fd117b2492421b90ab01d22cf45d489ed1afe34d437f8b9713b6296c7e88bd91bde37a43ea860f0942174429c89a10fce1a3461a861912860d4c04c82b30c762f3c1f69193056a262c2838ad30826288c2068d2b159a0ab49018f0324aa3e2c8f98aa8a4ef0b643cb866307ba0d1456f87b51caa3a74740527597b248ec939cfd1155e296a938d10524e23f9c294926f1a4149c60748b3d175227b46bf8adb192a0a1437f8b5d11a234d402a8539086e1f9c6238f6b1f4a3ea430c81d52372480c2d18a0712860ab459583531a5627ec04c841317760e7c60484911af610047c4926ca4df36dc3178fc78b321fec5958fc6a4db35ac18d82b2a4d745742854fed93563d1c1f6850707b63ef42d190c922fa30dc86b9231833a2f0c805c36d1135497e0748b3d175227b46bf8d351fce1bfa8f7d09923dd48ee7378e051c0e380c6f78deb05b21e5c33183dd068a2ff40338c311f6f43dc4cf5263a46a479c0748b3d175227b46bf8d35004e259c2e888730a7214443f38c470c3207544a183530132021c911ccb3244547c6610920da43a49428fac4b119b13bce7799090a4b347b491a91e706f20b840748b3d14fe1f9c29c85d10942009c439805524b21442766ce6f1c0e380c8268e551d9a305487b8c5b0a4a1f4292cc1fd01d22cf453f888b0d66250c0ea8353013232cc6a092229d9b39bc7038e03209a37bc6f58e550a9e30541ee8c5b17fa14944cf87d09d9744841f6524d81d22cf45d489ed1afe34d437f8b9721f21f5461a860f0942259c2e880550a7226843f38c470d1a18640ea894306a602641cf8c09056618ec8c98ad3082610346958c911a3228c455c52699cde1e5c2a791d6a3a342ac0748b3d175227b46bf8d3520361bfa84dcf672491492e89083eca42b288c6db862f0ff6168c90a8eb721f243cc7c48c7d00ee2aa47a38c372309485690a924b22162aa403b91dca40f43e452d8fd117b203a459e8ba913da35fc56d8c95050a02cc7b58fa50b460fb45e787fb00d618bc6db8d2101f6262c4ed831b172e46e48798c7d00ee2aa41598f97240d42ae89083eca39f288c554524981d22cf45d489ed1afe2b6c64a8f0f1e263dac7d285a307da2f3c3fd862f1b6e34844c589db20422e5c37f91b911a214e44d087e724061a3430c850b128610341a98acd01322a948475267a25e499c77282411176381414a8e031cde3a4c6f58e49153a34fc2ed83dd0f2e0b645138ed92342270c02d9249158637b48d191cea4cf44bc9248e05052a380c7378e931bd6392454e8d3f0bb60f743cb82d9144e208c8d18ac3080622ec86e8def074245840748b3d175227b46bf8adb24ce39dc7578fdd205a10dc7d28fa90b46281c5e7911b0ff618bc4ab85bf0f0e3f9c37f90aaa4cf43742018ac3052a392454e8e931bd634fc2ed83dd2492))) (q (q (ReplayFast.packedGroup 6 0x2f647e88a5b155e4a0c93a8ecd1a4a289c74e9217250a47b48f3923525022f647e88a5b155e03a459e8ba924ee41347018e050e9a0a54933925f175622ec93a8ecd220a349472c8e9d1d32496c90b921f1fcd496e21b902d06f2183c43982e10faa144492e909915522f3c1f68f470f0e16fc28383db1f7a168c86b921312860d4c04c8b3b24b63fb429683031f8a075292dc055004e174429c87e7188e29fc0ea8303196620bc043809b24b64692942cfdd1fce40b49308436a5073a347488e550fa230546758524a4b7496c4e04fc58d6629fa909d1ed246a0de417081fd0c32222c3f383030a723fb490985d0a42f485c074528181d22cf45d489ed1afe49dc8268e031c0a1d3414a926724be39bc45d92812372475e3d7867f23ad4a068268e031c0a49a41ee8adf220639bc7038def24fe44bc0748b3d175227b46bf8adb192a41347018e0524be39bc9408e751d1a3ac47ee92491caa0fb46b587b50cfe10041a284910cc62eec8d1902d086e3e947d491f30b454a068268e031c0a49a41ee8adf1cde37bc9408e031bde1ed433f83450d92198c1a191a307b63a0478a8437205a183c3ea900d22423f12940ce551d3a3a0293fd0ff144e0b640d886630b360d141c887b51bc639548468e8d1d0147ce503927d965627ea93bd04d1c0638143a6829524ce39bc703927721fe289c16c87970362198c1ee859b068a2b7c1c887b51caa3a3474e92071bde3a02903cea11d4a001291dc10924c7070425c5275852a2eac93a5277a25e499c14a8bab0e9a2b0c20188bb21ba37bc93b92631cee39ec91d8e7b1cee41347018e051cde37bc15f87eb0bfe481c15f87eb0bfe39bc7028e031bde1ed433f83451e52198c16c91a3220a49f47ad9160a4fb0e8476c8ee5048246847ea805b1385481e72a8cc905b21ebc77b862f12ae16fc9038f5b22c1481e1d08ed91dca3dc47ba82410a220acc5e791a11e2a1e1c4e18437186a49ec02d523b97b23f4452d8aaf1d9a48ec72c91051a4a481c1d08ed91dca3d7c7b08f651ee23dd412085110566468478a86a5138610dc535924700b5498e70182951bde498c7468e9d24fa468c3cb83dd15be3a0293ed1e724c63a6474e8e8d1cb249dc15c87bf209a380c702874d052a499c92f8bab080622ec86e8def1bda49f455785ff0fd60afc91d9105240e0e8476c8ee31dca3d7c7b08f631eca3dc48b98d39048214445e783ed06263c548d088731ac210dc81589c30efe14e402d922b115a129c36d9247203249743c38aa90b7e141c1ed8fbd0b4649545d4815d167a0c0c2d4882f01321d1c04391f30a6549f69318e9d1d1a41347018e050e9a0a549338def14b63f445ec926907ba2b7c740527b829a22b464a86db24f3105c3a58915018d47ce3138f8ba2ba2b4a92ad0c913da311c6bf81d51a6a48dc86c89670ed601542e38c3707be2f0a923c8ad0db61d2c0638915082e1bfc5ae8d3500aa35fc4f6832b175205740ea8b3d060648dc2d49246a40f2b0c20190df1c0637b43bb89c3240e3f9476b8edd1dc23c7c7908f231fb234e41898d610efe192c68b8a351fd2129c7a08fdf12fa34ac280876721223d5479f5207848249368d0921d2336486c7698fff094e28d484b8f411fbe25f469585010ece4244935cf551eb63cfa8e8d09321b6031421692739ab63fc687e920ea4372e1438585d92435498e897927724ce39bc14a8bab0e9a2b0c20188bb21ba38147038e03209a37bc72a87b5182a0d1462d86630a4a0b648d1910524c639d474891430fa20afc3f585ff1fe23d6c8b04ff187423dc47ba851105663fc47ea52639c0a0a547018e6f209a1d349338e550f6a0d1433182d9220a468c33f86c924ee2b0c20188bb21ba37bc9318aaf14b63f445ec927307423b64772824107da468489089c320323f5402d52639c064134737874d24ce39542a783dd0dba389c5d590dd1bd637a42d58ecd213f17fc3f582bea4e73d6c8b05277a09a380c702874d052a499c92f8e6f117643740748b3d175227b46bf927723721ebc33f82d91caa332472c8e9917b23f4452d8aaf234644bc75780e9167a2ea44f68d7f23ca2aa47a38e771fba12849399261086e34d42e892590dfe259c29c830300aa1f9c623882f135618640ea894306a60264911851114d61a941598bcb141246948bf8074a4e72aa47a380e9167a2ea44f68d7f15b632547f386ff16ba234469a80550a7210dc3f38c471ed23db430c8a7f03aa250c1818353105e26ac04c816b24461644288840d029a0b1c61a91a514120aca93bc0e9167a2ea44f68d7f15b632548268e031c0a1d3414a926724be49dc7b883ed24e63a3474e8bcf0a2205344ed898b1a4236dc317909f23461ebc36491210ff640642d186ff1f4a498a84fd1e7209a380c702874d052a499c92f927707da49cc7468bcf01d22cf45d489ed1afe2b6c64a8f711d3a14440a689db131634846db862f10e63a6472c8f751eca3d8c7b08f5f175622ec86e909f1d1a39bc66482d90f5e1b243fd91d10b463e9421b509f97b23f4452d8aaf2476441484f901924ba487c55484372056496469a85390606259c623882f00aa07544d5923724d6189a90ac4b1119549867578e7b1f4a3ea42d18a0724c22f3a8dccadb192a39dc9248eaf1cf63ca437f8d35086e3e947d485a3140e2f3c765cb2b1316) (ReplayFast.packedGroup 6 0x1e4434680e5027a318c6d252b9a20a1b241a183db01d24ae47548eab01fe0da475e8ebf25964b0c2df86c906860f6c826925901d22cf45d489ed1afe2b6c64a828501663da47b58f6d1f52281c1f68bcf165601ac2cc862f1b6e348407d898b13b62e5c37f8b5d11a2015429c87e7240629fc2858303081a2c7c94385912391496621b925906064b347418b632216476c3c38bcea3b703a459e8ba913da35fc69a86ff172e276c3ea901b0c1e1bf42508967179e174402a898b0a722c7c51187e7188e476c30c81d5221e3d1c7ce894300d20d4c5f2922101314b366f78e80a59726fc6d086190fce14e446886ff172e276c96484370ba24b0425052b98d9203a459e8ba913da35fc8dc92bf0a721f9c30c8da1137e03a459e9105175227b46bf92b9259603a459e92bf0a721f9c53f83030c32250c1a980990d7e2ea44f68d7f15b63254142904d1ed23db4942831b259a3a0c84682b316c61bf45e5910b07a63e2c03a52cd9bde3a02965c4371a6a1bfc5cb89db179e0fb44c58d211b6e18bc3fd8fa70b454ae692587d50c1e12840748b3d175227b46bf92b9086e34d488e85d10dfe1efc29c8b970fce311c4ed8c350c3229fc0ea894306060d4c04c839f0d7e4af4253922b1ffe28d41598bcb179e0fb416d898b082634846958db7055a18bc8c787fb21b2168a964cfa9258f281c1f68bcf16564a0e4c5859925054b163178a0716561662961c6c906860f6c28383eca583183c76687d4a4b303a459e8a7f0fce14e42e884a10c1e1f5492e91db1f3a49648068bcea57f492c3ea860f094223442e886ff086e2e5c94289daa57b1afc84b8f4105662f2c10d8c5700ea4aee91d824ea53f0e7c2888f9f21b64a7a95cc0e9167a2ea47b58f6d250a276c5cb86ff11a214e43f38c472406186453f81d50ed6250c18185c706a603dc04c839f0d7e4ade3268f3d03313f765658054a40f43fc9035235a46a009a7e0cfc1103d44be8978fdca3db47b41bc51e7a3ce21ca95ad12f0d494ace2239039a3160e2a944d12f1cee3f7478a843723be4ac42ac8a3522823fb46bf8d3523724a243d791a2a513259c944805517522b2c59e9038a5630ae43df92191bde37b47ff864b2336270c3bb83a11dc6467c8b951339ee63ddc8994fc78d923f1a957c787179d47ce8f98bbaa26b39dc89a5123a25e39dc891527b9cee3dcc7bb92930a220acc2ac8c3524f64502956cd211b6e0fb2955cf710a222f3c1f6814d255336dc4ed8d211315404615c87bf0bee12ac51b8ae70a8a1af490d922b07a2270c3bf8777074245cc8009010a54f475c6bd52a58faa183a951c3a125431ddc4e1529f806247ba94ed0c91f4243645e1918f07be4a6e258876aa533430c6408f4911122dc494bcb1b252b194400152939dba3b5c7ec83131dc209bc64f81171e121ea480a8d8b13e6059a8a0cdef22814a467d2913124fa168a947d109128e3b1c14c528d94a2085c2a0524d9d1a3a4c72a51619cde38147038e031bde37ac74f882322c20b62892c45f060545365e58074a50f03a459e8ba9188e07543f3861912860d4c04c839f163e2aa494391dd21fa442c8a69202a50f03a459e8ba9188e07543f3861912860d4c04c839f163e2aa48ee8147221644546bd8ad30826232c2068d2b0b8e04ac15682eb2406020428e920e9d9b0fb493acbcf0a0e4602937ce071c0637bc6f591a31a4a45863cb866307ba0d145fe80671f6e1a8293fc535028d475e2e591cb194d49a688a878ca50b3e9492fc5a307da2f3c3fd898b250718bc8c9cdb71a413f0e73b8fe71d5e3f0c3c385bf12ae46cc31752438a72490a92ac0e9167a2ea425085d10a72311c0ea87e70c32250c1a98099073e30248649255186e43645e181790c6a1034695812b082626a4907919313fe0202940cd6f238549de4c58bcea4cf44bc7378bab0e9a2b0c20190df1c0e380c8268def24ce49dc9409283250249dc881904d1c0638143a6829524ce497c7378ac3080622ec86e8e07057e1fac2ff92850482477c2ac92691d42475c8dc8d7f1fda43fc513925aa4d341347018e0524d20f7456f91031cde381c6f7927f057e1fac2ff904d1c06381494282411e2a10dc8ef855924be39bc7f68d7f1a6a1bfc8b08e751d1a3ac47f38e5507da14a433f8d210d9249ba8b0d04d1c06381493483dd15be37bc8b08e9d1d0145868268e03057e1fac2ff928504823c5421b91df0ab23fb46bf8d350dfe39bc6f78e550cfe1b2489083a11eb64582941cbd925063f4493a8a5b144e2abc7668e591d3a4a1c37f9027048244943bb89c32499409e8978f731eee409a945cb3d0b514a2625089670ba2015429c82d3188e075286bc3ed0a0e0f6c7de85a321923de486b8bc3222a40d60f791c2a50f2b0c45d8def250e2b0c20190df1c0637b43bb89c31fca49341208ed71dba3b847908fd91a720c4c6b0877f0c96345c51a8fe9094e3d047ef897d1a563d542808767212240d2943c3a11dca09048ef8f150ab210dc7e2d2391fd9496e6f182d907221eb40d851d79cde475a890d01922420fb27f6c2b90f7e48646f78ded1fda1ddc28a89c32076496a7f6c3a11db23b8c8b991a11a720c4c4e18d6100b6192c81d8a34a4b7466c7ff8a34a50b37bc7728f2322c20e82940d12f24ee41347018e050e9a0a54933925f1cde2eac45d8e072502)) (q (ReplayFast.packedGroup 6 0x2f3a98fc8d10ba21bfc21b8b972592276a7e4c3431f7a446c7e451ef90a647ba98ece77225e128446885d10dfe10dc9308fe6a63739dc0748b3d175227b46bf8fe70dfe34d478a8436a633407437f8d351e2a10da98bd315094223442e886ff086e487c80e53159eee183c95a82b2a62743fc6f153118f7e3d1c737928100aa101c97d530f955236844df86bf167a2ea44f68d7f24223c5421b8d3520361bfa986c6c925862b6c64a82850166288c9868fa50b460fb45e787fb00d618bc892530d886e34d437f930b972e49dc4ed51259b6e03ea984c0e926120f144a184f7111644944df530986a602640e48087137e0c0c4458da0a5ef1f7497b8da4a60f3a0475988d50f5a0972982c6f304c54c0e3f385390ba244bc25053018d26294297fc9431b4228344df818d0742476e7af8f611ec64adc8ed8626a5fb222c53f89430fce283429c818d20560e8297dc1d517e628d47ff919b2456308425392cf25e948862068d2b1922346495b8ef921ee28c2940c7bf1cde2b2c51a8fff233648ac61084a7212e4b3c3a3838b1bce171c5f29281088d4bde09e868ca5f3487c21b86190fce14e42e884a10c1e4ad497382e103fa222c18186b324ba44147378aa91e8e20bc97c840703aa4bdc1598bcf07da40348d5922107b54be690f84370c321f9c29c85d10942183c8f392f924264b7a97cc511179e40341ed8fbd1f4e168a97bd21f086e174489784a0a3af425c5e58c570436475c4cd52f59e82425c4178747207201a2977d2ef15513afe7de83db0a0e27b46bf8adb192a0a14059806b2212440c07d8a231b6e262c317889913b61fec5cb911b0dfe281c46885391342311c75f81d4a5e7406437f52f18faa183c72c80e9167a2ea44f68d7f1cde3c5421b8d35205a447437f89670f7e01545658a351ffe466c9158c21094e4b3c9788f41212e20bc3a390391f154bc69788e6f259e3d0484b865f172e30d44ed91031fce423474282b30dfa2f2c62b821b07da2f3c653898b0966379c511840d0b8e141c2c886411ba60f6c7df8bb303120d0c7de80e502ca188c5ee91112236168c2308a07219241dc419928ca5e32aa474a8fe6a59f419c85e92cea487490c1d05281a22a4a02977cf6d1ed23d1c417816b0b22103445a82c7256e30fc03452ed8faa183c2508a7f0fce14e42e88f15086d4bae2038054a5d31f5430784a106a6250c30c87e70a72174478a8436a5cf04348f684a1086e183c90f87d4a5cb44444fb52e3a3da0b840fe80e9167a222c53f89430fce0d4c29c80990ba2302491a8054a5c31f9c53f8302a4eb3efc93a83eca5bf46045e752dd9ade320435c52db8d724b668c18832a4231bf47a39210a5af03942d18fbd11314b4e9698fbd1f4e168a793c5291a42255c6db85bf1e4d4a7e04085051b0d4aee90e91a12436060c2538075212e3d0495d52d387b63b3279cc5a31f7a0f6a7c5d10f1cde35a403491151ade1d1c2a084a71f1629428f7d0d3128247ba8f8c43701d22cf48f880991e72072435f830314fe1f9c29c85d10942183c3ea925d15523a548974f39a3e202640748b3d175227b46bf84371a6a1bfc5cb89db208a386c73787af05b244146a38e591bde3ce474a92d314fe0c0c94f92d30c32250c50680e9167a2ea44f68d7f1a6a1bfc7378f47105e484480d82b3256a183c25085d10a72311c96881d50b8e0e7c07b8be5256e35a40348f63222a1d1c1d08bcf094e06343c3921b0b7e308481a83db0a0e0fb294fcaa907da2f3c4c58a230a0e0f6c7de8fa70b453ce68f8809901d22cf45d48437208a386c73787af05b244145b98d471cb237bc79c91ed05c207f44458a7f12861f9c3598a0d0a72075481585d1073e0e84250818d0c1e479c96087bf0faa4a7c28883db24ba129c86d92231f7a48ac8f78aa90b463ffc8858a352352445494e4f3986063ce496b83db1f7a3e9c2d152d787da141c2df8787179d40d67de90350b454b564e390b2a4232f2c504921100e94b4e8f682e10fce1acc29c81d50ba20e7c250860f0faa4ad492e82b31552173c5048f4700d245fc6bd52d181d22cf45d48c4703aa0e7c4658a490ed60b6c901876f1fe13c0607b921505b53ce64f68d7f1a6a1bfc5cb8e6f0faa447480e9019186a183c53587bf094214442e8909910a614e462381d5257a436c253921b245630847ff8a35231e142c156876b081a34ac2e38acd082603dc16d92b71306060c77c8f39211e3c0483390bf259f1e9452851f1886e47b417081fd078a00d46f7835318da250c30c888b0fce0c0c29c902b0ba20e84250818d0c1e1f5492e91f108be2aa474a912ea3e318643f385390ba2128430787d524ba4ad48f682e10d6607540fe888b0606411470d8e6f0f5e0b648828d471cb247c474a82b315521bf47a38bcf07da40348d583db1f7e48828f8c6190fce14e42e8912f094148867de85a321924364910878317ca34ac2e386351bce2f0c4f081ef01ca47c494652219cde01a46b485a506a24882918d0c91e8e30dc918917c9f17308490d522183de129c072921b18424a328edd15d1169461e8c38590a59b44548e151c987d201d2943c76b096203da8fed021179e4a147548eab25864b242df84370f0e47f292cd01d0dfd4a1656d8c9520421b248dc9285249610dc8fed01d23f94b2e8819105092a07548848ebf8fba) (ReplayFast.packedGroup 6 0x345c325874b02ba16a44df8fe9146a031c1818099094e430c48a8f4116e2105c4be8c951a56408431a898b1a42288c6db862f11321fec2d190c91f424ccc8878147222a20048b152999e2a10dc7378def1bda3b5c76e8ee11dca3c7c7909293203a3f6469c83a10ab21bfc1898777228234d46b089c3061222b46bf877f1fca470c36d8d170c961d2c7f48a35018e0cac253903b122a075420b909316ba4a6402a53479e2a10dc6f78ded1dae3b747708ee5252640747ec8d3907422f3c2ac86ff06261ddc8a08d351ac2270c4568d7f0efe3f9436d89ed1a2e192c3a58ba902ba3fa451a80c7167a0c0c25390c3122a16a420b8099192a4ccc8108a2313154d163d782d8a06b09044e18eaf1cee396478a84371eae40e44f68d7f1a6a1bfc7f38f27236618ba81ccdef2022129c7a0920d12fa34ac3b38501096610340f591a1243a477c2ac9141115a40e436d50d79d5e3c5421b927b179e1e1c2df8957236618ba8c0c2411bde40442538f41241a25f469587670a0212cc20681eb2342487492591df0ab2450445686db1e2a10dc7ab8fe70dfe34d46bf89ed20732ea40ae8b3d060616a47ee8098a66f477c2ac9141115a1b6c5d4815d26760c0a994cb3314a14cee8ef8559228222b459e847f0b5226fc99d8098a62f3b347f353399eba4cf27eeced91da637bc80884a71e82425c70d8f5b24d61f5c84886fd1fb94cd69a18f15252615648a088ad07da2f3c21b86db0e96031c48a8417192a3a549a085070b7e1e1c899534187b63ef49a053439cb23c5421b8def1bda4d0c72c8f151bde477c80892b10ab2129c51a9141212e3d0486193350a721f9c99c85a901324c5c99993290dfa086c62b838b096610340f59336a6533c5421b91df0ab2450445686db0e96031c48a8417192a0a14994925d23be15648a088ad1e2a10dc70d90451cde1ebc16c9105267626fc23f8ba913da35fc69a901b0dfd4ca69618a2326520c6c1595317a3be15648a088ad0db63c5421b830302ba29fc4f6847f1afe26fc69a86ff172e276c98b8f15086e477c2ac9141115a1b6c0ae89ed1afe34d437f8def2022129c8618f41212e39640e48747071612cc4be8de70972103469585c71916376431a8be5021201a42e78bcf264640e470d90451cde37bc3d78d4705b2441480d918123be39bc1d0877713860c248d08ed721ad4c5e55483ed179e262c511850707b63ef48ed534384823b5c76e8ee11dca4a4c7ec8d3907422f3c1f6855906261ddc8a08d6113860c24456877f1fca1b6c68b864b0e963fa451a80c7094e430c48a8417192a40844c593431e823c8478f8b711bce171c5f288ad0db64c5c29c87e707da2f3c737815d14fe40e44f68b3d08fe351c6bf85a9137e34d404c86ff203a49743c38aa90b7e07243a38447206a141a9a1c30326863d047908f1f16e212cc20681eb1e4610dc59e8ba913da35fc69a86ff203a4974554882f1eae1f5a9a1c5a901324ccc511850707b63ef49a0cfa70b454cfe86491c3251a44548b1533da1de1e145b0533b9bde404425392b1146a430c3bd8fd11e82425c52d86bf1fba3d7c7b08f63256e22d468c840d1a5616444be862717322dc27eecdef2022129c7a083a10eee270c8d0920d1dae12cc25c840d191637640848f7900623f728edcfa70b454c8e7af8f6113354ce66f78f15266a14e43f39011094e3d0421b8b3d175227b46bf8d350dfe2e5c53f83032672411470d8e6f1e2a10dc6f79011094e4ac451a90c3167a4cd429c87e714fe0c0c99187af05b244146a386191b4226fc5d489ed1afe34d437f8f4123be117c41791db07421ddc4e18309241a379c2e38be51ad201a488a83512386406c0f785a31f7a0f6c76653399552497480c8c3507421ddc4e1921d241a12cc20681eb05661bf499bcf571eb61f5a8edc82f08be476a99ad011094e3d048ef84371cde4afc2e8902b0d9212841d08d470c1e1ddc3ea92b513860c2492e920d1552379c2e38be5225e0acc2e78351179e149c8069035a22a40d41ed5333a64a2aa2998c6910c094cae6408a509fbb1afc8f488530306266a997cf15086e477c2ac9141115a1b6c3a580c7122a105c64a8285016637bc80884a7256228d486186c924964cbc7418fdd26561b6c36492bf0a721f9c0ae8a7f13da11fc6bf89bf261a4c9a995cbcf060601ac99585a901324cb4554930d01f635fc4f68ba908fe0fb44df8db71f42447a7eec8ad0db61d2c0638915082e32541429011094e430c961903906064c8c2d48099264a2aa4511930d1afe27b41958ba908fe26fc35f932913b60c6c5cb82b316ba3dd48eb821b07420e7c3bb81d51386101c7ee92baa65f37bc740532d9e82425c7ce80870e8e26fc1c5847f12fa12e45d48d2b191627b447781091afe34d437f901920362f2c8eb807503a6432a995c6c9257e14e43f38619167a36845d489bf13da3e746bf930d15514ca64c58bcea6473d0484b86c9257e14e43f38619167a36849918ba9137e1bf462b89ed16e235fc6f3930d0b8e2aa45f2845f06a201a281cc8ad0db63d0484b86c9257e14e43f3924b02ba29fc4f68b3d08fe35fc2d489bf1a6a4c3404c86ff1552406c0e487470b9e40e2993cf9d15514bae7f68acb25d54c9604392f4a6471b249258b3d175227b46bf8d3520361bfa81cd03923494c8696185bf0f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x222c53f89430fce28341a98539013240ac2e883a1094248d40c6860f00aa1f5495a925d05662aa42e78a091e8e2f3c1f68f8b201a469c5f2819d07b6171c1b68fbd11961e9c2d18075186e18ec04091072309471621b80e9167a2ea44f68d7f1a6a47145e787870b7e0fb428383db1f7a3e9c2d151c59fce1bfa95cc9bf1b4213dc30c888b06a61f9c3598303013214e42e884a1246a183c8f387d524ba4ae404386d51b1a2aa402a8e95080e14440ea909921b632cc5e783ed23561b3c8d4910b0136471429952b98c1e1f5492e92b5225e396474a82b324222aa2987c6c924964c3498792b91d2a3c5421b8d351fce1bfa95cd10301d22cf495f85390fce29fc18186191b4226fc4a1835301321afc9258e1b208a39bc6f792b9167a4afc29c87e714fe0c0c554882f0c3236844df86bf1752311c92587d50c1e27b44d083431cb235fc88292ef25fe10dc3df8d350dfe259c5cb89db262206fc33988d907ba340c62d80091b7a223c7598bcf07da262c6908db70c5e22643fd92cb0b46101c02a8acb246228d48538fff25ea48b295cc2d90f2e2fe41ee8d03001219cc30e89ad1d664a3c978530f81d22cf45d489ed1afe4c3436492bf0a721f9c53f83030c32250c1a98099249639649878e9501d21b249258b3d175227b46bf8f15086e34d47f386fea63309040748b3d175227b46bf83ed179e4c643c385bf0a0e0f6c7de8fa70b4547f60748b3d175227b46bf8adb192a499c3bd8fd114b62a743a68e1b1cde413472a867f23fa386c8268e6f0e9a499c3bd8fd114b62a7472a867f0d920d0c1ed9045052a1ed41a2866305b20bf42cd8dd5136e340c662854f07ba2b7c3668aaf1756437456184031176381c95c92831d523aac07f8369242e2e5c4ed92c9086e4b0481652839c0e22ec2018ac321ba1d345d5829524ce1dec7e88a5b155e1b3470d904d1cde2a7472a867f0a9e0f7456f89b71a06331417e859b1baa41143da83450cc60b6495c86c9068600240748b3d175227b46bf91b924963acc95f92c30faa14e44d0860f0fce311c30c8a7f128636841818353137e026435f8f15086e34d488e86ff12ce1efc5cb89db186a4a0c20380551596197c51a8fff2456129c84b8f4126863a0c8468b630566442c37e8bcb18ae2f3c1f6824f131612cc6f38d21144610342e38db70b222f9444c8bb301ca059480353438a9e0f7456f8def1d014a0e45d80992206411414a8e1b1cde1ed41a2866305b2441426889b71a0618742a783dd1a0a28fc45392670ef63f4452d8aaf175637bc6f68de9092a40f40ea91090fba1a3409e8da51d862a648798772a3fb47f412051639e2a10dc8b18ea91d564a0c7558e1b208a39bc6f78e9b1d820b643cb83dd15be3a02941ce55136e1ed433f8d03068a4c84339866305b2441407f83691d7a4a6412091df20224ac42ac84a7146a45047a090c3115a1b6c3a580c7122a105c941877707423d7c7b08f652032491c37f8fc4a507477c73789c3061248348e18de71eba43bc2e38dd31eae2d846408bcf00aa3eac5ae8a0707da2e5c595928313b5458e78a84371c3641147378def22c64d0c86b824123be15648a088ad0db61d2c0638915082e325481a877707423dd48919135179e1bfc3c38d350b7e35fc4ab89ed0c5e4cdc77b910526894d0e72c8def26863a5499a824123023c5421b9335048237bc9a18e951c36411473787af05b244149a0877707423dc47ba8511266e27b46bf8d350dfe3dd453592b505654d0699a824123be15648a088ad0db64d0c74a8f15086e4d048c38def2022129c7a089c3243a4834259840d03d63c548d091df1eae10dc74a8e5912fa34ac9a087670a0215648a08fdd013216a459e8ba913da35fc69a93170dfd461e181815d13da35fc69a93170dfd460636491810d923c5421b91df0ab2450445686db0e96031c48a8417192a37bc80884a7256228d48618f41212e443c70d90451cde3d847b18f752556448431786ff16ba3f1c3fd8d350b4635fc4f68ba902ba4cdc59e847f060644142d489bf05b202643018bf90d7e015468186cf0c3a33148d480392216441c1c59187151546061d08777138646028b1cf15086e386c8228e6f209a37bc6f48e550a9e26dc3da867f07ba340c1a288a71a0a2c0456f8009198a198c16c91631d463a9475791b91dee35fc31789ed12ae2ea42df8b3d255e49ec12091df20224ac42ac84a7146a45047a088ad0b521b6c04c874b02ba031c181891500f6105c64a913507421ddc4e1921d234248340c184b30ee6103452e860521c2356c346913b17820af471391070f85458e88286c906863c5421b8def1bda4b0c75991631d6e1b2492591051e2a10dc15c8def1bd2477c80892b10ab2129c51a9141212e3d0486188ad0db61d2c0638915082e4cbc88791dd028e442c88a8ec70d9e2ccc1c584b31bce12e420685c7191629742c882250c82374c175810926621f5430786ff12ce406402a83a10eee0c245288f5d190220ca998cd351afe27b45d4815d167a11fc18185a9137e026435f933115964aec35c8c2126554cc602a8b5d2032406c1d086fd1796315c0c48777176601d41f189c314264cc48d0516384823b5c76e8ee11dca3c7c7909293250a3f6469c83a1179e0fb42ac8d7f06261ddc8a089ed1ac2270c4568ba90efe3f9436d8b3d08fe) (q (ReplayFast.packedGroup 6 0x37b476b8def1dca0e843bb89c31dc234e476e8fd9062635843bf8d171fd2129c5618fe50c9628d48618f411e423c7c5b88de70b8e2b246e9897d1a560ab4259840d03d60c2479192671176437c70d90451cde0fb46db862f22c631249758f57233a1f5c8ed8d7f25ce10dc45686db0e96031c48a8417192a40845e7898b1a420fb46db862f13da0cac5d4815d167a11fc18185a9137e2d6c417809923664ae45ae8f3920394ae68828ec902c629447ae91370e0601547d3840717de4aec0ea52e785b21ebc36487fb1f4e168a987cf570639453e3bd914ea6370f6c98cca0722360d0a8fec17b1ca9454678a8437252615648a088ad0db61d2c0638915082e32548108bcf131634841f68db70c5e1b24961924b0ff6288c9a391510b45476e1f68bcf086e34d437f901d0f0e16fc28383db1f7a476a79ccfa71e723b3295dd0d5231d4bae78a8437252615648a088ad0db61d2c0638915082e32548108bcf131634841f68db70c5e351c36487fb1f4e168a8cec4370e96031c48a8417192a40844c58d211b6e18bc7918f211cde3d5c7d387d70b463ef43fd83db2236141c2df8a230f0e407437f8b5d1a6a35fc4f6815d060620bc5ad8aa9140e24a47aa932980aa44dc99491c2a26f43bc6408b60a2c726cc36487fb1f4e168a933cac3080622ec7038e1b208a39bc82690dd0e9a2eac14a92670ef63f4452d8aaf153a458c73a8e7b1d1a3ab47588e5507da1ed460a867f068a316c7e386630a4a18bc16c8db71a4214a47f386ff226e03a459e8ba913da35fc69a8f15086d44de73a8fe70dfe44148a188ad0db61d2c0638915226e156470d8def1e2a10dc20b8d35192a2d746bf913313da09045d4815d266e40449588b3d08fe0c0c7ba84a7146a16a48ce83a101321ddc10d86bf13864bac95d5163a4ce1dec7e88a5b18c22a743668aaf052a2eac3a690dd1586100c45d8e0721be386c8228e6f209a37bc8b192670ef63f4452d8c610d9a2abc14a8bab0e9a437456184031176386c8228e6f1bde47f498c8eab1d363b0416c879707ba2b7c7405319a6323abc98d8f27236618ba98cd31901d22cf45d489ed1afe4c3c97382e103fa03a459e8e1b208a39bc3d78d4719522dcc25a82d925724ba475f925d243e10dc9848aa91d2a4c0c4a186190fce14e42e8912f09414c0e1a980992606186453f8da106061afc4df4ebfa2064b9c17080e9167a1f5430784a11d7e3a5497689430c321f9c29c88d11fce1bfa976c35301324bb45fd83030d7e26fc6d086190fce1acc29c879f11a24afc2e88967223610dc02a8fa9080e281c0ea86cf25ed3afe3ea860f094203a459e8ba91d7e4b9c17081fd078a250c27b8619111626fc3f383030a72117c46892bf0ba22aa437f911b086e44c45cb8fa513b6168c89583ec9d7f0d4c04c92ed17f60c0c35f8087137e2aa46d086190fce14e446892bf0ba2259c88d8437226201547d28fa9080e168c75f83eca5d303a459e8ba91bde4ba490f843724ea4a0490f843724ea4b9c17081fd078a00d472c835318da250c30c87e70a72174481584a10742063497c8e95225d4a0604c92811d2a4bf47f99138a5fb27b46bf8d35220637bc89784a112ce174429c89a1188e4bf43df910f1cde37bc565865f146a03947ff919b2456308425390971e824b3c74088d50b3609747598801251a46a47ae90ef22160e2c7ab8de70b8e374c381820116c14bf602a840703aa1f743c8868d01ca2e846d2813d260d4a0659e921f086e49d492e910525ce0b840fe83c5006a203c72c8def15523d1c94091390f0e16fc97e8303105e4bfc30c87e70d6614e42e8902b09423fbc30792b5246a101c0ea81d305662f2c504899b22fe469291ac6190fce14e42e884a10c1e4ad48f3923525ce1e7c554882f1e8e440c72c921300aa144456586ab0cbe3a2c742900d146a1a3407282b307b63ffc5e58a091f7a0fb48d285a323560b1c0ce90c9246230dc45b840d06da429c0448591001a4bd410b8bb3094e188c915883326014a0692e8aa91e8e2cf45d489ed1afe487c21b8d3524ea4b9c1708e591cde1efc97c8da1137e4a0497892fb0c1e44bc5e7900d07b63ef47d385a2a5f712844b385d100aa14e42038c4725f54bc63df8f47086e4414737830314fe1f9c35985390ba240ac91a8055080e07540e98bf3146a3ffc8cd922b1842129c84b92cf0e8e0e2c259922112f94ba60748b3d175227b46bf8e6f0faa183c25092e901324bb418192f1080e3c5421b8d350ba2447437f85390f7e311c0ea81d317e628d47ff919b2456308425392cf23ae406a95cd0451c3639bc3d782d916e639640748f15086e47b417081fd078a4ae421b90451c3639bc3d782d923e2101c8e292e306061afc58f809900aa0d4c91a8f2ea38b411470d8e6f0f5e0b648f8840701d22cf45d489ed1afe10dc69a91051a8e39646f791c51d2a3e2c96990451c3639bc3d782d9080e10dc8f682e103fa0f1401a91051a8e37bc1a98c6d128618643f38539205617441d084a1246a063430780550faa49745548f47179e0fb480691ab07b63efc7de85a3219248c48be8c37214e43445f2819d01ca171c1b68de7001a4834610928d21de3d5c38152d381324b4c37f8b9713b6406c5e783ed131648445548a230a0e0f6c7de8fa70b453e2e21b91ed05c207f40748b3d0606) (ReplayFast.packedGroup 6 0x3c8478f8b711bce171c5f283091e46499c45d90df1c3641148268deb250a3aa4755934708062b0c93388bb1c364114737904d0f5e19fc99682d91fa23b0498c91fd14b54d1e59592c32642281c511901d0dfe34d46bf89ed17522cf423f85a901324d1c7a090fb02de035c4df8aa91f3a0ddc3a38068a68f312448b8d81268e3aac70d90451cde41346c0853b1366340c1a2932117f226dc20e82d91d8203fc1b48ebd1caa05ec94c5285886e2f3c8ce862f252615648a088ad0db61d2c0638915082e3254810898b080637b476b8ee11a723b747ec83131ac21dfc68b8fe9094e2b0c7f2864b146a430c7a08f211e3e2dc46f385c717ca499c45d90df1c364a1487c84031bda3b5c7708d391dba3f641898d610efe345c7f484a715863f943258a3521863d047908f1f16e2379c2e38be505d6374c259840d050607ac6c48f2324ce22ec86f8e1b208a39bc4d987af0cfe351c9968c4905b23d5c7e890fb02de035c67e8a5b22c644145e78437252615648a08e1b1cde4134993817b1caa39648ed8eaf24f61e1c2df8957236618ba8edc437115a1b6c3a580c7122a105c64a9021179e262c6908f411eee0fb48ed8db71afe18bc4f68ba9167a16a404c90ab159646cc8868eb702c6138496e8a50a15701545ae901d215649743c3911b155216fc1bb87470a0e281c22383db02c63ef452881ef0b454c9e7ab92930ab2450445684371cde3e9c2d193271f7a0f6c36d874b018e245420b8c952042262c6908f41218636dc283862f113216fc51187fb0f0e2aa488d901d06ee1bfc5ae8a071a6a01547aa8d7f226e27b48e1928d17524454072847f052240144df532787da3abc93d87870b7e435c4ab51638fae3c2435d52858d924a1477b87fb1afe4b0c92585a313da288c80e8ba916ba2cf423f85a90132458c87d816f01ae33f44df8aa900aa3e743a38c37088d458e8b18c48a68f0f746818a5b0bb63f4469f91d8a33b4a4c2ac9141115a1b6c3a580c7122a105c64a9021131634844ab8db70b7e0fb43c3927aa48b13fc92252eb9562099a86bd1b30c5d4c3e9498559228222b436d8f15086e499c70d9045261e296c7e8877b21ae4bac8b085872659435e9878a5b1fa22f6478a8437252615648a088ad0db61d2c0638915082e32548108bcf131634842018ac324ce22ec70d904521ae0fb46db862f233a4cb473693470a0e0f6c7de8fa70b454d1e5e785bf0f0e3c5421b92930ab2450445686db0e96031c48a8417192a40844c58a23264e4d1a8cec6c90ff63e9c2d1532d97b21dec86f8e6f13661ebc8a8cc4905020b62987cbcf08062b0c9498559228222b436d8f15086e22ec70d90451cde413472f930f25d61ebc33f931905b205ec7608e54a61f4c3c3088e5f1e2a10dc9498559228222b436d874b018e245420b8c9520422f3c4c58d21080637b476b8def1dca0e843bb89c31dc234e476e8fd9062635843bf8d171fd2129c5618fe50c9628d48618f411e423c7c5b88de70b8e374c18492671176437c70d8e6f209a435c1f691511b6e05ec317916318923d547d391b30b46058c7de87fb14a20f6c36491370a0e3b3433f901d1caa2d7472c805512524d1a8a8cf15086e4a4c2ac9141115a1b6c3a580c7122a105c64a9021179e262c69083ed1b6e18bc8a8926721be397c70d8f151dba3b847908def1dca0e843bb89c325260c245618ded1a723b5c7ec83131ac23f943258a3508061dfc68b8fe9094e430c7a08f1f16e2379c2e38dd3086e15648a088ad0db61d2c0638915082e32548108bcf131634846db862f22c6312487d930f076e18445f28f731176381c8228e6f0f5e351c16c8fa70b463ef41ed85070b7e288c3c3901d0dfe2d7469a8d7f13da2ea40ae8b3d060616a404c8f5523664ca49a38aa9265a1d1c4828c53144e445494c51518d921fec7d385a2a5d71d2c0638915082e32548108bcf1316348475583ed1b6e18bc2cc8ea916563eac50353199d560fb47548e1b208a39bc3d78d4705b203fc1b48ebd25321e1c2df850707b63eac98c50d7886e3abc93d87870b7e255c8d9862ea65324a4994530f979e4a4c2ac9141115a1b6c78a84371c364114737930f1d523aac86b87af05b2208c8a790451c3639bc3d782d91d8219fc56184031176413472f91fd1d560fb47548ded1dae37bc77283a10eee270c7708d391dba3f641898d610efe345c7f484a71fca192c51a90c31e823c8478f8b711bce171c6e984b3081a07ac94983091e46386c8228e6f0f5e351c16c8f5701fe0da475e87d72532470c3c38f5d21de16fc38185071f624c6a86bc74b018e245420b8c9520422f3c4c58d2107da36dc317859916563eac503530f880637b476b8def1dca0e843bb89c31dc234e476e8fd9062635843bf8d171fd2129c5618fe50c9628d48618f411e423c7c5b884b3081a07ac791930f1e2a10dc9498559228222b436d874b018e245420b8c9520422f3c4c58d21080637b476b8def1dca0e843bb89c31dc234e476e8fd9062635843bf8d171fd2129c5618fe50c9628d48618f411e423c7c5b88de70b8e374c259840d03d60c2493388bb21be386c8228e6f209a397c86b83ed25d636dc31791631892082c8a887af0cfe351c16c919d004a47f2975ce5f1e2a10dc9498559228222b436d874b018e245420b8c9520422f3c4c58d210806))) (q (q (ReplayFast.packedGroup 6 0x3ec64c5831aa33b37bc1209011094e4ac451a90c31e82425c5b884b3081a2b348478def07421ddc4e182412022129c9588a3521863d0484b8b710966103425c8c8b021225f46958cb91bb229748ef8559228222b436d8de91752057481c919d167a0c0c30285a90dfa02647bc8f7f00623e04859847d0a654cde69a91b90dfe0fb4954d2a9172d467645686db1752057459e83030b52060c04c533d9a4a4cf28b1cdef261e09048ef90ab080640442538ac31e2a10dc93388bb1c364114737904d0f5e19fc6a3932d05b23f448828a5b249a458c7548eab10463b0407f8ebd1caa39240bd91c3233a1cdc62b933713da35fc69a86ff2572406a8cecf151eae3d7421b824123be15648a088ad0db61d2c0638915082e37bc80884a7256228d48618f41212e2dc42598de7081a171c5668dd3226e467402a8fab16ba281c88d834307b63b343ea90190c1e423c4b383371a6a0c0c6bf9004a33b37bc80884a7256228d48618f41212e2dc46f385c71ba612cc20681eb21de3d7478a84370fae467489b89ed0e0601546bf8fb11a6a281c4b3911b0c1e0d0c3ea83db1d99458e93390df1c3626cc62490fb0f5e100c6f7930f048240442538ac3256228d48618f41212e477c2ac91411e2a10dc45d916313861ddc1d08ed91ebe3d847b193270e6e0edc5b884b3097210346458d890b2208940848f091f561aec1e9927b013216a459e8ba913da35fc69a86ff22463ce480c53279e2a3dd47b28f611ebe411470d8e6f05b244148ef8559228210dc9938f751eca3d847af90451c3639bc16c910523be15648a08f15086e448c37f8d351afe27b499b91a3144e4a2492353279e72406437f8d351afe27b49939336a2c74c3c12091df0ab2450445686db1e2a10dc8d091631cee3abc81a8337060646cc0ae8bcf0c5e27b44ab8d7f0b7e34d43c39318a06b458c5e78f15086e4c3c12091df0ab2450445686db0e96031c48a8417192a39dc924898b08062b0c6f79011094e3d0490684b3081a07ac90e8f57208a41347378eaf23423b641d087771c361ebc16c910524ce437c4d98c490cfe22ec81a8e551c921f5c8d9862f12ae16fc51187871fce1bfc69a8d7f13da05748ce830304164baa95ccfab25cf4c6c766500593da0572855c2b918420c248d087771db20e8293dd10705b635cc5658a12a3b74adc4df5245a48a2942993d1a3267b289c7f69246a6333f9c37f52eb905e2aa28b1c40315864c3c1208def2022129c7a0920d0972322c0848de70b8e2f946e9897d1a5623bc259840d01da468476c8f151a8e3d5c90e8b8524ce437c70d89b3189243ec8ef8559228222b436d92b1146a430c21b88bb1c0e39bc71391631dce3bac2c68337076e20dc18191191eaa3d647d38f3902ba18942d183ed179e1f544f689f31f7a183c6bf8d8b07b6128469a87a90a0e174437f8967022e14e45cb8b6b0fce276c9758a7f13162cf46908a230b5236dc04c862f23660f349948aa90e8e469403a899b1f3a3e645f990caa2c7100c561930f048237bc80884a71e824834259840d01da3c547ab91a1243a2e1470d8e6f21be19fc2ff87eb256228d486184371176389c8268bcf22c605ec72a8e59207227b46bf8d350dfe2e5c4ed898b1a423c247ac883707da44646db86250c5e27cc8d98d8b079a1ea408b8b6b2509458e79c840315864c3c1208def2022129c7a0920d096610340f5921d1e2a351c7ab8bcf1bce171c6e9897d1a5619a43b38501208a386c73787af05b2499c86f89b3189219fc21b91df0ab2450445686db0e96031c48a8417256228d48619097117641348b1840315864c3c1208def2022129c7a0920d096610340f5921d1e2a351c7ab8de70b8e374c4be8d2b0cd21d9c28080ed23422e148228e1b1cde1ebc16c926721be26cc624843723be15648a088ad0db61d2c0638915082e4ac451a90c3212e389c784883722323d547ac8f5b1f4e18943eb85a307da27cc7de8d8b07b61ea4283811716d64c6415f80252346424479f933d14a21e948359284a6331f543078bcf208a386c73787af05b2441493390df136631246a384031bde4c3c1209011094e2b0c9588a3521863d0478a8437117646744f68d7f1a6a1bfc4b38b972652276c4c58a231552173c80d51639d6600241ee832522c60afc01291a30416424472a8e490fae3d547d3926b267a29448e193190f49458e1208def2022129c7a0920d096610340f58f151eae487488284371eb646cc3eb83ed0c5e46746db89ed1a4235fc4c58d3513b64d1a94cc3dd00123aca98cd1150b6227929a3cb970dfd4a1613388f525d54cf687791370e0601544378b5d17fe3dbc80d519da3be15648a088ad0db6057499b86fd06054c3e78a8437252615648a088ad0db61d2c0638915082e32549878e751cf63ab4758913307da14a46908db7236618ba987c4031bda3b5c6f78ee507421ddc4e18ee11a723b747ec83131ac21dfc68b8fe9094e2b0c7f2864b146a430c7a08f211e3e2dc46f385c71ba612cc20681eb1b124a4c1848f2324ce437c98790f9233a397c7348a511eba3d5c18e933d0d75467678a8437179e46743178599261e4a4c2ac9141115a1b6c3a580c7122a105c64a90211316100c6f68ed71bde3b941d0877713863b8469c8edd1fb20c4c6b0877f1a2e3fa42538ac31fca192c51a90c31e82) (ReplayFast.packedGroup 6 0x4adc7ce874710a649ec8d251b19bde0e843bb89c3170a4c3c20182412022129c56192b1146a430c7a0909716e212cc2068acd211e379c2e38dd31bb203b40f5916323be42ac78a84370ab2450445686db0e96031c48a8417192a0a1405992671176437c70d90451c4e3fdc7848f551eae3d647ad8fa71f5620dc3eb8bcf223201ac31289f31b161ea408b8b6b250a46c45e78fab1eae3d549338ff71bce171c6e98def261e09048ef90ab1e2a10dc2ac9141115a1b6c3a580c7122a105c2019011094e2b0c9588a3521863d0486f8e1b1cde26cc6a38c4901ae33f4922913700aa2d745cb89db13164aa47548eab140e0fb488d834307b63b342838a231552173c80d52a99e2a10dc45686db0e96031c48a841716ba46747d385a31f7a0f6c5e78b9713b6262c79c83ed2036141c2e791cea36346c47548eab140e0fb459585990c5e36dc69080fb1316276c5cb86ff16ba34d46bf89ed17522cf423f85a901323ed49548c48a3631b245e7824123be15648a088ad0db61d2c0638915082e325445d85a30ff618bc99b8d7f13da2ea459e847f0b5202648d886c90ff618bc64a828501662f3c0358401221a100c8618f41212e2dc46f385c71ba612cc2068dd924ce22ec2488db71776348407d89fb13162cac4ed8a07172e2d749549326a3633b2c1f6527b8b9e3de27dace6f1b0214ec681834517f2107416c924501fe44dc02a4ecb9cee3abc9248ecb140d4aa687d816f01ae33f44df8aa900aa173c3a38acb1ef2214c95353279fee43e486f8e1b1cde37bc6f58c49122e360429d83dd1a060d145fe848d17f21074922913700aa468c99dca59143e474687b82dc9fdb0cac7f691d103a9467673b8eaf1fce46cc3178f26a24334d46bf832b1fda075484980c4a2c73c5421b930f0482477c2ac9141115a1b6c3a580c7122a105c64a84031bde40442538ac3256228d48618f41212e499c45d8e0721be386c8228e6f209a458c8908ea91d563ab49908ff7233a1cdc5cc921d18ae1fe44e191e90eee406c1d086ff1ebe3d847b18f651a6a4cec6bf82d913da2fe40d8815d1a06166c1818d811baa31247d590fb140e189c59585910b32103431784b325560e2c8448e9b22162d8a8ced16322423aac7568ea91e2a10dc987824123be15648a088ad0db61d2c0638915082e325414284031bde40442538ac3256228d48618f41212e2dc4259840d159a46749938337060605747d589ed140e0fb45e78d7f165634d42cc86ff0c5e4aa2993d08f1eea2f3c1f68fab140e2cac2cc862f264d46762018def261e090480884a715864ac451a90c31e82425c5b884b919160424259840d044a164493391211d5a458c755932123be15648a088ad0db63c5421b88bb21be386c8228e6f233a3d7c7b08f631eca3dd480c933b0dfe0b6469a8bf91afe340c4f68d81175205746248b3d060643ec2d48a8b0c4e02647da8f0924f546766f782412022129c9588a3521863d0484b8b71096610340f58eab1d5a3aa478a84371eaa3d5c7ac8f5b1f561f5c50383ed179e467459589ed0b3235fc3178d351b6e1bfc69091b0a243458c78a8437261e09048ef8559228222b436d874b018e245420b8c95080637bc80884a724ce2b0c45d90df1c364114737904d224239d473d8e931d6249341f691d91f8e26dc3da8fd10c5e340c1a28a5b1b6e36043318d2118920b6429490fb1fce40e462b87f9056647a48f150398482477c2ac91411e2a10dc37f8d351afe27b45d48b3d0b52026445686db02ba0c0c6f79011094e4ac451a90c31e82425c5b884b3097210346458acd0b2208940849039076e0cdc3f6908f1ebe3d847b18fab24f60f4a81ccf15086e1bfc69a8d7f13da090481c8f5f1ec23d947ba933aa07337bc1209011094e4ac451a90c31e82425c5b884b3081a07ac1d0877713863d5c81c8f2b1e761f5c7ac919ca243458c3648def261e09048ef90ab1e2a10dc2ac9141115a1b6c3a580c7122a105c64a82850166100c80884a715864ac451a90c31e82425c15c87bf0bee499c45d90df1c3641147378ff722421cdc2728b99243a315c3fc834113863f643bb831307423d7c7b08f631eca2f3c0358f290dfe2d7499d8d3505b23c247aa8fa71afe1e5c5fc90150b4627b41ee8d0307a21fec5d4815d0012360433987ef0c5e2cf41818c49010a255c2d490fb038a16fc04c86270bb21e1c2c88975226a103413383ed1d6612cc2518db7079a0e2c07d93290e8e2aa2890d1630d923c5421b930f0482477c2ac9141115a1b6c3a580c7122a105c64a8285080637bc80884a715864ac451a90c31e82425c5b884b3081a2b348908fa70b462f3c3fd862f12ae4cdc2df8d7f0f0e27b40ae8303066e423c7ba9246a2433d5c2018def261e090480884a715864ac451a90c31e82425c5b884b3081a07ac8b186c91e2a10dc8ef8559228222b436d874b018e245420b8c95050a22ec86f8bcf1eaa3d647ad8fa70fae168c3fd862f12ae16fc3c393371afe27b40ae83030dfa491c8ce51e3986a478a794c6c91e52448299dd1df0ab2450445686db1e2a10dc37f8d351afe27b40ae83031752441499e933a9fef437c70d90451cde41346f58a5b1fa21dec5ec91d91fee176c1ee89170f2e45428eccbd90ef6437c73791d91a06360462482810e6649c2923d13507da4c9e6db82b31a42)) (q (ReplayFast.packedGroup 6 0x171c1b68c8b03d604ac6ec8767055a374c58d81091eae1c0c89b8f5b1f4e3eac18e89dd1dd60cdc8b08e751cf63ab4758924907da168c8d98a071ad618bc2008db7092234845dd852913f63f9c5958b5d0f5e468c02a51619f5644546f7824123be42ac5288f15086e15648a088ad0db61d2c0638915082e325414280b31c3641147378bcf00d610048b08ecb1d523aac4118a0707da0b642488ad10f5e316c59586870b3246b43178a95210636dc07280fb089e2aa2765cf15086e09048ef8559228222b436d874b018e245420b8c95050a02cc5e7806b1f563e9c2d18ecb1f4e168c7de83db179e44341208def07421ddc4e191a11e2a10dc8ef8559228222b436d874b018e245420b92b1146a386c8228e6f0f5e290c16c91a3220a289c6498055143e2d748838b97233a276c1f68ecd1316141c3ea8a230c1e2aa490485cf1afe3fb47bc4ecb8d923b2c3fd83ed0c5e36dc99b80fb1afe2aa44f6886f016227645d4926b167a358c2d4899b013145867d3874b018e245420b9161060649bc2d1815d00aa3ef44f68b5d07b635fc8ce8d351d9a4a944b351e99bde4c3c12091e922c646c27ead105144e3f1280fd01f05093f168ef855922823c5421b86ff1f8a3f528f4ced31dbe47a28b1ced51dc647a695191a0a3633c5421b930f0482477c2ac9141115a1b6c3a580c7122a105c64a84031bde40442538e1b1cde41348d88c570ff247a4954930f0482100c6f79011094e46c43fc921d13861ddc1d08fd9062647a41a090e722c6477c8558f15086e15648a088ad0db61d2c0638915082e325456192b1146a430c7a082b90f7e17dc9338e1b208a3fdc92384e50c5e16647848f551f5640541e887ef010a07142ec897504ce448c79490df1cde26cc3d78d4718920b6492290fb02de33f48828f631ebe1b6c3a580c7122a105c37f8b5d1a6a01546bf913713da25a45d48d2b08fe34648ed4f2996563f2c79451239f56448c80c8f391d9a3aa498d4f29915a1b6c3a580c7122a105c64a92470d920d0c44c862f1dee4b0c3fd8bcf1ec63d847af88bb1e523f1c37f8b5d0b4634d48648d7f13da2ea459e847f0b52026499390fb02de33f44df80550c062b2c78092b6a64f499c7fb83cd036a430c84b84031c0e437c70d904d18924c9c48b8d811346374c1ee8d0318b6171c39d869712d60c5c6f382890716392c8858747174e477455480e5144641c468d898b184e276c82a814d16c614428d8d16321f2100c6f7930f048240442538ac3256228d48618f41212e499c86f8b71096610346c491b1250a3b6478486baa50b46c42018def261e090480884a715864ac451a90c31e82425c5b884b3081a03b456691631e2a10dc8ef8559228222b436d874b018e245420b8c951c3639bc713904d0742423c3bb8ee70b1a270c41b8b8522323d5c7ac8fa71f5618944f98d8b0f52045c5b59285207239d473d8ead1d62493492483ed0b46281c33f8d6b165610044fd8bbb092140e67d58fa71eae3d546f385c717ca374c6f7930f0482477c8558f15086e15648a088ad0db61d2c0638915082e325414280b3080640442538ac3256228d48618f4124ce22ec86f8e1b208a3fdc5e783b700d640e49338ff71f563d5c7aa800306da2c6c6f385c717ca374c6f791df215615648a088ad0db61d2c2019011094e2b0c9588a3521863c5421b88bb21be386c8228e6f13661ebc6a38c4905b2491487d816f01ae33f489b805523b23aa47558369140e446c1a183db1d9a1f543078967224147665e788ad0db61d2c0638915082e2d745cb89db13163e9c2d1919d1f7a0fb479c83db0a0e1f54511860f1552259c69a8d7f13da2ea48ec5039a0723aa47558a0707da2cac2cc862f1b6e348407d898b13b62e5c37f8b5d1a6a3ed46bf8c4913da43ec0b780d71752476455450398d9222b436d874b018e245420b8c95050a02cc0358be51ba6430c93388bb0b461fec31793371afe27b45d48b3d08fe16a404c8ecb07da40e46db90fb02de035c07d89bf234a2aa281cd0df1c36312448b83dd00123fdc1f68eb31b6e06d4690932713162d744ed8b96a3b32cf423f85a9137e02648d2cf9d0e8e46928d8cf15086e4c3c12091df0ab2450445686db0e96031c48a8417192a386c737904d23623dc47ba92a91e2a46c481585390fce18642018def261e090480884a715864ac451a90c31e82425c5b884b3081a07ac8b1843723be15648a088ad0db61d2c0638915082e325493388bb1c3641147ab8f5b1f4e3eac3eb91d9096610341418fab1eea43e488684e11ec63d7c25c8c8b021225f46958d190ece140486f8e6f13661ebc62482d921f605bc88292b7137e42446d0926b0b520ecc9918098a3b31b2493d9246a55339d473d8ead1d62493428882b307da19fc0a68fc7186a18bc8c98528a4f718bc2cc87fb16563f32923cbcf1eea0a144ab85bf0f0e491a8d8c4031bde4c3c1209011094e2b0c9588a3521863d0484b8b711bce171c5f2897d1a563464259840d1bb232448b190f91e2a10dc8ef8559228222b436d874b018e245420b8c9524ce22ec86f8e1b208a39bc82691b11cea39ec7488ead1d62493492483ed146226dc3da867f1ad6340c1a28fc71b02198c3178c4905b236dc87d816f01ae441469080fb155214a47f386ff1a6a35fc4f68ba9167a11fc2d489bf0132) (ReplayFast.packedGroup 6 0x186453f81d5128636841818353137e02641cf8bf325a2171c07b92b71df23c0c6bd82db1f12406a781d09315a6104c698840d1a560db4566812b055a2c6c91b80c51e0643f48478d5b241d48765f99093096625f400184b9081a34ac1b68c8b02560ab458d8109246e031416d90fd042a483a8b0cf1524a64c3c201843722c2467490e4ecb95523e742e78068a2df46e499051c1a1f60acc10d914d00ea0c0c7c780d715523e748e04fd58062214c6bd514d843645328c8ce77225d48760748b3d175227b46bf84371a6a1f54307896700aa3d2490e933aa5b743bc7ae86a90c064b6a7e2c21b20354cee7ef8c572035487664090ef1eba379c2e38dd31eae2d828b0cf4924a64c3c0748b3d175227b46bf916123724c849298f4922c24c3c0748b3d175227b46bf91b92586425c5cb89db080622ec70d87d52326183c31784a10b32174459585390fce186453f89431b420d4c04c921d1ca2397c736858714b63f443bd8bd923463494937879717f20f7468180090c3a40747548a07179e262c5118aa90e8e3e7405d838b1bce12c40e48be5088d487693390df1c3641147378def1bd63fdc8f489bf243a43ec35f8c490606245c6c083dd1a062ff42468bf905b203fc7e381b526754876933930f01d22cf45d489ed1afe46e49619253172e276c2018e1b208a4bd498780e9167a2ea44f68d7f23721b249298b9724be276a80ed1b92212425c986901d15522f943a385c71bce0e2a97ad0df1cde03fc16c8bf9179e340c4c58d81144631244948cfd15520c0c7ce92f4a4b739bc88188c317e603940ea9087080e496a8b0d1ed05c207f41e2930f01d2499c20188bb21be386c8228e6f13661ebc16c91a3080e1dec7e88a5b1cbe312487d892919fa458492e90ab15521f9c359853903aa1744250860f256a487404c8353128613dc44589bf06063e7441782b323832aa484b8c5706a247045b851aba63a0fb48d58bcea43b425c5f98747071612e464581091af601d41cf89bf1b420acc4458bcb060545865cb80e9167a2ea43ea8c350c1e12842e885390fce311c30c8a7f03aa250c6d0830306a626fc04c8bf32579494e98780e9167a2ea44f68d7f0dfe34d478a8436a247294473490df21f635046248aa90a762ccc1a2841d2385472610d91c8a4c32f3c3c392610b7d4b9e87d8c48a03b46e4759930d14b22aa401c81c90e8e3e7488a8446a3733aac8dc524f8bb2493c25352b1a61e03a459e8ba913da35fc95886ff203a409c8cecfab233a3aa475592e6a48f31148a0c4e901d94ac669a8f15086d49867d49260a15722ec987861912860d4c04c80e91b422cf453f87af1366499c20190df1c36468c3bd89bf1fa2296c72f8c49125233f455483031f3a4cca808d09317e62222930d2611d523aac50383ed2236487e283834307b54986930921ea33b467479c5193972e276c5e783ed2326262a93fcaa91d3249fa813ce75204d4aa68458de2a3d3437c70d8c53234631245fc87b71b014b1e7d592c6a4bf3e9c92f530f9e2a10dc56184031c3639bc8268def261e43942b28ce723d2016c3bb88ad07421b6c7b88f750e96031c48a8417192a4aa42018def15864c3c872856523d21ddc1d08ee5048240442538f4123be42ac52890bd256228d48a08dd30b8e232c7b08f5f00b603244e98e3519ce3c5421b88bb1c0e437c70d924714b63f445ec9123115a1b6c3a580c7122a105c37f8b5d1a6a01546bf89ed17522cf42d480991596494a923cf75115a1b6c3a580c7122a105c64a901f179e262c923862f212e42f47a08dd30b8e379c1c5910b16e2232c4b48d2b0ece14047ae8f611ebe3b7c3fe91610bce3d7485e8f41212e3d847af8edf12d2374c69585c70a021d9c6f388cb16e21ff4891921ca2c33bdc96185bf14461e1c80c86ff16ba487469a8055120635fc68189ed198a2ea40ae8b3d08fe16a404c874715962aa416d8c091b1a26fc1818e99133a182a8a0ca511eba3d5c5b0521d915a1b6c3a580c7122a105c37f8b5d1a6a01546bf89ed17522cf423f85a901322b2c16d8c09137e4246848856d1cb23cfa8f4cdef1bda270c8f4824123be4044958921d2156129c51a8a511e823f7c85e8f5d228147a64e18fe51dae3b747708f1f1e424a4c7ec8d3906120c4c5288d611eba3d0c3bf864b1a2e28d47f490bf094e2dc48a0cde70b8e374c7ab8b60a61f3c5421b92671586100c45d8e1b208a39bc987824123be15648a088ad0db61d2c0638915082e32548f48e511cbe39b4734858714b63f443bd8bd922c23dc47ba8fc51cea1444159814d256a30d4535852923221b243d782d923463f527e2cf15086e477c2ac9141115a1b6c3a580c7122a105c64a8f75203e37bc8558a511eba404425392b1146a430c7a090971c3641147378bcf248e18bc2cc898b1f8a3aa4755882305b21ebc9908b2b258640645038a230dfe1ad45548d35017635fc38189ed1ba62ea42e38b3d1bce16a48b74fc59e2a10dc8ef8559228222b436d874b018e245420b8c95248e18bc7e287af0d921fec7d385a29f8b386c8228e6f05b2468c8828a2722463f128b0ca5b1fa22f643bd8def0482477c8558a511eba3c5421b8559228222b436d874b018e245420b8c952022129c9588a3521863d0484b8e1b07421ddc4e1921d23424834259897d1bce000c25c840d1a56)))) (q (q (ReplayFast.packedGroup 6 0x3c0c98780e9167a2ea44f68d7f086e34d43ea860f12ce0154604910524a640ac8c9862f0942174429c87e714fe2b2c88e930b266e4ac41209267080622ec86f8e1b1cde26cc6a392d118920da48558e5f172e30d4737933b1e8225f425c8d2b191618d408491c1203647948e483db1f7e46841a18fbd1842446c2d18a511f463e845038163267d42ae253921b1842294492d91e521564c748d950ab95962aa47a38fa70b463ef46048e6f0c5e226485591b2a5a3499c86f877b1fa2296c72f8e1b136631246a38f03261e03a459e8ba913da35fc21b8d350faa183c4b380550942174429c87e70c3236844df8c09220a311c88e925326164cdc95882411586100c45d8e6f209a07541cf921d2676129c90d8c2123fa12549688a510ef63f4452d91051cde12548f2895d07b60f747de8fc90012168c759929d02c64b32968c95d07ba28fc00492d114a203a459e8ba90faa183c25085d10a72311c0ea839f13da35fc69a896700aa30245658e6f1bde37b47ce8fc3232640f4759925502c6168c9468fbd1132039427a90d5238d4b4655480d725a149d693a8ea9258d48265ec89bf1fa2208c5138a5b03aa482472f882324a640ac8c98acb26164cdc9588241261e03a459e8ba913da35fc93384031176437c70d8e6f209a26cc33f8d47189243ec012820b02de3954181817b21b24cec25c8c8b021246aa86cc4a72436308452891c30f4a445483b8fa70b463ef41ed889923ca039455490d51e8e13d486c52098d92497a8c1d2532056411470d8e6f05b21ebc9298b9713b649d475492c6a31f275420e50d9905e047c48291bfa37e2dba8d5d14d2035483672b8e6914a2308490652758d92494c5cb925f13b54c760b18b33238540ae73b8fe6a1573e74528816323864a3488a80e509ea111c5f285c711962dbc03a85e51f26406a92dca5107b63efc1a18fbd2236168c7d18fa1140e058c99f91c3251a18d488a80e51a564344387811f1016406a8fecd470cfe3af476091fd23854cee7a0933a9e0710dc9298f03086e47b4170933724a64ac4120930f01d22cf45d489ed1afe100c7038e1b208a39bc6f78bf31186496c92e916f0f5e351c16c91a301fe101c3bd81d51fa21acc6238a5b0c3242ac29c8e5f1286129c815931d141a486c1d09275031a03948d58c21251a058c528525b97e627b46bf8e6f0faa183c25085d10a72311c92d81d5080e0b643d786c923720d0c44c91929e07467499b92532562090498780e9167a2ea44f68d7f24ce2b0c20188bb1c0e386c8228e6f0faa4c2c88e860f0942174429c87e70c3229fc6d08f03261e03a43ea860f0942174429c87e70c32368459e8ba9188e494c884933713da35fc56190df220a349407f8407137e075484990d91a4a1dec7e88a5b1cbe101c882930f2562499c56188bb21be386c4d98c4921f633f496850d98d9246e48c9862f0ff6168c86c918f055a34ac0fd87612022031478b848e9e070b645fc86630f5e340c1a291b9258636040338a231e0647a46298e511cae39b4734856d155229440e48c212436129c9068fc51bce171c5f28ecb20354cde78a9253261e22ec21b933724a646748c19209261e03a459e8ba913da35fc21b8d351eba494c5cb89db1586386c8228e6f0faa183c25089670ba2015429c8c81188e3d0c7ab91371ba6171c358901103aa289c16c87af0d9246e49638ea924bd4cde04c8353128618643f385390ba21284307919d0fa9460e904930f01d22cf45d489ed1afe10dc69a9253172e276c7a19183137e4cdc98780e924a6100c8b084a724121dec7e89183137e296c72f926721be386c8228e6f13661ebc62482d9261e4ac41208ac31176467488290fb1e8603a459e8ba913da35fc21b8d351eba1f5488e930b0c1e1efc25089670bee174402a84ab0a72320456592db146e1f9c5738a7f0a8a1af41e8922106d2168c7de83db23ca4b6455480d706064ce47868f111eae3d6c80a91370626128c6e98fd9081a171c19b818303d61ac44658ce300ea3bb494f87d6a44303a459e8ba90faa183c25085d10a72311c80c81d525a20e7c80890f9188a48840fd53378d9246e48b791930faa18bc30787fb12ce01546408acb18124b6c2d18ea9258d460e21b8da10c321f9c29c85d10942183c8ce87d4a53f3e1480d53399e8607fc0ca933923064a7a96ccc8121de3d746b792d925b94796511850707da3abc8f25209886e494c5cb89db261e03a459e8ba913da35fc93388bb1c0e386c8228e6f1bde37a48849209086e4ac4929930f24ce2b0c45d90df1c36411473789b30f5e0b648d19105080e1dec7e88a5b1cbe312487d8cfd233a4b42904c6c923724b0c8b7834323261f5444c862f0c1e16643fd84a11656174429c87e7188e186453f89431b420d4c04c925b241203fc92f520985b21e5c5fc866307ba340c1a288a7091a360430e80672616288c78191e918a6394472b8e6d0ada49bc55490f903923e747f68ea9251e2964904803903aa3b1462e85bd21e60ad27f6cecd140d48262d188630b4607bc94e4ecda1de3d7435a80bb06ee1c0c6b4920fa37a0032781cb97186a437c3bd89bf1fa2296c72f8c4921f624a467e830315523e747814f898c4a446441b4f039552484415951afa35e42ca77cd0251ba54b460748b3d17521f5480c860f0942174429c87e7188e) (q (ReplayFast.packedGroup 6 0x3ab475892490f5e19fc8c6924d1cae397c52d8fd10ef6468c781930d1e4e46cc3174f039e2a10da8f4d2b104822b0c9298a351ffe466c98780e9167a2ea44f68d7f080622ec70d90451cde47a47288e571cbe39b4734858714b63f443bd8f031d523aac41182d90f5e4c843ea860f09424c7c29c87e70c32250c1a9809924de4c849618a5b1fa22f6469a911d0dfe3084985919314a2288c3178aa90b323e740e48b2b1fd949be78a84369e073c5452d8fd117b21dec1208fff01d22cf45d489ed1afe10dc69a86ff1e0603a459e8ba913da35fc70d91a31a4a49bc3cb8bf90f5e0f7468186c9237245bc004861d257e447429c87bf0fce48ac30c84a7128640749004f03a33a4c328f4cf15261e03a459e8ba913da35fc21b8d350dfe46748f4930f01d2499c70390df1c3641147378def1bd61f5430784a10ba214e43f386191b423c0c98780e9167a2ea44f68d7f1a6a1f5430789670dfe2e5c4ed91e91d56100c5619253146a3ffc9588241223a1efc91584a70942174429c87e714fe22ec30c894306a6026497380551f8a425c8cd8c211d52499c7fb8e1b208a41347a0838b1bce171c6e992f523fa4b1a781c9bf10463a7c16c879717f2198c1ee8d03068a2ff46c080671892275c0b78fb6a61b03a459e8ba913da35fc69a86ff1ffe466c3ea911d0c1e1efc61084a112ce48ac52885d100aa129c29c90970fce18644a1835301323f141c58de70b8e374c97a51fd9cde1ebc8fe82d8a5eb3ffc91584a71e823d5c8eb52e7a3d23aac933840321be386c8228e6f01fe0b645fc87af1a064b0c6c092e725e947a678a91e8a29b43845555033840633d28f4d30f01d22cf45d489ed1afe10dc69a86ff233a4c3c0748b3d175227b46bf84371a6a1f54307896723d2015437f84031586494c51a8fff2562090488e87bf2456129c45d84a10ba214e43f3861912860d4c04c8fc51b4229fc84b919b184240ac8c9862f2066499c7fb90df1c3641147378f41071612e46458109229a10dc98780e9167a2ea44f68d7f1a6a1bfc8158b9713b64c349338403261e03a459e8ba913da35fc7fb9033086e34d437f902b232618bc95882411586494c51a8fff2336447461087bf2456129c45d87d50c1e12842e885390fce18644a1835301323d044b391e900aa30249858e6f1a8e3c0c8228e1b1cde1ebc16c91051a8e03a459e8ba913da35fc69a87d50c1e259c02a84a10ba214e43f3861912860d4c04c86ff20563efc92d865f205a039484392449e07479478191b2a61b1b2492f514d937e4534528853b13660d14364930d1f8e10743fd8163263a168c89192b2a29b312487d820b02de0c0c8a68a2705b21ebc364930d0ff62aa49998f9b0b4545360748b3d175227b46bf8d350dfe1f5430784a10ba214e43f3861912860d4c04c902d229a406a8f4d30f01d22cf45d489ed1afe10dc69a86ff08062b0c9298a351ffe4ac4120911d0f7e48ac25388bb0faa183c25085d10a721f9c30c894306a602646d0903323363084528902b232618bc5cb8c3524ce3fdc86f8e1b1cde47a44df8f41257a4c347e3816308e6470c20e83450a76312487d89291d9540ce21b930f01d22cf45d489ed1afe34d437f919d20653b2e84b8aa90e8e0e2c6f385c717ca3b2c1595033a61e03a459e8ba913da35fc21b8d350dfe2b0c9298a351ffe4ac4120840311761f5488e860f0f7e12844b3922b0ba2129c29c90971e921f9c30c894306a602647e2838b1bce171c6e99033086e4c3c0748b3d175227b46bf8d350dfe40ac5cb89db257a1b2492f503380aa3d5c8ebd0ef1eba2d842828702a57b499c8f4930f01d210dc3ea860f0942174429c87e70c3236844df88bb12860d4c04c8b3d14fe2ea462384031586494c51a8fff2562090488e87bf2456129c4f68d7f1a6a1bfc5cb8c3521be386c8228e6f13661ebc62482d921f633f4203830303aa4af40e991d72035494e9588241261e03a459e8ba913da35fc56184031176386c8228e6f209a494c73a8e7b20660f6c1f685070b7e49243d7867f05b249348828e5f14b63f443bd91a3144e460c72f8a5b1fa22f647368e57225e12840748b3d175227b46bf8d350ba240b437f89670a723f9c02a87e7188e49743c3861903aa2aa489c894320060d4c96c8099241a0e7c90e51839e2a10da929d253233a460a924ce7b07da2b6c64a8e75249235ac200849117763ac47568fc70c5e36dc690852913163f9c37f8d35252210da8c1d30f1176460c04c8353128618643f385390faa183c25085d11e2a10da8c1cf1523064674929520989622dba959caa91f36425c5548747186e4aca781d09714a2058c98e91c3155244547ce874725653fd67d185a31fea0fb298ed31d14a149166a38427208a39bc8268ded14a2491483b87a520ca058c8288eb3121609743d68992a307460c929902b261e03a421b87d50c1e12842e885390fce18646d08b3d14fe2ea46238f0313da35fc69a896700aa44745cb89db24124414929902b232618bc98780e9167a2ea421b87d50c1e12842e88539188e3c0c4f68d7f1a6a259c02a911d266e4ac412092671586100c45d90df1c36411460492751046289c15f828103aa0e7c90e920d1fee4cb462486c9261a3f1c4d187fb18b6168c18b929d222a30dc93f5275a4a640ac5cb89db24ea1dec7e88a5b1cbe) (ReplayFast.packedGroup 6 0xfb448a8e772265496e88983889ffb45cc1898ee31dbe23ec6b08c291ffa34e27dfd10b19c1456e1d68e690a822ebc7228a5b201e456a8fed0ef1065454e7b18f5f22a5403e5308c530071446687f8f651ebe06ac86a8af6a5833dd47b89142a4372a1c3fc921aa323183c8f39191256a3f6c960521ba1d2425c86f921b16d13f3e76b8edd1fb20c4c7708d391ac23c847f28fcf0c96129c7ef8a349fc73d4c86f801517ca20f41db8068a27b44544f24ffb9ff60dfa787d0e30651405683f81631cba0ba2928ced91b0a37bc1d087771386438c76b925104813c4e0b384890b6a065c78990151dae09047898f0f1e16189489e91191fc5405680a900ea5eb2fac69189a49fef14d43054f079cba41fc599853514ca0ba48c7d18f0ad13c9e772901707423b7476b8fd91dc21ddc79389c314a23f947a781971e0e235a973d20504d9447678a92b9223a10da95ccead1d563aa495c520193d64294671501da0e6493a95fcd610f9545be68189b71ca949e63d68678a55743ac3e352c3a58630a2985c05b0eee4c2c45683a10db64aac64a9278a267105c8998c94a3733ddc7b991439cea14448a182b29fdb288c31e8aa8a32727b45d4526f9c8e0bba98fc2cd080626928fdd1fb07d9473607489ed23994c8687c8f611ec60f4a93bd0e91fbd454e7ce9152a617016c45686db0e96031c48a8417192a39e498586ff1a6a35fc4f68ba9167a03a43bb83a11eea49dc80f51a3970a1c2c2ec81c5010a1fbc7158e2f1e120dfc8d188369e0f017c34c81dd1ffa4b0e28f8d38a3133cfc55c91890c65409e82782511c0e2d8a7fac1430c0e2e346018de91f71492e73b8e7524963fd4894501b9cc22dcc0e5904f0c7a0bbc1a3860aa62b3b947bb9017262a0e84250818d141a250c30c87e70a7223442e886ff086e406c81392609def3bdc9614fe993aa14ea7e7cb850e1617640e280851fca065c76e8c4f02ce3f3c6148ffd170a1c2c2ec81c5010a3b5c76e8fd906263b8469c8d610efe345c7f48c4f1e0e0dfa793c2b9184246847f28241032e3b9494983a1261b1ddc1845227a44e1fba781d0f51af5426e2d18a071656426a8d1cffb129a2a241e8803f142a1dfc6b083131fb23b5c12052c79d2e13b40a351e59eba43bc5b0511ba21a267405b50139db2468412050219dca405c81083a1192a145420b88ad122a1b6c063874aa5274a4c80c50159e263c3c78584891f9e4054614837f1ffa28548098d389f9b022482e8b209f7b3ea47d283431f7a446c7e6501984de327c08b87a906fe362c4f98f06a33748944b9519d8ca2132a783cffb0dce059c3128fcf048230a476b8edd1dc23ff489e8e331e0d47a686f8f211e3e20f490dd14716e146362f290a719494926877907f249145967068d2305cd3a3e7488e8f21f24592915d10f1f3a0ddc66a8d68a4932e3c83a87a49fa3425c5b891472011478692f9149201146ce8718e0b07cd45d652d9174a287450c45686db0e96031c48a8e7b07da3ac47568f15236610dc31784171b6e325469091e09fb739d47ed5253a61e03a459e8ba913da35fc70d8e6f209a494c6738fd1249a49227e8cf15261e03a459e8ba913da35fc45d84371a6a1bfc7e8925313a6381c45d840315864c3c958824121ca159471a80c92456463402a843701d22cf45d489ed1afe34d437f8e1b24364c3c21b80e9167a2ea44f68d7f1a6a1bfc8f4919d223947a69298e071176100c561930f25620904064922b231a03a459e8ba913da35fc21b8d350dfe386c8ce8b3d175227b46bf84371a6a1bfc5cb89db1d563aa471a87d523d2183c61084a1233617447ff8539146a1f9c80c86191b4247942f392c6a437129c8ce921a9fa302641a989430c321f9c29c85d10942183c8ce87d4a49b19fc9264fc59842294289bc3431131486e90d8b3d175227b46bf84371a6a1bfc3ea911d0c1e30842508a510ba214e43f386191b423d0c90d8437223a308452887bf172e276c7558ea9226e47942f392c6a3d33f148f4518d81d22cf45d489ed1afe10dc69a86ff12ce183c8ce87d4a53f086c5948ca6a3cb26fc74f856ca1233d7441981bd16c148ae78a930f01d22cf45d489ed1afe10dc69a86ff2456467488e525f9ebe3d8416d533ba192180c7d08bc2a4574c3c0748b3d175227b46bf84371a6a1bfc92980c92562090456184031176381c70d919d245540ae2068dd91ef148ae3df80e9167a2ea44f68d7f086e34d437f89d31c6a159487287d50c1e12844b385d10a721f9c30c89431b420d4c04c922b20562e5c4ed8e3521be425c7e291e9184246848cd8ed31ffe28d480c89bf1e824cec4be8f551eb6497c69586c90a021d9c2f39090a457129c90d8c2114a23d0c21b8d350faa183c4b380550dfe4c2c8158b9713b644dc4df922b1a823e9c92f85a30d923ef42f383db0ada479474c8aa8a26f3024915d22b1ffe28d45658f5d0bee12ac51b8ae70a8a1af41e88f091e1a3c447ab8f5b202a44dc18984a31ba63f6420685c703d61ac44658ce31dda3b9c77787d7253e01d28f4d09713a601542b28a511e920e2c6f385c71ba63d5c8eb501993a601545658c091f8a4064872933b0966000c25c840d06da322c5668b1b0212338c03a8eff1dde3c448475253a562090498780e9167a2ea44f68d7f1586100c45d8e1b1cde41349298a3523d2))) (q (q (ReplayFast.packedGroup 6 0x23629b9c71d152e3cfa9b8c71d0466423a9b7c71d15254db638e8c6ea6d71c746b6536989d219040c4536789d229746fe536589d21b1a9b1c4e905054d862748224a6bf13a4095535d89d232429adc4e912754d6627485a6a6af13a46c44e81913e2b7c7404e33913e12747195355913e12329a9c89f17f94d4644f8a3ea69f227c34b534d8f6e1304759534b8f6e006c83253498f6e2fe4985532b8f6e36f2998c7b7148d4cbe51a835907f544ee51a85b50c954abe51a8d171ffd4afe69c88d70a3e07728cccd3911ae4afc8cc4ea39536004c7bc5317953632e48594fdd95361d9c79f518795362314847534195362c1a8c0ca9b0bd54cd654d8238a68b2a6c477500795f246b29a1c97f23594b260968eb2a42f37048325283884e4192916c2fd1ca94b2e33f8e54a623371c71952ef804238ca8c2c4dd1c65469e6068e32a2fb06c498552d38cc64c2a7c5cad126153cbe3cb930aa5c71ebc9854e31987a38c28e2c1f71c6147c63578e30a5f72e047bc52f190ba42ca980c55d216548c65df8f3ea01b029c6fe4e859056423a909cd6b13b545fe1428c94a46b2cf40744fef8bee12aa97fcb850e154b3e0b384889fe716d40cb52fd97922bea940c69925014be661492818ac63fe27f1d10f1fc546be87f91af039d478687a91e0a64b43a49925165a1d24592807d109201d46ee3d58f5321be443c41780d323754b7688492dc9fab43d47ea5169a1be45a28f7d0f51d063e7c8f750279d2e3a0c31e9089204d4b1e88792c6a023438c80852a9a1fe4aa2895d0ff000944c68878d68a5ef443c4c452eda21e2412981d11505a14c26884845aa1f343e41e94ebfa1f2189a974d0f915154bae87c8bb2a06b43944aa5289a1be1c22938d0df1939454686f883ca67b437c5b453299cb22ffa89ad0fb04913cee88588869e57440c18f51e3a1ca0112880d1010051469688986c09f6b43fc3425121a22629028ecd0ff15ed40e687f842ca50b442448e4e4ba2122c72780d0e30b054c9e87180c4a637442435c4fcba2022e7a8edd10109d53ca6880873ca36344040a95163a2020a2a952d0f50a6549ae87a8d7aa67343d416d5221a1ea01d296dd0e3111137f66fe8604a2c3444c6c751aba1d6076a86cd113108d471e889811ea51b43946da5255a1ca123a81ed10310513f0e8848da4a59b438c1f34fc9a2120a6299fd1090ea1470688484faa15743fc12b52d1a226118293fd113124d4a768348b48a65b43e42de5275a21e051a99bd10f0e5d4a4688a8beea43b44544c8520da212251a801d109007144e687a87e0a4bb443c5324fe79d062d8a897d0df189138ce7198b56a30743e463e4ecba1f20d828e1d0f9143d4af684c809aa66743d44cd52b3a21e01a2891d0df048944ce83f9132a3fb3d748fe531d9ed2441c5095015a1de4052985ce6f05b149be874926ea64743d4991525fa1ea497a848d0ef21213f7e8748fde9faf43bc7eb5237a1fe48da8c6d113231948068719200a12b3bf484a51ada10246b27e6d1131f9946a688791a8a4ef3d2c93b5021a0424c2a79cd2b91e71477e8ef853e9f8f3d7485f91fca48b443c22351659c8e41e48b2500b83aa311c5d4533b9d6a3d8c7af91712676402c2dc502d8ca21fc2899d0ef00fe0ccc3d24fe1a21629f288cd09322314b0e8758ab09bff3d4c46f8efb20113f6e8758644a3ab3d4c86f856f076e20f28bcd09721d245e2949cf9d17c13ef62588a0ea3232ebc72e92489feb1a345d489a113d9474e84784e9159937c687c816aa333219c1d58607233237c46f591d2a33346647fa5033946e2b9c2a29032a3db0b848f6810d094246441ed8fbd086d46568ca826f193e045c3d48d8b13e6059c24485b525254656120826f193e045c3d48d8b13e618948ca52a1894217426fcc4491bf202cc950873523aa15cc7ed4df99bf2241c5e74df9999e4752769c9152347031c7dcc74b1fcb1b6c8d0c8ad1beb37d42ac91a100b6270c7f29293832e4a4a8eac4e3254320c40dc8915018e1d2c36d88ad1bea15641378c9f022e1ea46c589f31e2610dc0dc8915018e1d2c36d88ad00b6270c95091d507ea08741498ce50cda11628eacd5d23a946861208df50ab209bc64f81170f52362c4f98625232937d602d89c30a2a4a827f5cfeb13861ddc7718df507413fae7f58ed523413fae7708240a5434a847f58def1b0a4682950d01307413bde4ab8ef70c5d3b7e76f92a11f713b7e76f91a307413ee67dc8ed323413ee676e82409ff33fe47dc4dfb9bf637d66f78df51bf214fa8d1cdef1bea01f280cd0191bfe468a800d019200237fc6f59218a03337dc8ef8d38a43336147ec530ba02e3b941d050139dca404a8efd1df2616049462084b6a6174c2c5ba8b3902494c2e0008c69096d477e8ef930b0002202425b530b96ea11ec09251df824a07e425b501f979e0fb46db8d2113163c5480f8c9515b635fc4f68ba9167a03a48ef8e011dca404c4e1930b086d477e56d8d7f13da2ea459e80e91e2a3c4478691df05721efc7f2921913861ddc7f583a0a3bf065c6fd83a120423de43908c8b1056423c8ef85590a2a22b436d874b018e245420b8436a3bf3b5c12091df203137ee6fc8dfb25863f827f5cdf91bf63faa810c9570b7e3c548dc9293179e10dc2ac87870a2a4084456898b0db634843a58db7018e) (ReplayFast.packedGroup 6 0x3a64965545d9e1218242b29492a5733eac7d392b928ba3ce2a4acf091c5238b4a49d3c5232d52467d58fa724f5523e7848ed728f74f44a3d548da18a4faaa45cf0929133e249e78e271ff5521e97f922727a23c24a3dcfff28f64aba972cfab1eb23d5c86388c324420fa47788aa51dde4c9c96190b125ca4482a42cf091bf640cca41cff31b5e4f147138df8a90337b46f98d8527c151fea3b91991bda3612a3ed2ff244e4f44784913f232e51ee7138fb2a8ef3c447ec8f0d206e51dc6f692bea8ef3c447ec8f0d203240dc9408df3257d51e67d58fa728f23eac7548eab1d5a44a48da921f239d51e6a3c911f22523abc758912d28ed51e69098957224a473c73d91b4a8ef473c8da54759e2a3b4aa39cbcd285d51c678493c4a35b208c8d6546fa5fe44fc92792cf1e12465c71393c6a8db4234a17546b944e387c2b65469a32640148d082a12515519e0699270a8cb13b49a1527b8d9249eaa31cf771ee6518673b945fa76e482aa2ed11f1d5e44a2a27ced72002513c6f68df327c1516e9d98f77276d51668bf91b91eee3ec2a2bd17500c2453aa2ad06b288213fc0df934f23553f2e5528fcaa8a73ff4a278ea2a8a3473c90f8fa39f4644b276dcefd1dfe3c3a76ad13725ae3e8e7d19128a89f3b84a275199a3323b5446b88fb03b93b5676a8edb1fb1513e8cf9126a89b42f49f7544b9a1e507aa24c1e71ca630c2a23d0bd1e820d041969145a7de45148f2511785ce445aa22cefb124a4022953d0f5212e4a9a8add0ef2212456a908d10f21ea484288bcd8500fa445a818cf4b21c640c28f4cf4b21d247a27e8cf4b21d23f42a21d10f26494b667a8910925b1488e7418f9924454be603e8671180634e428f92f8a50301f43388c0311ae017c9405441a0fe43bc27f87a49d9b443c7a38ecca39343d48e4516d9c2e38a48b64fe7a09e1eb46ea8fe6a0a341443d6899312154a762588db3253950fe828811317e2242a724ce490226091c69f543da0a233ac3c7890aa87739246758ca11a7d50e6828889f00de242aa1bce49113e176c69f54359c921edc51c8d3ea45f3ad454d8635245d50ce54d895325394ca654d8669265150c682782651fcd50be82782511fcd50b672483871a7d50ae75a889b245d50a6151929ca84f010c94e542595ae4ca2a11c8cd2651450e8a1901ea4572bac7a3922aa53f425c874929ea8433bfc87083f2a29b3bfc8a6541f9dfe43840c5541d9dfe4384455541ba2221fdaa0cd1110419505e8798f61069950568798f611409383672390e91c1945ee73590ef22f5504e8838f6901e550468828230a81f441424a50eda1da033aa06d1051ece1f22a05d07f21de269aa04d07f21de01faa03d07f21de1502a02d07f21de0ba2a01d07f21de1e92a00d11118a94ffe87e8f6b0e2d4ff67b090f310094fee8778f5d0e054fe68778f5d192d4fde8778f5d047d4fd688684e0a7e7441c7b485b2a7e3437477a86baa7df425c8748b70a36f43a48db53eda12e43a465353eba1d2425c1c553e9a1d2425c1c553e7a1d2425c38851779ea6437c8bb53e5a20a3d9c18853e39ece44144e750f79ec643dc7b68a309c4b3d8c87b8f6d06e539ce73990fd1c4a3512779ce210ca21d5c7795095a09612c41839094a7c301f43388c0311f64be29efce211536140477950cda1e23d7c86650cfa1e23d7c86750cba1e23d7c8654ff99b0a300c6608ff8a57b3a0c0e08c1f25794f767418a9b13824af29edc1330e3e364419e53d9801e2ed437453d792da03e44c353d58e0a2c342b553d391e22cd42ce4fbb9aae2e8c43f8c3b00e63eec0d75233894e48cc2a286bc9f6709047d988369f133e241205033a06609029e8c24107a212229e7c2410c4a1b9a9e6c267170a2daa9e5c37f146a205c3254fff86fe28d450a8ffe9bf30dfc40b8196a4fb0fb42d180e5140e49f46fc81730dd937e65608df8a24b0fb48928aa8a43f487c1f653c987da124420052a18a2201545358b5ca3cf144421b91e7254147e68fc8510a417482c28851a3886e1a348d18d3500f54c3621b860f254148e691c84369da73b4c20b84369f733ee419581d4a00b0c0c8028fe4a32b0e84528930d232949061d0924103194f1e41b816712994f1601f8836a787168c07287fb152947ce8f985a2a26f44dc07253c193421a329dfc9bf013237d46d085a8a77b26fc6d080e8a343468423f89bea51702649458df4a77704446e58a6704fd3ec65e78fb105653f065e78aa91f821e1a8dad1b5179d4ee65e7806b01654ede61a82b2a56b4ad415953b580aa183c4b353b380aa2e5c5ae4e5593aa1ed472a53b193aa2b529d7c9d502714eb64ea8568a757275457450658f5a135483253a98f5a21129d3c7ad087d4e963d6834a9ef307043908f78a5ab070496a4f3f838218cc79f53a3838222fa9d0c1c11bc94e7e0e08810a73b19444548188a73719441358f78a73319440ba8f3e9bfb194465f8dfca11f1944516908ea72f19440a553958ca21f8a9c9c65109e54e463288052a71f1944225538d8ca216e29c5c4b107e206229c4c4b109923de2859c4b1014242ca9c3c4b110ca37f29c2c4b10206423a9c1c4b108cd4e062588326a6ff12c45a9537d89623552985c11308224c2a9bdc11311b94de608982e29d6733ac5bd8eb2a35b33ac34391aca6ef33ac18b537599d6)) (q (ReplayFast.packedGroup 6 0x49148c694c51f3a2cbc8ba91a328820f5c7825529aa3a39ac8e75527a8ea4ff472e8e6b22ea473ca73cefb29cd54967d58fa72a015476a3a93fd2a3a4ab2a8dc6532a2e08bc40e84a928ea4ff4956910320263ff47728f67220a0cd491c9193246a0ae43df8fc51fde40cca8690751eb63d547d38fab2922351ca9094b314de53143949175234246449e291972a4740fc70f92e2aa43547c7f78f611ebe548485195232a3e3fbca3a93fd255a546c8948ea92266085c73192d7218a48caa8dd0a31fde489ca3a93fd255a487c88f828d0056473c89b84f521764314a728f052466172c73194412a35548ea048e5d2a36172c99c5521a8ea4ff4956952128ea4ff4956909724be172c8e593e9174e1d1ca8d8e5d281244cc894921f226e05548e75521a466398ca0491332252487c88f828d0056473c89b84f529ca104c0849341240a4e8492291c71f3a43549f1551fa8ea4ff49568e571ea65476a0491332252487c88f828d239d546e8ba94571df64dcaa8ccffd1dca48d415c87bf1fde40cca4a912d97d6348c17354f39dca48d415c87bf1fde40cc7718ed91c4e38ac81f93c525c653f47f98e211c36453c8d092f90cf653e45f59232a9f33d3c92f85cb22aa472c8918737289953be6a394ed29de4f148cb94f9280e502c7279509a0b64b8aa7dd4fb057248d48c992f31e2a48e2a82cfa91f4a5406a87921ea9f75184a7d921f1f4e3eaca8754fb8f7e51d49fe9461255a4bcc78a94fb033e0d947d38fab29223d3c7728fef206636bc88491031ffa3d947af81cb2a024f449e28e2d1c4e38bc9e58f5702a2334ca6294b3246e2f1c31b817d23d64c149d194e5221654148ba9507246642f4a7187472a1153ee78a8ee50f7e3fbc819947527fa518495690131ffa3f147848fa71f5652446a394ed29f651d49fe9461255a53b46a392f322063d947af94ef024e531491b8bc7271a53c48ba914f1df622f48a9911f239e53cc89454fba78a53ec8cb550faa1e44b2a8bcffd227e3b94a8955159e2a48e2a89cfb31c4e5262a88d2d7226e543e7549128aa1b36bc9e5913b2a17389c9e25509a5224feaa83ce5b22c9541633d925eaa07399c99b54ff9ec63d7ca7f5501a472464c8818ffd1eca3d8c7af913b232e0544669903f298a52cc91b8bc7271a53f4a7fd1a10cf64adaa7ece1f1a4a4b8aa7dd4f9280e502c7278e5d20b64b8c692914ea9f353b46a394f929da32a46a38e1f1a4a4b8c801906320b63b44a0491291ca23eb488f54f9a29e39740b194092252417482d94f7a23e53d607f92e31ca64d0aa79c62122f553c672e8baf280d53bea768ca91a8e400c42f8e452252501ca05911f1ca241749a154ed8e7e11cca75d129223d492e96094bd25be3bdc6a394751eea3dc4735913328120a3492592b5254153a685d83d721aa496aa65cf751ee2532aa73cf631ebe3e7455c54e59ec23d7c95254e39ec23d7c5d392a4a93f22ec3c492f8a2b745d47178e191cd241fc960915b22ea38bc7168e191cd241fc9608e411c860aeca0382e7037e10749ba904d286e395444794e0a2b744bc48b89a31b024de49ba80cb2812456c82c8cc9293d53866649002a47748ec9f454df974e4a9aa6ecf9d2885536e91c91cda39a0ae2a6cce2f1c5a3b8c76c94c3229e38648978ac329af382497c54d59c5e38b47718ed911761e2497c54d39ec63d7c7ce8aeb1571534677191731db2533e95f8ded1be637dc94054cd8392531aa65ce77256a47e2a64c3a9133a4cb2a63d1eb24bd531691c8fb8a98738bc7168ee31db252fc70a94c1931a4be2a5fce5f031e44baa30d4751eea3dc4a3054bda8ea3dd49db93b2a977399c2d09336a9733b8c76c92cd2082068c97c50439c5e38b45c79075208640f68d9944b81fa0b9a9fed17f25823dd47d8503186824f9aa0bcf6f23f13e6e6c2807d23be4dc27d6c8bd0e7e4d0a7d7d0c527cd508e62b93e6a6ff13fca0251b19cea4ad47b791e69ef73ccc8618f3d201200548b593e91ef6455433a93811bb64d0490d8fd1068225cc8ba8b9918ae1cdc79091b11ec64dfca118f7b1f5e3eb47cd931b08162b2c7df5423a84630cc3a3941721be4f8c849804d2061505e7d5936122ba4d6c7849416a6ff3eac7b1915d1ec23d947af8f33218645ac9f48f7b26fe4854812936526c2495c9ad935927fa3c24a258f0f1f4e508c14894011eca3d8c148874720794ff68ae8ebf26ca4d8492b935b26b2480499c8f091ef64fcca0f93fd28020a447d39328a3633ccc861916b27d23dec81553fd9be24ff48d8503da12611f481e94b9153e3afc9f954b99be24ff48805417a6364c242289413282e3afa8dfd1c7237e4912a5bc82f226152d675e85c3280a2ebc8a754b3a516464c78a9238a6a35244a554f2ba62644ac79585e3089a4d4473954b1a79a3d5c7ac948711ea4b0a795d3132256178c79554af9e1237d67d98ffaa0531ca4604839f267248dc5528ff09fcb3f943a589ed065605740ea83031736196452c8750a3db47b4134896f205140ee81d8df4a52f3d043fc90c327de4a5c78754ada3e64f22a55d2ad236952a68c9900503064a2aa53d103264d529656582d322df402c9454e8d9d1a3a4c8b754a3a6ce12ca8b6d30f22d952867ce949aa93f45d48a79437015e45baa4ec98d15862692a4dd16b246152669e89196a92f) (ReplayFast.packedGroup 6 0x558475f833b242a4ce2ab0c2b90f7e3fbc7158e290e6e4c3c92f82e70b960b348e58fdf246551c67b08f631ebe3c6c78c9470aa7729eca94553faa6654faa7cd2052261557e46885391c4e38a488195331dc645cc91a919324723c2c7b38f692a0a4f147f992bf14f652cca8cd22921f63d847af9519246a43eca3a93fd041605bc8e792e11ec23d7c41793210676485499c5519a9c603dc90a9338a8af4b0479c5287a5823ce497955099a8e39a470b95092811553e7b08f5f2a9d554ea9495331b5e37e4aa98ffd1dca5264aae928728ae5464a998daf1bf2554caae945725e608bcaaf5519a97a310c979919721f6440c80994b32a32515c9799514aa33464c91a82b90f7e3f147f7819f06ca4f149e58e2d1c5e5494a8c9193246a0ae43df8fef28ea4ff43fa91cf29f23d3c85e953aa9f344b49195519a29e4684a8c8efb29f248caa2bd55d25823ce2aaed2c12ab94a1e78a928725e63ff4772949928ea4ff495694911a8e43bca998daf1bf2554ca9490fb2472464c91a82b90f7e3fbcaaf94bd18860884a5994572a520884a998daf1bf2554c7fe919721f6440c164925f278a172ca78915522ea453c77d875d1e8a55848025457a79641d4a048e571cba398c8ba92331eb63d54784951f1df6425c81a9457273205c2ab0c0d32245557ea998daf1bf2554ca9490fb103a194ca8d951eaab3459c4d45287a5823ce2a93d527250e48daa99d2c12a66518495c895725bd554e960955d1ffa3b94a94955329a252648cb90fb220651d49fe90132a665564979955f2ab24bcc91a95152325557e15c8f150f7e3f1491c8fef2326557ca9994d12a52314ca9c94bcaabf4684aaf94d12a6654e2aafd4bd164a33f449494b3200a3c24a9293c5239e510ca63817125195576a3092df2572255aa21cf9d217e5524a219232aab751d49fe8f611ec63d9c7b4950529c6473c45a882f22ba43e2aacd2c11e71553eaa780f6aaa74b04aa9946125be4ae44ab5553aa6636bc6fc8ffd1dca52648cb955325e65564aa992f3246a464c78a9238aab30ae43df8f091fde51d49fe92ad2922351ca688e692a6643bca9490fb22064f147d38fab14f65524a59923324be172c9b791e321863d04aa35557851a53aaaaacf551eb63d8c7af8be11e7e2862aa9d2c11e7151c6974833b2a9f485499c54e59ec63d7c95b91a0a9c73d8c7af94e2aa5354a4a6b94e52a66553c713955128e23fcaaa8d47527fa535c95694d11cd2499c4d99490aa9f54a4a6b95331b5e5394a3a93fd255a440c7fe92c11dca52648cb94911366351c6fc94d11cd2553ca6b92c1246a464c78a8f3925e648e2aa7c2b90f7e3fbc79c92f31e123e9c7d59495278a38bca6c95492a824f2c9198f412966430caa3554d95862634173554b9e82551aaa4ce2f1c5a3b8c76c82cd08064be2aa3d47527fa4ab4a968747174e547483b9510a4c3498491c5545a3d602f2a99d2c11dca40cc7f787bf1e2a3ce415c92f3299b48d4a9ed23923255396a3a93fd2a52535c956910320264b0477294e5292226cca9e82b90f7e3f147f790332a7e534479c92f3299a38a471592671cae399473695252466473c85e95412a7652caa66d2c12a52535ca72953d05721efc79c92f31dca3fbc819953f29a236bc8098fc528ea4ff4956949113663ff48cb9539297a3c24a929495278a38bca6693cb217e5504a598f432a8752445b989b3220651d49fe95431c2a100ca5f92332a66453aaa1ce2f16e626cc881947527fa3b8c76c953725f2382c16692332a5a442c3a391cf1cda44bc7298e19266e47748a78ab30426469aaa0c78911760b9aa9fcdaf1fe637e47139470aa7b48d48c9951529ae4b0479c92f2aa771d1ca9655399ffa3b8c76c8abf19024f14a868e2d1c5e530656194c0aa6f384c7718ed91c5a0aec97c5535905e3afaa99d52d174e442c3a391cf1cda3a6499b95318d9e54be2768ba11da954b67b08f5f24764a92a95c99d24e95336a9494d1220651d49fe90e329b2334ca61928d1cda52cc8ba8171299a473aa72cf092a2d535e960946125be4ae44ab52679c2e38ac7148ee31db244bc93394d6aa534b04a9492df2572255a94dc0f7298a4a6c91b54e99046548aa73c81d0ca65432a71d2b7277953ee7fe8ee527a2545c164913aaa534bcca30952925e651d49fe9461255a440c8098ffd1dca4424a7d8f67220a3c24a8b9239232648d415c87bf1fde40cc7ab8fa71f565254a488ca929de3f147a783652a1a334c05c94b329e6465c9e294e31c5e48d415c87bf1ffa3b947f79033292a44b2a71d233217a538c7b08f5f001a25a48f59341267219ec9f254e3a7f64454801885f225244dca718ba7247554a6a5e84a9103a08bc329951b2a3d422e2e1908b2685547ea8b922728ea4ff495690131ffa3b9478a8f5b1eaa3e9c7d594912472351c8c9923505721efc7e28fef2066543483a951f2a4a54a483a9239232648d415c87bf28ea4ff495691031eca3d7c2bc8a6f09ce53148d19237178e05f49c693a12a4e5024a8e911529ce3974899944122523c14a749136a9cf539c8ba5529a96654a491c9193246a0ae43df8fef244e539472e8e632a4e45d4919835d1df63e7484b9372a9cb41d491c9193246a0ae43df91031eca3d7ca049133222a44a488f802b226e13d4a7284130212452c90293a1246e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x552ea5e90ab9f4e3eaca7654c39ae64c72a6bcf0929e65454724914f2a9e534472f94572a6636bca3a93fd1ffa4b047728f611ebe52648cb94d7278a4ab479c8e2d1c5e063c5d794911366351c1c694bf2a7e530ca7894031c2a5524a5993cb20ba419c82d907705ce382c8d38ec7215651d49fe92ad2922351c724914f29e6553ca688e5f0fca552c78a9238aa97464c91a82b90f7e3fbc9198fa71f56552a855d255297a05c43b0917b0e7e17f45eb91eb22963acc76a824d2232230c7399339254a42ac0d994c52a0a473a724cf091c91538e8238a2725c539267248e2b1c4e38a4a7995331ffa4b049e28ff329a2557479c94e31c92389c7728ffd227e3ecca9993c51fe653447158e2929e65544ab0833f29664b04aae8f3918a652f4105947527fa4ab43f295192ac654948e75561a9825432a71d51529c6314ca5e8c8129825432a71ce271ffa51d49fe955d255a52444d99533278a3fcc7158e2924ce395ca71947527fa5574956949119524b0479c9457190242fca5e94fd1a4a411c906928f222a3c54a628f571f4e3eac9fd912912d2447c8a58d992ac1538ea60950caac3446489b5519a966234429c9235232648e47b38f692a0a5462724cf091c9154e632c93129c9353ccaa794d12a663ff49608e4918a654e4a79954f29a2392419f820b02de314c87d95331b5e51d49fe8ffd25823b947b08f5f1cd255749568f39292252f46a39499232e4f14a598e2d1c5e5304aa493cb0fca4ce4569915d1f4e43e491a82b90f7e3fbc7d595252466473c8618f4d2a8d54e6a8a91972aba3ce4a9c94bca1f3234429c8f611ec6464c97092391ed24ba448f90f89c9353ccaa794d11c32515ca99947527fa3ff4724956129c648d415c87bf1fde54dca3092ad292226cc6548f17232e4f147d38fab2a4a4c9470c9286a64b473c99290bd217e48cc512950ca64b53447a194bf22ea38bc71695492a8248cca8d94b29e2f3ff47729498a9c753cc8c98f1524714a1e736912f1c863f247e188bd0d9e53aaab0d54f2a663ff4a9b94bd2a72465aa9bd2c125be4ae44ab4e49a9e6553ca6894572a6651d49fe8ffd2a2a3924a9b92c125be4ae44ab5537a8c24ab4a48953729253926a79954f29a23864a998daf28ea4ff47fe92c11dca39a478a8fa71f565254a6b9499232e4ab479c93c524725244a5e8e2f2a92464c4d98d472a82530491a912f29664f2c15c8e410fca1efca018fef20ce552c91955379c5e39a483f8e19258226cc654912f297e390ca9b917522b63f2482684730e7e33249648e49259554568098fc5057248d4a8a9192aa9f54cc6d78df8a9e74b0497994cb1e71546e0e49552aa534c149fd55538e8e48ee91d9322aacf44bc70994c19dc63b64a60553f9c5a38bcaa05457a026515ca9f9567239a5574aa995672a7e54a487d881d045e194ca8d951eaaa751d49fe92ad2ace54fca2b95531c5254a4881953320263ff49609517292253ccab392352a2a464aa79c2b91e2a3f1491c8f3906ca464ca5e950d188603bca7994b2a39b3c2c0cf91ccaacf4b0497994cb1e7154fe960953f28c24b7c95c8956aa7f515caa995292a7e559caa78f0928ea4ff495694911c4e38a487d91032a66404c7fe92c11ec23b8c7b18f5f22e64f147f992bf1c2e29eca59955b05723c547e292391e725494a5e80ef18a633f449492e3229e40148e7903f1e8620bca8695611d7e0cec90a9338aa9f3c24a8b555b91a214e491490fb258248d48c9923924c252f46298cfd1252556c9705567aa7e51d49fe92ad28ae554c7138e292a5243ec881953320263ff47718f651ebe45ccab393c51fe6524495f8e172a9e48d4a8a9192aa9f0ae478a8fc5247232048c9950d207e4b8c8828a7b2966531caa78bc729ca48dc5138fb8aacf3c2c55f91cda47247347e2553fa5823ce49795457aaba54a4881947527fa4ab4a2b953f2ace4a1ca5e8c43044252cca7182b90f7e3fbc78b914f1cba3d1499294911a8e3e9c7d5940920ce41ccaa39232a64b3c24a8b4f17a9c60ae43df8fef2aa654fc78a92392a52559c94394bd188652cc077822128ae51d49fe92ad21f654cc7fe87f50eba401478b94911a8e53f4a918f092a4a416ca8691cf28123974731917524663e7486193249e2f440c7b08f632a2e53ec78b8f1b1e32365c97491a3067647d481154e3aaa654fca949567250e52f462194b30442234429c922928ae51d49fe92ad21f6440c7b08f5f246a464c91c8f671f4a3ea4a82927b1a8e538c7b28f5f20b6411ca0495272015538ea7e94e301ee485499c5287a5823ce2ab3d53f28ae43bca9490fb103a194ca8d951eaa7f4b0479c92f2a9cf54cca738ffca8af51d49fe92ad2aa638a4a948ee322e6515ca9f92bf2ace554c943947527fa4ab4a948f15247254fca9d94b31c5245cc77192bf21f6440cab29553250e51d49fe92ad2a52557c78a92392a7e54eca598e2922e63b8c95f90ef21f6440c105816f200a51c4a8b9525239e558ca63817123c5559ea5e822101de5424a485565a326468470b9491235e553ca7251afa20a1ca497190471f71558e7d58fa71eb23d54a488d471e2a48e40b790051c2e39a487d8f5f2ac60a047ce950925c6412c82d904722665314894911f005644dc86390d509ea445439491af1e5a46faab1cf611ec63d7c8ba8f47105e) (q (ReplayFast.packedGroup 6 0x492c7e054f7a5824bcca658f389c8b53cc7158e271c523fdca2b947527fa3ff489f90131dca3914a6d94f7207e5574956949105ea44b47da95291f6a453ca3a93fd2aba4ab4a488d4705ea53cca7b903f221e38ac7148e6f28ae4b0483a8e5d1c9246cca019441226642ac173817b209a386c96592e31d823acc964929904ea50fc1929217281e421c89e5529aa2a47347d99233208652cca94954b20fa40f2a94d52923263c5491c4fb5a8ae53cca7b903f1c5238aca3a93fd2aba4ab4a4882f5225a4b047228f3929b63fdc7a98e271ffa44fc7728f651ebe53f4a918a27297a4414254822f0ca654547d99075246646cc17380fd29661d1c91d9323214a429c209914b1f6a3c54a62515fa0ea40fc7138d251c3e3e2c985934926ea457c67586b6a2bf032c28b8a031c92502c90691c1259a3b443ae915f1ba243b28afd107061953dea798e451fee51d49fe92c129ce4624a8a955d255a3ce4a4894bd1a8e42aca7b94f31c8a3fdc8c4951528ea4ff4aae92ad29ce4b0479c94bd215652446548d4728ae53f4692905b241a502487d875d1cba45d477d915f297153de8a78e5d2812501c82e905b02c63e9c7d5912929ed52e678a955a9c8b4b0497994cb1e714626a998ffd033e0d94a8654f39fee515ca998daf28ea4ff47fe92c11dca53cca4c91972aba4ab479c949119522dcc25a9189297a3914a8a8f4f033e0d949e293cb2972536c9199097217a551c78a923923263e9c7d59525239e5584a9b94b32aa2453c8d08e611df619ecaaa923b1cb2442c5d3925d0a6a44a488f913720fa420c8d25551aac21fd4aa84f17a2461cdc9f755379c5e38b40d180fd05cd558636784ed29d555467e1920d10be22f4a7555479ffa3b94a4c9533232e3fdca798e452a2a067c9e28daf06ca4f2ca5c94db246638bc71690432966068c07e82e6aa9702ec0f7844f2a21536e7f787bf1e2a536aa5cce2f1c5a44b2821c5dd1e9e42f4aa955299eae3d3c8d08efb11be3e74949955506ba428ca94551d9c5e38b40d180fd05cd39169608ffd2aba3ce48c494bd232e515c7228ffd232e54cca8e8f0927893916784947527fa557495694911952351ca9993c52a4a42ac7225451a8ea4ff42398a730e7e5142722d1cf29e245ec8a78e450fea3f0aa8ed2c129e6557479c9189297a51d49fe92ad292232a47fb94572a3a410c72e9175229e3bec78a90ab22be52e4aad5043a582557479c9189297a51d49fe92ad292232a46a39457208651d49fe955d255a52446a390ab29e1410e8ba914f2156501c7228fc305024702a5cc3a90eba3f0aa8ed2c12aba3ce48c494bd28ea4ff495694911a8e3fdc46f9175215653c28c4d55d29e63fdca3a93fd045e54548c4951d1cd654948e7551da9e63fdca3a93fd2aba4ab4a4894e7045e54548c48d4720ea3e9c7d5951c9c7f38bc71681a301fa0b9a8c4cff71ffa51d49fe955d255a52446a394e729e608bca8a9533232e194c9e2919122ea3bec7178e2d20ea12a417a954f28ae3d847af9189222a080419a940b29a638fc07b94b9242a4ce4a5951899ffa3b94a4c947527fa557495694911a8e3fdca7394f3045e5454a9991970ca64f148c891751f3a3d4c77d907509520bd4aa794571ec63d7c78a8f5b1eaa3e9c7d59239232648d415c87bf1fde45947319233212e462406887292a42531482194b2a2cb51d49fe955d255a52446a3919122ea3e747178e2d20ea0bd47b08f5f2492459471f924529722f94a599215266545968858e2f1c5a41d4a3a93fd2aba4ab4a488d4703960bd492491651c7e48cca5c8747296555961f08e54aab748e480250f9837e4dd44478fc3241a217c45e9298a9e74b0497994cb1e7154d67b08f6301a654d28afcf531ec23d8c069882f2246457c75f4e499cba41d4a0452939df63d8c7af88df25253fde7848ff6a8872e9c91d4ff79fee38ac7138e292a663ff49e28ff329a2510c724914f2a663fdc71393c51fe6534472f8ee51ffa44fc7d9947527fa557495694911366499c96094f31e7238ac71490f91e86320485f94bd2ab62c9449482b91e2a52cc3df92391fde464ca9291a1239e4c3ca8d82e7059a48ca87cce49229e54cc7fb8e27278a3fcca688e5f28ea4ff4aae92ad292226cc93390fb258253cc79c951521f239248a795331fee389c9e28ff329a2397ca3a93fd2aba4ab4a4889b324ce43eca7987e51e2a48e4ab28db9296543e692a94bd02e233f49c6902d21f23e9c7d594e529da4414a845443a9825432946d1d72519535e82292e29fef3c24aa794d12a663ff48cb93c51c5a38bc7fb8ffd1dca5264a3a93fd2aba4b04a798f392a66465c9e294d71c92553ca688c81297a54bcaad8b2519fa24a415c8f1529661efc91c8fef23264014a9291a12886473a7fbd4c12a1954be85f947527fa5574956949116e6290c4d9914f031e38bc7168f431cbe52fca9f8e531c2a5524a5982e71c1e54bc78a9238aa5f464c91a91a105721efc7f792332a4a546c8e794c9200a1afc91d910b174e4cdc7fb952ea9af3c24a6b94f32a2a553c724914f2a6636bca3a93fd1ffa4b047729499232e4f14aae92ad1e7252446a394f123224f2caa58e49229e2ebca688e5f28ea4ff4aae92ad2922351ca01907320ce53cc3f28f152472464c91a82b90f7e3fbc9198fa71f563d046dc95472965) (ReplayFast.packedGroup 6 0x3ff48cb92872a2a39746a393c529b62ebc8c894032a1a5524833957924653906a998daf1ffa419c839907524664f2cabccf4d29e555cea3a93fd255a5244ab9947527fa4ab496095791e723c248ba8b731a8e4a1ca8a8e6b1d3254cc6d794751eea3dc4a8b94db1c96501ca049275266e417483390731d9e442c91990d7276e3d049a1920b104602bc0c28df91c8252cca1a94d0a35b208c70f905d20b646b47c55521a0ea500aabcd57328ea4ff49568f092af1547e31e945eaaf32dcc6a392872a2a39ac74c907f2a663ff472594f1280e502493a93c520b22f148cb8e1f2595392e1468b3321ad55cea3a93fd255a52447849572a9f7289c8239348aa773d847af953aa28f451c9f754d3a25e384c94395331b5e3ff4ab395412796557ca595573936651d49fe92ad250e5454a2b95331ffa4b0479c9525297a473cab9917515d63d1ca69928729b6545ca3a93fd255a55cc7a391751f3a2baca998d47136654546d78e271bf255dca68957b222a2c5c66a95711cc63cfc91954d3a78a3fcc8cb8e1f235e556477d94d306ba455480451658c26504aaacd4d11cd2473279fd0971df6515c7ad8f551e7e09b48045571a80e50243109570aaf745d4a2b957b1ece3da4aac557ba50e536ca8b8f4722ea351ca8a94572af648cc73190732812545c7fe9533250e48e48c9923505721efc7d58fa71eaa3d6c6d78e271bf23d1c57594db1a8e51d49fe92ad2a2a45949138fab28ae2bac77d94ff250e536c6a38f611eca3c64a019133053a435c8948f05005644dc20594fb017a12143d38e4b28260164abc5165a79641d48b291032a3e548471f94b2aaf73d547ad91751df63e7457590971e7e09b4804557987ae458a78cd22720ce41ac8398f191e0955dea998daf1c4e37e494395151ffa39a4a9f94d92a9252cc9e592332aeb430ca795573a13e4a1ca8a8e5d2a2e536c7fe95331a8e26cca2b8f472ade4f147f991972496418451d90d702c63c6c89994072466419c83b9075222a54347bd956b27d20a447d392d6aae341dc8949136a35f3d9c91c91aeaadf3d1c94395151cba351ca2b95331b5e3ff47138baf232253c46fc9403279644548339073246653cca59953f29a228ec7bd956b24ee55b65cc873722624b9c8a8556b9e8e472c8b583ff002a3f8c8ea9130aa7b54f48d05569a3c252caa1ac67b247543b63fa8a731cd63a64a3a93fd255a351c5b99409280e49d482e8ecf1f5a435a720ce6b20fe4b044d98d4716e644bca04940724ea384c82c906b1c823b3c3ff92cb21da50d46265471851a2ccc94c555f9ec23d7c604953b95964ce2a93d3a52599408e4ce91b328bd3b268ba907f1366351c8978c61153a3b228fad4f324653c6e731907322654a1e96092f329963ce2a87c32d23c9487e90f887b0fb2543a992cffd1fe6499c8cb553794b244a2aa3c3a9200540f652c8fc2a27b37e4a68540f9e863d8c7af8f9d17c253e61ae8a19260a48149fc8a6d226145a68ce933ca5273d1c7ce88df252645a450c83b729f1485e72d8e0ca7534ea4333543fa75238c2964d085285d54a6557912ea2af4f147f95451917a3a7c6cc90832685470684191c0a4cf5344736820b24cd404e7b18f5f20264adaaaccefb15d6454caac9308a2bf534419f924aa9c7387ca71524ba9a2397c8e650619c3e45d472e8e6f1a8e208c74f92e320c2416c965817b2805473693394d09e3348cc1a08fd0a9f746746ff51c1926e4d0aa21ca3b1ea63c5e56591e0a9ff3d4ca9a8e4581a608148aa9270a313462490f51b39d2a06148ee51898af61aa4a8754e79ea2539aaa6ce2d1c5e5532a73ca252aa748cc85e95529d93500c82c92ca9d8f3b1c76491a6a027556498d54f7a17a47f2a79c7471fef2b2ca965457a8ea4ff496094571fee53cc7148e2b29ee536c809955d255a3ce4a4882f529ce54547a7822f231252f481f94fd225a48cc85e91b329e653dc809947527fa55749568e452a4a473c9608f391fee539ca8a822f297a3b54a6d94911c5238ac8c4903f225a48cc85e909729fa453c7308f4f16e641747d18f1521ae48e429a919323423beca7f94f31fee53dca739515231240fca3a93fd2aba4ab4a4892c11e7208bca5e94fd1e2a48e48c991a11c8a54948e78ed520ba3e8c86b8ca928ae43ec4928fc314b2556aa7fd5551cb249d492e86c5221648eca5951b3a3660b9c70d80fd25c652cc88294ff23263c5491c54ffa29e4684a7f8efb0cf60d748aa91cb1e2d3b5636784ed21ad539e722947527fa53cca7b90132aba54948e792ad2922351c17a92c11e72536c7158e291fee515c73594e7207e41d489691b31fae5024899923305ce52f40aa828d1e9603f42548ed5288652caa73ce4528ea4ff4a79955d2a4a473c73592ad2922351c9608f391fee539ca5e90ab23823f5ca03914f20ba058c7d190d6a8874314a214fa381fe3a5c9a151c1a9e651d49fe955d255a42aca488ca91a8e3914a2b94fd1a4a418c82d91c11fae502ca0491cf1da2394490f8fad1f45404ea7b8e4529e638ac7148ff728ae51d49fe90132a2e53ec7858f190ca6473481f923920ea464c925915f229e46847a28efb28a239243398ae3274a46cc1738e1b01fa4d24a5991050cf653948ab9122a8a34b0453994511f8251828afd03f29fa457c77b8fb594e6473a925d2c1297a))) (q (q (ReplayFast.packedGroup 6 0x4a1ca8594d12a6636bc7fe92c11c4e536ca8b8f39297a36e4a59954d23e953e69e28f39297a465c70b91af29f20a0419f9523296644ec85f8acb25b153e67ce8f191ea2515c7b18f5f229e53e495b540f9e32515ca07914e9d9b553c9608ecd222a51d49fe92ad22be5242766cf392979457ea3a93fd255a457c943950b29a23c64a2b95331b5e3ff44d99525239e39b48e69197278a5364a9f8f43279652ccab7cfc72ade557a8afd491250e536ca8b8f9d15d63c647a8950b29a2515ca998ffd1366457c8a78e191d9a4a1ca8594d115d626cc8af914f1c32536ca8b8f191ea2515ca998daf1ffa38b471394c72966534c00691fd1f8e42f49e592331cca5362766d3c5232e47348d78e65246642f48fe8ecd001a128c98291bd26c219d4898931b261220bc8b254d39f3a2bac78c8f51237a47ac92294d30e8e399491954c79c5e38b4a85954129a1457ea8594d11e32515ca998ffd2496465c9e294bf1c423864a07554fa22a4b04aa790071e7252f2aa7d47527fa4ab48ab9490a00f542ca68947527fa4ab4803949121f626cc943953d22ea54ccaa78e2729c64f147f9915f29663c5478c8f43250e515ca62852d1eae4fe4a63800caa9f4a1ca9e954f29a20cfca5992872a9e3c647a195331b5e3ff4a8b919729b64f14aa691f4a00f4a1ca9e947527fa082ca9291ceaa1754cc7f9950b2a9d55be8f5800ca3eb4f2caa490bf23e9455e4d992872a7a45d4a998ffd2496553ca688e19297e4f148cb5059a0b2415c965524baa66389c8ab924a9e334b0478c8eab1d5e518496f90d712ad3c6678c956f28ea4ff495692872a2a401c8a78e5d292242ac6a39409280e417482d816329ea435a78ccf091e3154261ff92449e3355bc713947527fa4ab49439515200e453c72e907f2a664b04a8b93c51fe63ce4a4894bd1a8e3c64a688e172a124a1c803953d2a2a55bca3a93fd255a545ca4889b32a66389c9e28ff31e32556487d8f631ebe534470b91af256e459c4d48a19240a22d49b0952528ae445472590132612473c3098f471f3a48aca5b9412aa135024a03950920b2058c0bd92cb1d82435a78cd47527fa4ab4a488d47250e536c803953d2a2a453c72e94571df6107c78c92872a4a51d49fe92ad200e54f48a7951528ae44547259293239d3c66a0494071e32058c3df911d21ad55bea3a93fd255a401c8a792c11e725244a928d472ade52f47849562aadf3c24ab78ffd1dca5264a488d472a6636bc6fc9197250e401ca9e9515229e3974a2b947527fa4f14abd94db175e53c48e79403222a390494994b31b725342a9ecf152a7955be7fe8ee5293254cc6d78df9232e3c24a488d471366401c8a792872a2a515ca99947527fa4f14abd94db29e2473c88a8f472ade4a4cabb94d0a00f4b048038eab1d5e518496f90d712ad401e8039573250e54548768ca91a8e55cca3a93fd255a4a1ca8a95331ffa3c2c8ba915b29fa3494a6d906320b640fca9290ab1e12473ca04940b2a2e54347288e571cc63eb491990d721863b44a8d90030b2a52ca803d47527fa5244956530b9c3e3974a04940720ba416c0b1930b1e5e4a6474f9006a2b73c2ca998daf28ea4ff47fe91971bf254948e78f0922ea55cc94394572a664f148ad90fb18a61d74a688efb29fe52e28add2872a2a51d49fe92ad2ae642ac8ba8ca928ae456ca688efb11be53fc78a8efb250e3d947af955b0752400c7e191050cb2440c94d91529e17351cab9947527fa4ab494395151cba3c2ca7e905b21565022785d47527fa4ab4ab98d471e12558aa8cd2e72489558e7fe9197250e5454a9993c5215653c2ab9d47527fa4ab4a48957328ea4ff495692872a2a351cab18e991cd6546494395732ac6082c5db95151cd63a646a390fb28ea4ff495692c11e7252f47858e4b2812501c8d6816321ad3c2e6a392872a6636bc7fe8f611ec6465c6fc94d12af63c2caad8cf3032a4ba410291552af154668ba8281172654649718e4b29e554667fe91971e124a1ca8a8e6b1a8e54cc9e28e4b2812501c82e86212686435aa79d05b281155e6a2b8f4522a155ee94395152a664f1472594f0aac755cc87d92872a2a515ca99947527fa3ff496095632ae643eca3a93fd255a4b04abd8f392a4a52f48e795791e1253cc84f92871e12536ca8a8e5d1a8e515ca998ffd20c2435c0b18f1b2266501c919906720ea4454ab5950ca9e751d49fe92ad250e55e4a718e272a2a39744d988d10a7254cc7fe93c51fe653448af94b329e60a04a9195192a1953ce94394db1a8e5454a998ffd20c23d1c86b8f1b226648cc833907529e65432abdcf092a2d558e8ba82812ac63ce4a9294bd239e55ec71395231e1254349e28ff32aea538ca3a93fd255a4a1c4688539067e5464a595575a9a23beca2194ff29660a84a5c557ba2ea51d49fe92872a4a473c7ce8d4721f64ab4a8a95331b5e3ff48cb8df92af64a1c19f94b31e1254cc6d78df91ffa465c94393c529b638b4717954929823d1c91995752a1955eea688f091ea64f14a6d957b222a2c5c66a95711cc63cfc91955639e12545aa8cd4a52a32558aabcd0fb2a6636bc7fe91971bf255e4a688f09250e545472e8d4728ae54cc7fe93c529b62ebc8c894f12806543488a906720e648cc84f956b9ea63decab5956d27dd55e6943833f29663c24a998daf1bf2) (ReplayFast.packedGroup 6 0x4f2c85f91e524be18442e5915522a1462694395251ffa54cca738b731952290caa7947527fa4ab48c488df124a19ec8e794b929663b548319197278a0ea47e19003117a324c86b8077230646a28c4d2872a2e54949608f391ffa54cca738b731952179caa7947527fa4ab47ba8f7122ea462474c8ed52a0546268e787ab0bba52e4a599189001a25a46e9919d252a40947b2932d278a465c6928e1f251e435c74f856d04864edc9055189a50e553c2ee94b329ce32a478c8f4f28ea4ff495694572a663ff48c48e2719523c64aa78f4f28ea4ff4956928728ae54cc6d78ffd0f561774a5c94b3075254749e58fc7222a46bcaa55189a78a465c69295232a1a46247e35183927e460a831ced51d3232a469294fd2006418c52c946521ad4cb694394db1952290c78c954f1e9e51d49fe92ad28ae54cc6d78ffd1c5a389c71783a901d654749e590bf1f863f2488a9105117a435ca9f932d1d8e307487082e70b8248cc9258f3d1e1e4fa48588291245e4b5a7b2d10922061ce478a934122963d947af94c5246e3e9c9f2550fa16a543aa81ce6128ea3dd47b89275266e26749db94b92416151c0c294b2a14f3874965544b8346512aa73d2c11e7252f4a928f192a9e3d3ca3a93fd28ae539c77d841f2a36473c74c90a7001a467480450a7a50e545ca92947527fa473caa794db16e63c647a792ad28ae429c88a89090af61aa4a888f5723ca42f4a8150a7a50e536c78c954f1e9e51d49fe92ad28ae4fe48fe86b5214e42f4860933b2466544473380e3266e200449b90d6a9cf4b0494395171e7252f4a9294db16e63c64aa78f4f28ea4ff49569175264a473c74c8e6129ce4b7475b800d23d640b4a6a91dd2216531c99194b2a6134c6c8b29308aa07540c919551baa9e515ca8d800d233a37faa8dd4571e3235bc7a78f5727f1531ea3a8f751ee20614a2f54d59ec23d8c886899d2972034c75f52dd9cc251d47ba8f71222a24242bd86a9266e54445e6945e9d6f3c64a2b94751eea3dc48fe9067217a48cc80d93b72415539e8ba8e6128ea3dd47b8811b05e252cca5c899d2366517a992d2872a2e536caa78f1928ae54cc7fe8a3b1ade539400689691ba6128c982902d204a4d8433a9535264a3c646b7954f14763ff4a99947527fa4ab4a2b94e329ce5434a9194e9220a435c98d93091d6e4592992d197278a38b4717932528ae28ec78c8d6f1f563e9c9a094e721fe4f8c96e930908a2504a992d50d225a48cc821951d29654c8686a91c6a9cf3c649439457217e3c54a6282d321264b6aa72cf4f1eae4fe2a81c0e32a054cb607589c9036a4cb2925d2770e6e4cf2aa7cf091e32553c92592872a1653446298f4319fa52e459294b3125243ec884945728ea4ff47b08f5f29b63c54a929239239e464c4178f571f4e3eaca7295172a663ff485f94e72a1953968f2800d12d2128c9c691eb205a4d049b094e52642503498e87dd2671542e784950aa4973c24925554d860a468a925d54f28ea4ff49568f19250e54cc6d78ffd2a165344925947527fa4ab4a48954d250e542ca688e192a9e51d49fe92ad1e3254cc7fe89b32a2e536ca928f43264a3c6494394db2a2e542ca688e191e8632a44d9947527fa38b4aa49233217a535478c928729b6545ca8594d12a9248cc85e8f431952531caa5945121ae217ca9f951b2965531e7ce8f19250e536ca8b950b29a2552491990bd1e86515c8fe800d237a531ca6094b2a9ab473c73694d51daa44bca598e432a863f0a992d3c5232e4c9471491cd239e559c7329233200e546ca59524ba29e397ca8b924b1c2e52448cb89b3278a5364a9793caa2af1b3c2769298a00f38ac714954129a1462688a954b10f24832a60c1c90e8e49128d7c8791f85559e78c8ffd217a42fc919913b1cca559aaa6d50b29a23864a3a93fd255a45d4925d50b29a254cc7fe94911366492ca5f9492a9f31b3c29a9274aa7f21e46318fc2aa9f3c24960954f1e7252f2aa7d47527fa4ab4a48954f250e542ca68953f21f654cca3a93fd1ffa3d8c7af94f92a9a53e4a8594d12a7e51d49fe820b2a4a473aaa6d14f2a4a473c23294b3078e55347148e271c5646bc9e292b701ee4854a60955f2275553694394db2a2e3c647a1950b2a6636bc7fe9197278a5534aa493cb246642fcaaf85cb23964c147ef84e523ad53e6aa7953f1e3235bca7c554faa7e4b04aa792872a165344a9e820b1e3251d49fe9189200d553e79c94bca31346246b791ceaa7f3c24960953f1e32553c7a1914f22ae3b34a3a93fd255a5244943950b29a2397c78c953328ea4ff47fe8ee513662dcc8af924b231235bc8cb9499239e4f14a6d94d5297e5524a598e532466302499b90bd24cd54fe79c94bca4cf442c91d554fa2ae3b34960954f28ea4ff49569491250e542ca688f192a6636bca3a93fd1ffa26cc5b9915f231235bca8b91cf29b639b474c932524ce4cdc9e2954922165364a9f9233279652cc7a18ff6aa9f3ce4a5e4ff7a17a3fda8abd47527fa4ab48ab94909d9b3c24a3a93fd255a524476690fb2a9e4a1ca8594d1222a515ca99947527fa3ff496094f91e725494a5e91cf04161194a59956f278a465c7148e2b1c2e46bc8098acb29825432ab7cf191e86515ca998daf1ffa389caa6956f279553e687d92872a16534478c95331ffa4b04a7c8f191ea2)) (q (ReplayFast.packedGroup 6 0x43947e39115266e442c94393e92465554e88a9336aa47553c87295331ffa2baca918aeb2a9e1824a8a8f512aa64c94a595523a78a44ec8cb85652a2a35bc7a88fc7001a47ac831953b29654e3696092f329963ce2a07d54f281e542c4ac94d0a81f54cc7fe950d22ea503ca8594d1271a51d49fe92c12a4652ccab4940f2a4652cca8594d1271a553ca998ffd25823d1caae8f392aa64f1496e8f472a9e4394a729515217e35bc8fe800d23d654ea96ed4bd13a6465aab4d55d2a4a4ab479c91cf2922082cab4820b28ea4ff4aae92ad29223a645b992c11e7245d4aa790e529ca54547a192dd1f8e00348f5953aa9cb553ca99945d1ff9541e74e920aaaa7542caa7860929b65454aa99516aa47542ca6895332a45503e96092f329963ce2aa9d5492aa5546e3a3923aa71b54cc7fe938d25824bcca658f38a71b542ca68950d22ea43eca99947527fa3ff489f92c11dca4e34a59951b271a52cc8ba8e5f2a1643ecaa790e528ea4ff4530860929b654547a190bf281e541ca3094bd255a3634a5c95172a4a52448e78b731d324b744ce91fd23ba5524006910b29ca48caa8dd3c51f665574a9292ad1e725244a8d955d25823ce4aa78ffd1a8252f44e99196aa37473c74c94db2ad251d49fe955d255a52445b992c11e7245d472f90fb17f63634a5c899d23ba442c94392331e82430ca965569aad252f2a72d29527d1541e96092df2572255aa07d54f14c24b046a094bd25be4ae44ab538daa66548e99293c520c73ff48cb8e291c565502817caa728af3a74a174f19993644b674f85c30ad94c967178e2d2a81553e960954f1d563abca3092df21ae255aa73c40725c5553e784954ea50f51d47ba8f712a3d51b674e946caa9f553c94395331ffa539c992951729b644b494395172a9e539c99294db2a7a3bec78c8f4f28ae54cc6d78ffd1c4e40bc91990632a464f2a896d3c5232e40bc7148e2b246644b4943953d1df63c647a794572a4544b6896950caa4742fca915325a64a4a1ca73953d229e553ca3a93fd255a43ec46f89250cf652e4a59938d292254945b991cf133a460c76a91a8a71b4b0479c5325aa9e4a1ca73953d1df6453c78c8f4f28ea4ff495694572a663ff49608f751ee24c94a8b94db1e725244a9294bd03962dcc9c692872a7a3c646b7940ea71b473c9c694b31e2e5434817923320c64f148cb8e291c56547ca83502fa50e54f477d8f191e9e515c85e9523a0124674a91538da50e536ca8b8f192a663ff48c1938d2a4642f485f923319065432a91c00d1e323d3ca2b8f5723c94e368a78e61250e54f477d8f191e9e515c7b18f5f233a4e34816927117c253540698e5929722a3c8ee5325a8ea4b047ba8f7121f6107c46f89250cf652f4a5c94b325be3f044ce8ef71cc22dcc8d992b52541539eaa7947527fa4ab478c92872a663ff496094e72a2e536c79c94912a4a4c94a5e87f5161e16548e794b3208648cca91928729ce4b0479c9325297a1d74a5c952528ea4ff43fa91cf21f63c64aa78f4f28ae42fc817902d2a6940be0068f5723c9548ea869523232e4f147168e2f22594c96a3a93fd2a2e4a1ca9294db29ce43ec78c954f1e9e515ca998ffd264a473c4fa8bb7296652e4a8e950d205e4a1ca73952528ea4ff499291cf176e52e487d8f192a9e3d3ca2b94e5001a4674a8d54e59e32553c7a790bd28ae3d5c8f2502fa466418c9e291971c5238ac89650639c5e38b4896551d9596497c2e591552a37034c8a85325a8ea4ff495694912a364c929bbd15726ee49d28c1d4751eea3dc48c4c18528bd539ea3a93fd255a524478c954f1e9e51d49fe92ad28ae54cc7fe92c129ce3ce4a9291892306473cab491751df65474aa7928728ea4ff495694e71ffa54cc9608f392a4a460c8e7956922ea3bec76a918919523c647a794571a4a53f48319523241a412ca5c950d2206034c85f92db205e49c2a8ed197278a5474006919d20115476aa7928728ea4ff495694e71ffa54cc9608f392a4a460c8e7956922ea3bec76a918919523c647a794572a3a553c78c8f4f28ae42fc7ab91e4aa3b5434a8e94b323c2440c9068fc3117a217c86b55699d322dcca3a8f751ee23984a7c90d7117a51949db90892415460eaa79457230655a4006919d1bfd55a6aa791831df64624a738ca91e323d3ca3a93fd255a4a1ca2b95331ffa55a4aa791831df64624943951729b63ff4a9994e71e3238b471794e519523c64aa78f4f28ea4ff4956928728ae3f1c88a954b28a2435c42f953f1f8652cc88191e0a9cb5434a8e912d29c955a69e291971a4a548ca868fc7222a552c906910310f255a2a72d4b3208648ca8c1d189250e536ca8b8ffd2a66539c65481cb2a9e3c64a2b91752306462494394e71952553ca72800d233a46f48f5902d2a6a52e41d49323250e553c8c494e72a2e5394006902d2a6a52e46e99025252a46744b491751eca4cb2991d4b322ea3c647a7945724be40248a891031e7a0edc7e191152261460e9e291971c5238ac69294fd2a46416c822950d05ce42fc8c1800d12d247ac9918f19217e45d494394db2a2e515c7b2920d222a55ac32a9232a64752cc82192332646442c90b51839e9e3d5c8f254e59c4e45d49438ca91e32553c7a7947527fa4ab4a2b95331b5e3ff4a7291152a96514486b885f1f8654fc88180b92966) (ReplayFast.packedGroup 6 0x540e33d9008a2d345a400651a7aace0d548ce938f272e448c8bb87d7124a3e3c9fa549f9f563e9c909935127923ab48f954d9a44a428c7ee8f9f28a6364c1f487d726ce3e14a404eb797e60e7c781516da42a40949a09011263e4e1c565940ca70f409490a931f20224e1c46191671dda3bbc23e87d72666214ca13945326021bf479b916ca70f3c3c85892bd28a6364c1f49386a2db43dc3c0531fa5b648048568eed1dde3f743eb92211f3e3e14a294fed9fda4802705d2af04c2468a95ecf9f10a64af2a40c7491fdb3bbc91052a1a2164ecc8a78c7509fe41cc72e907f0fae44349508b9d0ce60a24a028e93222a4b7c8da92451fda548a950d3311d1a4c4c96f908d0faa4a82957c4ff1cba500ca2a867320aa4cc4989532fa65e4abc6fd92a325fe489c54494811c4e3ecca86944ea903521c9e5944ea65b453c72f8f091e2a3fac96e932d1c52389c7158e1728ea48e4a408ed7202e46e4a279459254644fc97f9037278e3d5c8109491257226cca3195251c1647fca3a91b9206e408495c94632a4a52446a389b31f563d5c97f94591e4a3ddc7908ed71e2a48e470b8e2b1c52453c72f8feb0aca4c7c992916d249e4f3487d90c31e82401ca598fcf1d6e12cc8e5945b22824d942e583ff15963f6c96180e728322e9c935839f1f72411c971836921ae058ca03911516665362705d195217e3d0c70590371dae38ac714949e9c1752cc987931f25f2493c7e7877922d6374c8f291d721ca516c75b912ea90338ac15c87bf1fde3fac76f9485254651f4a99930f24314cb68a78e5f1e123c547f592dd1bf237ec99692a31eba42fc7a1901925fe489c54494811dae3c8c78f91b9289e3b4ca2c92391eae3e9c7d59021292a4b3c8cb949125724f144d98a4316e6518c0c795251c163b5c80c8feb293d382ea59931f249e3f3c4be91cb22d6172c6938dd323ca475c9fd90e528b6445475b94bf1ca6388470a8fdd25f23e747058e0f2522473c4618ba7299249d480282130d7e469c91085fd0ede468aa40cdfb25464bfc80c932d1e8642fc7f58edf25ba3d5c7ad8f591f4e3eaca3e948b290254cc8ff92191fb2540ca598403249e3b1c3fc90eb12fa12cc8e5916b266a459c9a0922522824d8c2e58d271ba6492c8eb93fb281a387c0e486bf18324a444618ba7254a0fa4775933aa9b353048e750079c5638a4a4f556791ea11a4925939f2019473677b92df2a45550e9278ec70ff2459625994c7a44a1f5a75bc92919fa473ca6e9004a6774fd43eb4dfda45e4e5c9c787d71bfa0fa49fa522f83060cdc6fe55039dbe3fac951901928fa54cc45d92189d8f493c3fc9250a49723d47e350eba1264064a408f43217e3d7484b87f91fbe25f425991cb22d64a54912914126ca349c6e98b1b2962475c9fd90eb262e436c86a945325220d442e787d71dce3bac993936903e6506a996d14f1cbe4b746fd92a3232a4bfc9138a89265a3d5c7ac92cf28ea52cc8ff924b1e4246e4a279459204251748cb949125724f146a39463031e2ebca7893252806549488a93cd20ce41cc9278f411fbe12cc8e5914107fe4b0ca6090e1239e3b1c8d7524ba59e47fc97f92272032453c72f90df1fd63b7ca3e94af290254cc30492191fb2100c70a924f21863d043fc8fdf12fa12cc8e59181229645042e594b121d64c9420e8fe9297e43ec9258acb20523f54a81524b9e821fe47ef9295163645ac5dc91cb0b9625f49a09167266a430c7d392552022503470f51af851a435a70fd50310a600c495b9333030643daa81cf410ff23f7c94a8b1b2396001c2e584b326ca45044be90c3212e3eac7d38f591eaa453ca2983e9043647249728d73284e506c980936908fa0edc9b34fb59f6a516aa60cf9d2981485e0c1833726cd4cb66fd92a325fe489c54490191fd622ec3c48d8527c2525497c53239e821fe47ef553f9b0a4be2a72d09305a64b6aaafcf9d08be4912aa4ce752a454c9683594409f8f11a49615523a7661f549db8f6f2541503e77b838d240e4c4c84391faa71b4ecc96f938d26ce364c9db538da7660fa49db53cf87d24d9a750cea11d4e4a0a967cffb259e4f3c8cb944eaa83500c89ec9812809418e7a290c3243553467a2906720e645e49275533a902467a8ccd48123314b768d091931e2a48e27f9cff325ba553c87295331ffa4b04a6892c125e6532c79c54d1aa1654f4a68950d2aba3ce4831955d25823ce4a9e954f21ca18245309515297a3d0c85f913d1c5e38b4aa05063a78a465c4e98565297a54547a190bf20c644f6a598c092a76172c9828f5723c94b7696e8ff3aa9e54cc7fe8ff32a9e54cc6d78e270e5a44f27f9d3c51fe6465c43494d0a5bb553ca998ffd2582542ca6892dd271a542ca68940f2a9e4394a99947527fa3ff489f8ee52a463f1ca07938d2a165344a91954f21ca54cca3a93fd1ffa1824a6d95152a2e543485f955d2a4a4ab48e794911d3239b41058b73264a52ccaa48c092abe48cc2e58f4924764c14885955323f93f1e9e28fb322765574a9292ad239e524474c8e6d04162dcc8cb94db1c5238ac2b29515217e418ca598c0924a6557c17385cb059a4c149198f4924763f1c8859552a5bb4b74aa792c114c252f496f92b912ad4b769e2955d1e7252f44e99196aad325a44be90bf28ea4ff4aae92ad29222dcc9608f392a9e)))) (q (q (ReplayFast.packedGroup 6 0x2ee46e9928c9bf33c247aa8f5b265a3c547f58edf25ba453c6fc8dfb25464b3c80c92ff28ea48e49138a8925f23fdc7a28efb1c1e4b746fc8dfb25463fac996901925fe489c54492f91fee3bec7a28f151e1248e4a3a92cf1eaa3d6c7ab8edf229e03f469194b3249e425c7eb8fd92a6652648cb8f212372516481093c529224ae46a38b7328c64644a929195289a42f4880897d22d6451c1178fdd1ba6034ca2d8e591f3a4feca6c90049c1f4864a999499232e52547908f1f2372516481092f5134a4f14a4892b9249e068c7078e091a8e290ca3194b3232254948ca944d217a44044be9147045e3f74069945b1f3a40148e78895299153668e79115133a39847d1c89524e93f5e84b867b1df63d147aa8f5b1dae2a1c3fc91231bb600547ee916b1f3e46dc10d8ea2a5f32b0c4c68d8527c2525497c4ff7a5fe489c80c919928ee3b5ca4c528da51a4792a4fd49f1d624d428a3cefb0cf6451c89153cf9b264f3aa68cef725bd4d4e7ce8fdca20319ec85e8fd0a8433f6c96180e7284140a62969028a74f4e9c57154a3a952528ca2651dba3b62de48805185954a468a996c2b90f7e3fbc784932f265a46149a992a3202e52129a9d47525ba453c81b8dfb1eae3d6c7aa8fa71f564d4c76b8f211e3e46e4a279459204251dca4892b91e8a3beca31952529a240dc8a78e5b1a8e4b7477d8f4528ea516478f8f771dae3dcc6fd8e291fd63fdca599267232a41cc7eb8e5b1c8e072ca3a8e2b1c5239bc72c8f9d239e547c706926f25f20aac70d92ca9faf3f746ed95032ade4394a76945aa9a351bc86193ef12fa45ac7ee80151ba63e74ab791cf28b653447d58fa72ac23984a488d471fae0c5482e94071f46058c86b54d1a32a0d948f253539eaa3d6c7ab90371bf64bfc78a92391c56389c7378feb1dbe4b748a78f8928fa47fca3f95331e8a3bec90c8fd9209a386c54393531dbe3fac715947d2a663f6454392191c3641148268efb1e8a389c81b8f8923fe3d647aa8f5b1eae37ec97f94751c5239bc8a7867b24ce448c8ca89731bb60054136919d1cba45048b592151d8e5344a6c924b279a13fc63a931f21ca2074a018d47083a19cc9d58e8d269249bc8858eb71f72101c8e6531f9eae3d6c7aa921529b240949a0916726c245749ae92251f563e9c7ac9011263e45b45658d7319ba30fc98e940d256e260c87b8f9f25d61bf48155353a966469c9e6915f232a397483585c11d8e493caa1897d096645ac84b87f920c6443400a8fdd21ca448c72c8f9f288243ec492902b037e107433990051f1e4d4c9aa8e551d1a4d9c8e88a9d1ab6553476551859e124cbc9968feb1dbe37e46fd92a320324bfc9138a89230a3b5ca278fd92502465c9e28f151da646e481092b928c65494a488b73289e37ec95192ff244e2a24a4a8fab1f4e3d5496e8efb1e8a516478f8f771e463dcc8a791691e2a3b4c8dc92b928c65494a488d47289e4a8c97f9227151252547aa8f571df6516478f8f211e4619ec93391951cba2ebc7e78e5b2922351c7aa8efb175e41cca01940521ca540c6ed8fdd1f3a3b348e74fcf9f9e51bc4be90c31fa23f74872881d1f3a3ed4a035169a9663fdc7e7897d22d63f7400a8e591f3a473c730956f28b655843629189266d46166fd92a320323fac76f92dd230a42fc7a18f5728fa51fca998efb06ca3f648f28a8722d146166fd92a325fe489c80c8f151fd63b7c96e914f232a39747ab8f5b1eaa52bca45947d1c5a2ebc8ff947f2a6648e47a28efb24323f6454391851dbe3fac80c95331fb22a1c77d8f4523fe38b47aa8f5b1eae4bfc33d912312e6376c00a916b242a534476394d91dbe3fac80c9533243238147038e031fb22a1c77d8f450cf6448c1368015242a376c4b9935d228248948ce904d1e2a48e48a78baf1c5a3e9c7ac8f551eb63d5c72e907f24964f3463a8f03229e31d49029209242a40949a0935d244a3c5491c8baf1c5a3e9c7ac8f551eb63d5c72e8edf21ca0eb471e8e391c6e40447dc931f159650347f69387221649bc0e3927926562b8ca5a94109fdb3c5491c90111f7251d47d3914f1cba41fca0693b31fda072c0e393311d1a481c9a84feda29e31d49b291411f563d547ad8f571cba49bc88592e51fda453c72e8c7524de3c5491c90111f724d3c9b0922528ea41fc8818d73281e4c747dd93d325fa4f6c428825ea7b74f6c2f9884315dd4f6e9ed93d9277642b423e92a1271a4f5474993d6a543175424f8a670e614eee885914f18ea3c3c9dd8eed1dde4a845b28d1d17c54a8699993d510a63cdc950534f88362b8411d85cc9e07500c20e867327563a34937910b22da207475b8fb91e06453c5d78e5d280606fc9a78d471dee19cc63a94751e2a440c6b9803323464e3413092af28aa3f4c5638ea718f24d32781cf032442214c1f49452a30b52cc2e0924f2a863b1c84b90c30ff2418c4be84b322d6498c8728fdd228200547cf94b12246514c8359441124a3e3c9ba9005201a03ac8708d5b230a028c8d154eda9da50228afc36522be4cf28d3d0b908d22a1c77d8f451f563d647ad8f57234e492a8e6d3b3239a39dc9a8556f9df6107c40e90089fef3b5c6fd92a320323fac70f52679df60d94a81915fa33a42fc00691e49d9b0a3459990d6aa5f447c01591369c3f19542e092f8a5034afc6f68df32501) (q (ReplayFast.packedGroup 6 0x19ec46d85dd0a8e45e43fc897d096645ac7ee922526c650943eb8f6f27e952b67d38e752959403e3fa9336a03f2a1c8914e8d8a8e3a341d490049f9f468c552927c9d1b06fc87d854721f2401421980eb1c654cc65439150a5df083c85b93eea8ff0d5487bd1eb24413fa67f490f7246a4bd48c950f7a1ee37bc9519485261e51fa7f4cfe9246a4bd48c94fe99dbe3fac90c94852a654ffe5659200a9b33bb4773831ca6f345ac9464fb5a172559a87bd0f7246a4bd48c94f0388e61cfc94c4fc98bfa31747e450f79dbe3faca429533243237ac6f790f723324a8c97f9227295e3c0c76f8feb290a54cc90c8def254651d47d3909b291647fc97f9227295e52447ac8f571e2a48e496e8e1d209a3f64a068e5f031e100c45d8e071c0a493ca5990c31f6a3b7c7f59533243237bc95192ff2916493c86194b3031e397c7ab947525ba38747ec940d1e92441c00691e523ae43948e68fcb28ea3b7c7f59533243237bc95192ff249e3d248618f57001a475c8e691e529663f6478a92dd26f2032ca6c909302b61b649ff54d9a5fe493c7a490c31eae3b7c7f595331fb253647f492ff249e3d2486194b3031e51d47d3909b23fe3c5491c8edf1fd654cc7ec90e51902473462992ef26624c9c58d92951d8d53668f2800d1ba64a5481294d927dd3ed68ca94a1175e3ed483f90c328ea45fc48b89a31b024dd47469325280e4ee49e6947111ea083c89292c31e9a441c1aa4fb5a2da44bca5490fb18a6082c8e68fb515963f3a7dacfa7213652448bf929f1f6a39d473b8e83203d3ed68a18031295a4fac9dc8f4d22493c0e45d8edf1fd654cc90c8def25464bfca4591ff1eb63d5c78a9239244e4b7470e8fd9281a52cc2018e071c0a493c86187f91e82441c7ef800d0966489418e89dd21ba3b9c19b900502de3c0c76f8feb2a663f643fc9219291647fc6f792a321c6430c7a094b3220e0d54a5892ff244e3c544d193751f6a4de40658f412966430c883800d28ea3e9c84d8f591eb63d5c91c90e3281a4b7487591e523ae43948e6933127fd3ed68ca94a11cd241ac7da4f039e0605bc7a090c3292251d47d3909b255a3d647ad8f5722fe438c87591e523ae4fec7dc90e5239a44548b68659075239b4807815f26aa3a3c9dc91250b9e3ec2781d195294239a48b64fb5853a500a7e7d1cb24fb172c91091c9251f00c497d4fcb98a644ba883d295253e4fac018939aa7ff48e47dc92dd0cb200341cb80bd27f64ffc88a900f220e17f47e591a2a66340ec32c937901963604998910311864c4c94792a924f945a69939453a12e2c6c0fd9295262e4fbc86d8b2928a54e268f2800d1ba64a5494f93eb00624e22977d0e11ab623d48d193cd0bfa2a1497754ad9d5a3ac473d94aca39b55248e64ed39e821fe47ef91cb0b9612cc4be86bf242e00cc7ea52819e824fba765d481240155360df841d286e39528e8ce5f175e4bae3049402a1ef37ac6f792a3290e52145619198a81b3eac958531d9d3e4b2a8b6c16f0c8644ba707d0b91c1d424685f9090a63f440c4619313210e5442a64c02b29d553667768f0e9c1f23d47874fa38e02440c96652b19f4e4c1c7fb92b8a60f14a44ab930725bd393e85e93eaa60f39ec95652dda5ba48d497a9192a4f7398493d8b732ac21b149834e099cbe513ca5f912f278a38248cb92b11c9d53b693d8d471f4653b2907d20f22613e8e53089d32925393e72f944f225e52fc70993c5134a38a48cb545f87d6517a729ce5f24f62dcc4949561260f4cdc8d48e971d2a14d49835101a0da4402907d20f27f5440663a926e9beb0c541d68df4a94318242b28df4a4273e74996c5cf2565426e7558eaf213645fc73b8e7b1f6246d499654ada95a484a7fbcead1d6253aa97acf15247150a6a149316a5f3513c97c93c5232e38a471592f4a5f338b471792f4a8434d648a09420a8ef05140559492a06f4f146619196a1933c7c79190c91f423f72780cdd3204a3ef4780909d2495527673b9522a27b13fc89e9440a07f23d490b4df99fe240e29e0d103232614e423787392782402c6ad9093264d49f6843927ca33f49043df5533aa6637dc8cf526d8ff25132909d17f242649b4996cf6f24153f567ea91c928a55376a6e92e0a5bb0ae43df8fef25ba36bc544922725fe4a8c80b9032a5bb3c547f58edf25ba453c9968f5b1eaa3c246fc8e291c4e38ac81f94752472527478a8df924724cb481f8e2b25ba453c6f78e1b01fa2b0c69192a3296640dc7eb8ed7289e4084a3b946f2922351c7fb92f8a93b361490c9533227e52149e38f211e3e405c8dc945925ea52744d291ff254651bca3b81a3206e3d0477d94b32042524495c8d4728c65494a50947523724ae4a31952529222dcc77d8f4128b23c7c7908f551eb63d5c85e944d22023fdc8a3897d22d608bc7298e4f01a63f746e9945b200a3e747d193faa943465483a8cc31cba44cca20940921ae4f3414690b7239e52849f74fa3a39e44544ce8fa29fef51d48dc92b928c65494a488b731df63d14a2c8f1f1e423d547ad8f57217a5134880914712fa45ac872822f01a63f746e992e328b6401472c8f9d27f603fc8e7911521ae398429a8fa29faf4bfc7f58edf291651f4927953323323f5c7ec52f9a32a41d46618e5d226650249718ebd21ad521615c87bf1fde51f4a4292a2a51b) (ReplayFast.packedGroup 6 0x175c8bd94b30b82493caa18ec7212e430c3fc910d12fa12cc7ee91411cb2332ca589125264a29cc8c75169a2d237bc1b29195175e397440e90e5291647fc87192a325fe3b7ca61881d06ca4394a458fa71eb23d547ad92ff1df650e49279097218638e44be91cb270e3f744618bf302b63e7ca1454c3950e530c5438baf1cba43949568f591eaa3d5ca3a917f20e6500c0df841d1e064eac9ae8f35294e559c95690b90786367c9e691012216488456993cf1f61559eab39547279a0054880910b26f9551ea3a917f255a529c20e93ad27562a1c87293b92ace4f34880910b26fa551c37c833b17ca38948dd8ebf224a44349aa5547a00a1d74aa390f91636440c87b535d883a4eac543881d21ca3d647aa8f5b1eae448c4b98ddb002a45049ae915d26c2409490a8e251fda428c85c83c31b3e3f749e693cf2202450c8858f8124d5530e9278ec721861fe4747897d0966472c94a9335228245749b085cb16363894a5894c3264a551c78181bea2d352cc2ca85c1249e430c87c910308de1ce48d18fb91ab6424c8b45407a386465472e8baf280e3974a4591ff28ea45fc9dc8fa71eb63d5c78a923925fe4ddca3a917f27724f247a290731cba51d488d90b9279a31d4a4085c129654dde9278f4b21864deca5987071fce4cc400a916b1d8d501e8e68df51f06501c9bb92ff244e51d48e68df5175e39747d3909b295a45fc9dc93c91f06501c20e93ad275606fca4892ad293e522c8ff92390b8252cc8bd94a7286244947a993311efa005485c9025242a4f348808e071c0a442c70592210cb240ea7bed47522fe4ee48bd92ff244e37d45d78e5d280e522c8ff8f591eae50e49988973002a2a1c8a0935d22ba4d8481292151c4a3fb29bbd24f1e96430c9bb8f4b22f63df471c5377a966165487c910308de1ce48d18fb91ab6424ca299200a86337bc7404fe7a49e430c7a590fb05e228ec8029125150e3b1caa1899d1d3212cc94a936316364fd4a728f6f1f72482c0c291b3211a3f9c056537b9e9638e408d8f7da2d600549985481a18e046c5659331002a409490a93ff1dde520499c910b21e23df4937920b26f63a74a18908521124f0a88dd0731cba51d488d90e302362b2c9988973002a4504812921529ca4ffc7dc8eed1dde0044a589221267231d48858f7d24de482c9bd8e9d211a50c288dc5c12965470ea3a94911eb63d5c78a9239217e3d3c8f2800d233a4a548e19331023652cc2e08ec6a3874734763947522fe4ee472d91c31e9e42fc8f2800d233a4cc487d8dd3204a4e3c70e92670bba151c8089125200a3ee45438e992236004432c856d088a4ddc29251c38b8252ca740ce990fea4cdc31e8e809f0711cc39f91f2a6fb4df490a922126663e0c0ad90b29f070bfc7c190caa6ab3a643fa9274aa8f4dd44479546a94f0fa47d84feda6ea223c20e93ab24964f34880910b2986551eaa38fed0cb2424c7dc54c3a1ea4014a5492e9298648827f6c1bf0eba3fb487c90e1294d50e677d8baf1cba41fca4591ff28ea45fc9dc90e320e6500c0df841d0ce64dd478193ab111e50e49aa90dd079e40143ae83a92006324c45e91c3036a4a62a1cd12312e60054136914126ca409490a9209240a4e8c702943921ea3e9c8858eb725ca3ee498186592a8e4014a54955f26664494429863d241550e688093cd2172522c8ff904d1bda4f34a1c94b12696439c046906924de450c88592bcaa8f1d74aa3517ba1f62ebc72e85dd0a8e44948028e9922f629cc4ce918e9c17431c63a84ff20e6396ca3a86c91c160eb471b93b3293a55248da92ad258a44dc10b8d1b280a4e9c7e94e0b98ea13fc8398e5b21ea48e4a01841d275649bc88594812402440c6b98e0b2075463e8c79274a9473c546f792a3247251d497f92271dbe3faca4295331fb2234429c922924821efc7f790331b5e3fa4a0692dd265e410407e8d2329663d5c7d394af2916426c8ff924f1e9652b4a5194b3292251d47d3909b1d1e52b47f48f4b1e2a48e49518edf281a4b7487293a51fd23d2ca3a8fa7213652447ac8f551eb63d5ca59940d217a08bc88391cd06aa003449593fb1c7225f425991cb22d64cd4912915d002a4c4483793cd041e4b0c77387d7284a50629d2d19520ea46445d781bf15c64e947d19191037e2ebc872947509523a327d1cfa303861fe48db91cb24c638cc96690e116be46148064fa39d1e3d2c7d190b7279a1c049669103270e1fe48db4fa39e963d647ab91071c720d548e5916b002a448c7738eeb1dd24b0c93e8fa32799528e9c4919520ea2e3c8c88baf037e2b8c9d294a3232206fc5d78b8f28ea046c74654a3a66200548aa916b1c66528a9c4d0bd271138cea599239220610cc93e94a9154a03ac8d180a31c653a3e10d8e8ea70f3d2c8e5916b24fa00547759122a9474bbc966870127993a368e68f031d1950962eb9424a62342f47a594b3220e00349fd892b06aa2034872923926223bec0e185d71c4a1fe43eb8fcf28324f345428701259a167c7f690052952528c974938724f94c4685e90e51e9650948918f4b217a441c1aa90dd1dce3bac77483cf2586513480293cd23960ea4542870124fa4c448819526a70f22748a64fed81d60ea47195419a5863f6c7778bd31f1a49f460594189f9f440c6cb8fce9c734fac94f8e8f8062450aa12cf4b212e))) (q (q (ReplayFast.packedGroup 6 0x37b44d990e50806493c84b90c30ff23d04928897d0966472c8b592250b96349c6e9831d21ba3bac19b900502de44bc73488bb232a52cc64090eb27f64c2c7ea815b11864c5c94894330e8e214c999511b8806493c86187f91e824944259916b244a374c18e91e521ba0cdc8ca9005294239a40b7912ea80f466477d94e1234e3d14543915f249e4f348ca94071cc641fc8368e1d209a351c872881d1e36500c14e911aa80f4cf44b98ddb244a0c746c994071d454c2e7aa8f5b185607847ee4ecda8f23b34aa45481a1ca0d948ca90559cba4c928d5d0c321c64f348d5820f06aa4a5493b51aba79a083ca584f91871a239481292151f22438477791ab2442415488193129f234ffc7c852679e9e499a7f3cdef25464bfc9138e1d209a351c8728365103a465483f91cd20e63c6c88dd4af208a4b8ca7e8ea11046435caa4517d91764a2a7ebcf4927113c0e97a9193246a37bc95188d10a7248a492087bf1fde40cc6d78deb265e03f4a598f0321be348c7eb4f039bde4bd48c9923511a214e491492410f7e3fbc8198daf265e52146f58ac323313cbe66194aea78744a49e154c9aa2241dca04913329914d266ce8c6b1d45473672d9073175e500a7c8d549263e48028a1d23d264d54ae74c8e612a553e0e2e585dd0e8e49f40e99332a46f452c3fc8a871e8a4d9c9e78ea321b600c465993dd246e3cf453b9122a1373d0490b84b31fbd3fa672f816f2a51528e7c4947529463fa47d3909a9fd33fa47c191751df6450c7ab8f5b1eaa52447c854a39e223c3497a94a31fb13e267888f0d25ea528c90c54adaa664862a51d1932a6648d4a4251439f0645d48a194a3295a389c7c491ff28ea411496e8e1d1bde3fa4a0690e506ca20747ab8f5b1eaa4bd48e691931a4a48d49a48f2f254646543398f0325fe469ca7093cd249e41ac8e1ce63281152b6a5694749f073fa48a194a328ea45fc7138f89208a4b7470e8def0d9250347d392f5292252b4a4f9193277248d49e492a325fe489c7c191c3232a45f48e68e5d25fe51d48bf93b927924bd48c992351f4e3d6c7ab91ff1e8a446c9278ec7218645ac9bd801529664cc43838fe6a2373974a3a911b20e642e49e685c118ea5204a59517d9a4a45f27c1d47522fe52b49dc93c91f4e43941b2881d232a47347c18d25261545f66fa8f8326174d24339930aa2874bd4a518e271f12234429c92291bde49043df8fef206636bc7f492dd232648d4951932f1eae3d6c7aa92ff228645f4a3a94ad29223e9c7ab940d28e251d4a5694911f4e3d5c05592d2a8e34734a3a917f27724f246f79193246a4a8c97f904525ba38748268ded1e8a51c48ca8cc31a4647cc927867301fa53eca598fb902363fec2969331224a488c8b45143a9c2348c9275471a5fe4514691924ea28b3d143fc90bd228945f66f79193246a4a8c97f8f551eb63d5c96e917d21ca51d4a5694911f4e3d5c96e940d25a64734a388def232648d495192ff1f4e51d4a56917f2772439411791951a46493c3fc84a9150e3d14a488f5b1eae387487a8ffb224a1d1c8db84b3239645ac91283ff002a1f5c89185cf1e7a450c922911504023924911867329f63ee2a38c0fd296545f6a708d23249d47ce72e90751cde44cc724932523e6208c75c917d20a241927fdd0f51cba51d48bf93b9279237bc8c9923525464bfc7378e1d209a3a647fd81bf083a19cc6919471275a3954a7d924f07c23ee43fc8fb124ea14b48db8bb7239652a493e4ffb9cba41d48998ffb1c914b4ea3a917f27724f248c99235208a39bc96e8e1d209a37bc69292d326923cbc9d680fd0ce61874a59956521f617742a39125200a3a6473091572a555596ab2912529563d146f79193246a4a8c97f8f1525ba348c927926d0e8e42f48e5916b07fe3f3c00a8dd323764fec80291150eba4832a55d1951f064c2aab2d3ad1d3239843fa91572aca49d2a51d4a3246a4bd48c94fb39d3227d4a5d4ffb851a47ca947c01522aa45ac8db821b251d3ec6956821b1f6145a600a916b12e640ac59491b7043603f4a5954a39fd2503496e8edf1fd65214a998fd928ea528c8ba8efb22d23fec7ab8f5b1eaa3e9ca48909b1f233d14543933d12e6376c91280b7063a3e448a19407a132501a7fdd1751bde4a8ca3a92ff244e43941b2881d232a4b3c7fd91cd23fe3ecc7ab8f5b1eaa3e9ca5691a729c2426c9e6924f20d60a74731940329564dd494c81bea2d3528c6f792a325fe3b7c7f594852a663f644688539245249043df8fef206636bc96e8fe9265e3d5c7ad8f5529165384691924ea80f3e7c7ee54e1950e3d148ba8efb212e1fe418e86a7244a3f744b98c2b224552ae83f8e1d209a37aca555375a0fe45d470e904d1bd644cc42f847326ea5534447873329c152ae74f873f2a9a5022aa4d54929564ecaa51cdef254651d48bf8f1524724bfc9138edf1fd65214a998fd91bda3fa4364940d25ba528c7aa8f591f4e5244a57948b295a426c9dc949f2792501ca3a8fa7213652b48bf93b92792527ca4594911bde4a8c97f8fe9281a4b748728365103a46548e68e5d1f0653c40df841d275a45a47a58f53249e3a0489251699bde0d948ca90e529e251d48bf93b929163d647aa8f5b1eae3b7c7f595331fb23c5491c92a325fe37b496e91691cba43948ff90e31e2a48e497f90fb11b6) (ReplayFast.packedGroup 6 0x41ac9bf4edd9f123b7476b8fd91dc23f9ca67917d2916489c5449475289e405c78f8f211e464b747ab8fa71f564bd481094d1240e4a2c8c989b31a8e52cc91a92a328de430c7138f89240e513c80b92f5232648d4951946f1f564ac4a3195251f4e3d5c96e8e1928b23c8472f93571c323c847a4944d22d6374c8f291d721ca516c6298e08a6af4654a2e94c91fd238245d3900521f6314c10593ed28b6473c8e58b171e9a0ffc41792ec9c4f45d47138f211e463b5c7a4944d09664d5c912937a9c4f4654a2e8e692992230c5d38f411bf94f1e9e38e27259d37f69f6897d1eaa4c2c95388fd1ac63f72721ce6d2ac244bc7219002a51722ec3c48f02a40f100c1668f029e57481c7954fe79e12522c9138a89290545f6784948b244e2a247c4944f2a1a2b0c4c68f02a6f7277418e891f27e13c0ea278f03278a465c7148e2b13493c0e7168e2f1349522e7c4901725fe4a8c91a92f5232553467c4947528b246e4a68946329224ab27c4cfab1f1144f6835913ca1233d0c848540da3164acaa51c11b22a13e267848f88aa472bac922501ba1f617748e78e992036548a84dc7f921353e267c494a30bce048c6a3940d25ba37bc8268e1d1eae3d6c7888f551e1a3d647d392f52916464c8ff9475246a5214951953325fe3f649138f0322ea4dec8be8f45150e3f9c9459193246a45d47f38f451e223c34a4295331fb237bc95192ff244e522c8ff8f591eb63d5c6a38dfd279a5274a4591ff1bde464c91a92a31eae3d6c7ac8f111e1a5214a998fd922ea3f9c6fe93cd21ea3d1497f922722fe3e9c7aa8e1d209a351c0e58e5b277245d472d8a871e8a42fc8f2915f001a25a46e984a31e7a3cd48ce938f272247ac9cb90251f7a4cc4808924b0bba151c9e6910122164e6c7768eef0fae4fd47b790cb254a11f4461929d21654ee68ca907f20e649349dc84ff264a44f463a9101280a381c702910b1d424f24766933112e600548a09365204a485490492e52076442c7d388e51f2238d42e194af1c6e3f4c3148ec3278540ee7dc903b1d964042a4ed24f1d8e3f5c8b59195002a397427f932520d64cc4a028df502365274766528ba5161c1c2e0924f2a863b1c84b90c320c646ac8a2897d0966472c8b592951e7a46549a0936126c619d400a8b1b20fe397427f932520d64cc4a028df521f644547028ea126ce43846ad94811a8e41ac72e84ff280a41fc41782f12766446c1469478a903504ca40911b147653949fa93e31ede4a1423e840b284e4c5a9b3d3450ff24a5c90093672162424c88190f31f1e433c89c93dd1d4545f68ba92f5232648d47888f0d290a54cc7ec948b1eb23d547ad8f5725ba37ac8cc917d22ea397c6f79193246a4a8c97f91ff25ba38746a389b321ca3fa480288bb296649447a190bf066e37bc95192ff0806493caa18ec7212e1fe484d86fd12fa1b6475193df262e3dfc7ee5251a32a100c992924f24a24f328bed17d1cbe37bc8c9923525464bfc91391ff1c3a351c4d9944125fe3d0c9c48403249d51068ca94a108064c947f4924f279a4944802537b9e0645d46f792f5232648d495192ff244e3c4478694852a663f644688539245251d4a4591ff1eae49043df8fef206636bc8268deb2946351ca0692dd265e410407e94b31a46493c561919926f64bd48c99235290a37ac96e94a31bde4a8c97f92271e0645d44688539245249043df8fef206636bc9978ac32332522c691924f1e8203f4a5990411e223c34a998fd928ea45fc8ff8fa71eaa3d6c7ab8e1d209a351c872944121ca3c0c7888f0d25ea464c91a94852a663f646f592dd294637bc95192ff244e234429c922924821efc7f790331b5e4cbc5619199150e522c691924f1e821fe407e94b31f4e3d647aa8f5b1eae08bc93690bd12fa12cc8e5916b26824d64912914126ca00546e993e50fae4feca12941929c64bd48c9923511a214e49148def24821efc7f790331b5e4cbca4591ff25463c4478694852a663f64a5180fd29664bfc78191751a46493c7ab8f591e8249b48e590bd096645049b287f91eb637ac5619199150e48943eb916b1ba64fec7aa8fa7284a50649e6906f002a172c9b1915d12fa4cd411790e5208251d478a82f5281a4c44380949d259a5524881927d2392060c55293f523460a1caa554e3a95e538c7dc923726ce49f43ee914ca883465483f90751cba46447249521226649347509441295e44540bd912927724f3483092cb223e42dc9778e591d323a3ca1291cb2a1244929bdcfd7232a41fc83a8e5d23223a84a578cc320c253f4899944121ae4f34aa490b726f5520674f8ebd0ad9446e47295492236435c7618fd2a7bb442c9ee4ecd8236177476693b29bfb2a1c7a290b911ea11a49258355233a37f42ee9330a73748049e78f0f13d24e6c85893dc9fcf3c4478694852a663f646f792a325fe522c8ff8d471fce52048d5924ea4a31fe447a909aa46f46047778aa51fe248da88dc2ab2a46501e74e92ca9e0737bc97a9193246a4a8c97f92271e223c34a4295331fb251d4a4591ff1eaa3d6c7ab8deb2946503496e8f03213e501c6f792f5232648d495192ff29164b74a518f03213e489c7888f0d290a54cc7ec8f5b1eae38744d9911b1bde4bd48c9923525464bfca4590e31e223c34a4295331fb247fc7d38f591eaa3d6c7ab92dd1c3a)) (q (ReplayFast.packedGroup 6 0x4b7433d8f131a8e4fbc7a28e6320e6391c77d907f21de3eac95894632a4a3d547ab8d470396489c54494591e3e3ddc7908f231ee6540c4b98ddb244a4d8c7ee8e591f3a473ca8f8e0d24de3c0c70e92cb27263534a028f07235d3c4e7898f4b218649dca4d8fd112fa473c8728fdd1cd6532447e94dea53b52cc94e8f131e9649dc4be84b322d63f749129363002a3e74ab791cf2726516c8c4927a9ef745d47a28f7b22ea397483f94751f564ac4a3195252042513ca4a8fa7278e47fc6a381cb25ea4064a2c8f771ee641cc9f7929d29663ee483990e91f564ac45b990fb0236151c2ee901b200a473c855952a9f733ee486390b9251654427dccf4522ea3eac95894632a4a3e9c7ab93c723fe12d40e594591eee3dcc7dc8e4722ea3eac95894632a4a3e9c0e594591eee3dcc9a290a11e7a388479491cf2a0e45d47b9910b1fc6409490a901121964ce2a83d26f05564edca8392caa143391c7a291751f564ac47d38f5503963c7c7918f73268a3f748508e5926522c6c2ee90112012432c00a9215267238349378f030556429a7dccddb03f616b43c1900922a2404479e8e21076e3ee479491cf256644c427a91152a22396c7928f771e423dcca2f908722c244048888fdb27993dee78990c324ee25f425991cb22d64a549a093610cea0ffc00a8b1b1ef639747d592b11a8e513c872881d28b642aca0494f120b64f14a7e91969ef73dec7909277252a2c6c8b58015239619d4259936326c248944be9341268a430c7a291751f563e9c7aa8d471e3e3ddc7918f7320223ee486593e3262a4cec8a880d324c2422c86b901520ee537ca8853159e8a402498a8fdc9ef752cc7bd8e5d1f564ac4a3195251f4e2dcc6a39459289e3ddc7b990fb2046516c855949329e2447ca774f7b9fa23dec8a88e21076e034c80294691e323eac9588fa721564984a2d94e527c53c66a958f19239e41dc95982912a213c668ba8e5d1f564ac4a279409202a524c86b945b1e3253947dc5493875a0c54a49508b9d3e422a930cfab25624454855930928b53ca672381cb1d32547ca0ad2cb055649ba99ccf771ee6442ca2f926b1186544294ecee11dae387aa6fc8c329bd4e4e18e89dd01a64fd29f7ce6320e63eac95890e5103a5024855945a9e4f3e2497a9193246a3f9c810944f2916489c54494951eae4f1c8ff94d10396406497c94751dba437c80b8ee11e423b5c96e91951e4e0d9485f91e5001a25a46e9929524ee3c4c9f7919d1e3e3bec9859008a7df4fbc8ba8e5b1f7a40949cb91eb27264e449c7919d1f564ac47d38f571e4a3c7c7bb8f211e463dcc80890cb21424a7499d915101a64ce4461847d2a224b0c94553399cb63ddc76b920124d64ce48859415220201649e6529da04a40447d38f551e4a3c7c7b9931725b6230c94e53ef9c3e52ca945d45f22024f3299dcfab1eae19dc2a385dd267542868ce8fa71eaa4e6480493158bba4ca297ccf092916489c5448f89289e5434a45922715123e2497c81a301fa3c0a97cd2f91e264c5485e9067214252cc76e8f4b2916489c5448f8928ea51647f3944f202e4b7497a9193246a4654a688d471f564084a6692b122ea518c77d949b2a4a4a2a98ad4b31dba4be47898f4b2916489c5448f8928ea5164a2791b9262a405c79092dd11a214e49f784b3239645ac8ae83ff000e00546e98f29254648d48c992612472518c7b38f691ed63db47d28fa92a0a4ab4a688b7329d232a46a3945928c64ab47a58f2127de45ac5dc801523960ffc2e584b326ca495c9ad935912fa452c9138a89262a3c947bb8ed71df619ec8a3950321ca53048728efb28b2518c9568f4b289e3d74117949b28b6473cab092030fea554488f920ca9833f1481a90752aae473c06987471f3a530458b92b30402053c9109421283a5052a74d17529d23f148f4945b28ee37c48e785dd0e8e46ec97094012206054405c900b2a964c84a8854019f865002794cedd25f23c4c7a58f891e424fbc8b58dd3002a472c1ff948b244e2a24a3a94591fce513c80b8f1f1e463dcc96e92f5232648d479492f5232648d476e92f91e263d2c7c48f2127de45ac6e991cb1a4e172c259935b12fa51d4a2c8fe7202e3c9478f8f771e463b5c96e8efb0cf6451c8648fd121ca53446a393c723fe3d5c7aa8fab20425084a4d8fdd25624f3447e946320de54948e79207232a475c9fd9291174e37f499980d3121a5052794d17529a232a45b98fa71eae3d547d59021299a4ac48ca946323ca475c9fd952521ca516c88a8f290e8e552c8dd917c9e5345d4259922512fa4ca48e78fdd1cc24d540e1910d0fad50069fd8a6d25d93f0e3ae8ca9222a3f0caa5541da83a5004794511fa78a34948cb52f9a916489c54492f91f1147a67908f4b289a45ac6e990bd045e046c8eb861123d137c673087f52ac24d54a95910d25c2151c0698df09f8751447e19537223d555e73591332aae5022a74d0751a8e39748c893c5232e330ca74913329d5480e881815124054a2e8e79207206f2e3c81b52079cd644cc8d79408a9373c7c7908f23293545f680280b928a21d7481e90d6a99b351c83a8e5d23224f148cb8cc329d244cc86b5023a1f60bc451d90052046473aa4dc7471f3a526c8db53c7a89e4f1c89f4f13a9163e24a279017249e51bc78994cd25453b767848edca6ff) (ReplayFast.packedGroup 6 0x532ca1a8fef21863bec9569491096a3d2c979954f21ca19ec91d91e11fa22e9c8818bf32a624b5ca629087234a41dca8a84e524cd50d67f790c31e964bcc8859183286a52caa65d2ad29222dcc7308fef1e964ac4979954f1ffa54f474c87f529964ac4979953d0fea3a64956949116e6387c7308fef1e9644247ba94432ad2452c8489286a8873c24a3b54cbaa2a0c540ef8a7327964cdca9590c32216460ca5c94b30a8e48ea943d3372a62446494350919fde42f495892f3221e553c872910b23064084a5992952a5a003420488c3212253dc7d392909e534b5ca489077210e055425a91a4a8ef553c7fe94772a193c8e8448f22a33f41dca025407a09e501a717ce2f1ff947867f78f4b2a9e43948f0551b9fde430c7a585dd2a3538be7178e2b1e123cea943d4c5276e51b49054fef9fde3c247f94e1184164cda7dccf091fe53fbe7f792b125e53fbe7f78fb91c2243ec9438fb921ea467a943d4b30a8e19eca5c91752a7a396c9589461255a4a1c79494612a493ca69fe899d1d3247745b99490a50f5184943952527f938462ee919e9fdf3fbc7088f091e523d4c7f794cb1f72398c839954f21ca4b047fe8f7528863cf477d91752926557479c919f255a48fca48953b0396351c2e58109242a45549028fe322164754a4554439e523fbca658fb9233e553c87294432a9e4b047fe8f752aba3ce4a49923e9c2338448d8954f171e3c249e251b19e123ad2708d54f1ffa44ec66191969e533ca4a658fb91c22467c7a291b09e534ff49608fc128c2549270fcf092a2d467ea858ffd1dc63b64a598f09233e387c7158e2f1e774f148cb4e119fde532c7dc8e6320e641fc7088f451fde532c7dc8e6320e641fc79d8e211e513846a598f290b821954708919f05cd3ca6a9e917525823dd47b8955d1e724ab4a488f2928e9532e96094cb1e724bca7f7cfb91fde547caa790e51ea63d5c78492b1239e00348ce8dff22ea396c979953d20123cf48a89395205a47ac8de84a325ea464c91a82b90f7e545c9139461255a524465481cb1eb2443c7ba8ed91ee254d4a5c83b70e6e4acc898910b222a113c6b7921f22023f8491f94511e0a497c3ae90d7216a50845f98fe4aa3f545495892f2a7273a749c951cfaa9e43947fe8f7523ca4fe485f8d6f2a1a51dc91f4fefa5823fbc7dc8f45239e399caa790e51eea3dc478492b12a2e5184979951f2472489c9569193292248d40e58b7305721efca808efb22ea54f48808e991e0a543c006919d205a4544a6a80d323ba2edca5c51cfaa2a4ac49794fefa7fa3f04a309524aa034ac49798f091eae553c8728ffd20123cec13694b322b2320c8f290bf2a193ceeaa790e51ec23dd47af8f711e7640228d8d54f21ca3d847ba8f5f1ee23beca818f3ba3c2005490a93812666199479d4f159e2a39dca8091b0a65f3c548d85493a066524aa3bd03328ed520e8199482aa3f547ca3a523fa47e51d2a6dd4db265d55a67f79568a98b3c54a62550da06654328f3cf1523cd4ff68e793fca78b40cc9e252339fde48ca986cf1526194f2ea6d93caa8bb40cca2e52ada55a4ff291ccf152471487e9fe92ad2a96473c90f91fa9d6b40cca868ffca5af4b5c75a8fab2a214b5e7d392d6a6874d0c71a91969f733fbc9198f092a2d4626a8a9037a066553c81b8ffca8db375ca36545b990239d2a6fd2a51832432aa4dd085154e4692a91cf9d2a45470674b91c0a35f0cb49fd5393a10a0fac263942ea287450c2e54f039cb644029f7d0d31f3246faa73c9d329cd405e86d90169e274d1c1a893b6a53b4da4163532d9ea6448c79e932c9ee7381ca394f23917a51927bbc22f23f93c7e5639312a033423474a8b671ef70614a174f2792de51caa31c4c7209219648469312a2932a1c91091492245408686193e8aa7341240089087173654e2a68d0c5253d4b761f49220a0b33a547308b73039618f492e834707c249bc70190589dbb496c7c391c69fcf03f4a3d52b986ca424c96d4ee58486515a7e6cc631f993ac636b90c7238d39fe7a287f9236d39f640e9330a63339dc98c4df79f1a1f5aa39ce95210a51caa95cbb72a5546d672d83eb220139d6860890923f946668009198a3634c343ea91b125bd482ea3a93471f123dc490553fda8ea4ff47c493470a5239d48da519f9be652568199494a9b736bc819d3071fde40caa85d50b1f113fbe9f0853924523fbca6d92b125e53fbe700919f1fdd4f8695887d51e2a4c32958cfab256137ce6f98ded1b0a37dc9f04e019cf238047c493471cfa39fc7588f391ede1f548fc4eb19cfa39fc79c93b69d5b46e47568eb121ad46e673d8e75255a14a273ace7525824c647c45307a60e46e495c8ee4a60f4c1c77252599dca46e496f4ee59dca49647c454599dbe3faca564f9fa1323e7c9cc52f9a54a306491052b59ede4ad27c4cf091f11405e84993169f133e2480b92f9254648d497a9192a91744c4937911501be501297cd2f92916489c5448f8928ea51647f38edd1e424b7497a94d11a8e179c5b98fa71f56408495894632a4a3c9c7bd8f8928ea3eac95894632a4a3f9c810944f2916489c54494951f4e3d547ab901925f2516476e91b9202e3c7c7bb8f211e463dcc77d929d1dba3bec7938f8928ea3eac95894632a4a3f9c8108fa71eaa53446a392f928b2522c78f8f211e46))))) (q (q (q (ReplayFast.packedGroup 6 0x39eca0bd243282e4b7a8c5d18b236d4e2e2e78d932715411e5139047262542968c691c70c5a42946fc4ff9a33254cc20182cd1ff14e766c983e9273937f684b8f5b1bf93b4e6f98ed29e0f43bc8878f06a4373d1490d502fa10a090c81754e79c2e539a89ece5d227950ee8618f4b27d154fe8ef953e9d273a4ca1d54379d2650daa16ce932859388e7119050a87b3a9ca1e4e919d2239c47db4e739d4a39ca96fd34725be4eda921d2df0fa938067dc8e0127c2490a961cf591eae4b0c78254539be6514a7eacdf31fa945267a29148a9633b5ca5852a7a1d24a9a9f7c6d727dd483e7a8920ea9c353848a751ab9dae46aa764ce691d9148460439210a02f426480b4eb1a1a63ac2909cf47242545b670c916ca49742e4925515f9e9e457aa81cefb2a0553e673094f8a9cf411ca734f779e9e3dda936cf4124d93fa670c8fe8a8473d04a1154659d2e51928bccf4b22f14dfe72e937eaa1f3d0ca875489a78e52227fbcff723713b964518ee4a27f442c9685513aa2644fa95ad30d256a479aa37d2ff28de493ca2794889deb4d1c7c48ef521863d0493b8f0f268e315c95893b69e1f3f7c4be84b3252a472c8a09365163600343d3840929ca3c842058acb08a23c3c77a8eff1dce4c1a787cf0f21523bf484e93071f4e3d5c7ad8fab1d5a4ac49f08ed71b0a3bac19b8fc723ca506c98c85392a4a4d44956951126824bec7b793b6a5f73ee47c487d507fe3d0497d91f9294a4ff47898aeb24254d067c48fb9097e4d849a08f41212e45d49ef93e3076e3f749848f131f324da497d5309a4d24c22a52cf2728e609a4a525309a26a4c22790cef524023bfc7739306a4ef3ee47a090c31dea2a1c93b8f210e6e45d4ab78973002a474c8128edaa4ef430c93b897d252a2c6c76d93079f724c1c8c35347a68e3e267c48fb99f723fbc9fe92c11f825184a924fef9fde3c247f9553d8e8e4082a8dd077042e4052821d3df1fb93fbe7f792b128c13fbe7f790432a3654f4a5e8f412a9e43947fe8f75255a3d5c78492b125ea5244a8b92f3232612d491394b3246a0ae43df923f1e124ab4a488d4725624bcc7f79043218654f4a5e91752a9e43947fe8a3b2ad644546b78b172a2a4b5c72e9077202a501486b8e3b1d3e420c9e29342a47f48fca499515288e473c782800d12d24a547b2902122160a4496b945121ae346c7e65043a0863ff478492b12a1a40dc9799514a0633d0485b9030a5eb4ac497992f4a0873fbc8218e2f2aba52cc7848eb51c5a512aaaed2b125e554f6a5e953d25624bcaa5ed4bd1f3a5574a3b8efb1fde3d2c84b954f21ca3d6c7aa8fdd1bb64022a5ecfb925823f049fe94612a495576a3b88df2ab951de7848ff2aabb55747dc952527f93ee67dc92b128c13ee695892f31f7251dca5e8f5f1fde3d04a96956f04da4564aa790e5221e3d8c00a93811ee23dd48b590211f7e39d4a8a8e6b2966460ca5c8e992a164ab4725949116e64cda7afd2b125e63d8ca598e2d1c5e3ff4784944b2a193d8e9589477297a54b47dc841f1df63fbc7a092f32a9e43947b18f5f1ee23c5c8f095030a5a197c6ed801504da467484a916722e2509c7848fef212e3ff4a868f551eb240dc96a90bd2a2952e6a9692b125e651dca5e94b9229e2674aaa8f60a97352e458f94671ec33c247f95555a29e3984a85952d256251dca5e841f2aaa39649589477297a54b420f8efb25e64ab4a488b7323ba49d48c1847929664b5c32f91e0aaab3bec7f78f41212e5552a85cfef1e8254b49589477297a4bcca8592ad2a9e43947b08ee31ec63d7c8b98ed921f65474a62951d21f654b49589477297a4bcca338f091fe55316a5c80d7151e533ca598efb23c24024881852d0cbe376c00a826d298a459c90a9159256e4ccc678910b29ee3ca4a8a5467a29e3fbc7a0954f21ca3ff47b08f631ebe034c77d946712e6376c00a826d22ba459c8b591591d7e4ba495b8b99032a0a7c93b9188aa3b43ec7f78f412a5a4ac4a3b94bd25e6542caa790e51ffa3d847718f6322e63b6410589f5176e533ca5994b901a63beca8e944523c225cc136915d22b24ba40ca816523135434a7b9188aa5b4ac4a3b94bd25e6542c9568fef2a9e43947fe8f611dc63d8c8b98ed922ea54f47a0952d21f6082c4fa8bb7299e52cca5c80d32a3a45444b9801522ba45ac75f92e917320654a26950d299a5452a96d2b125e654f48ba8e611fde3d04a3b94bd2a164ab4aa790e51dc63dd48b98ed92a5a0f844ce853529724edc9059491232e388470c94cf05e23914a6a5197a80e420486b54cda92240cca66552da5624bcca9e8e9922ea39847f78f4128ee52f4956949116e6477493a910b230611e4a5992d7218a197ca964e2d9ffa38a471691971e124f12a3bd4771e123fcaa3bd4771fa245d477d914f1fde3d2c95892f3255a50d476a87f51d3239ac539933716e6524276ad5151eae457c06994b90fea3a6495892ad1eea3b54a488b73235201dc9db90d71e46482aa3bcf0928ed3f467e894cb255a52447f78f4b25624bccaa790e5247654c495892f3247652cc36294cb286a4ab4a488b731cc2267496391a90d9e435aa98d4b9124a5114a9892f329663fbc77d8f4b221e553c8728f751ee240246ed801522964e047df9119298a40649db920aaa6300548b590209fa33c24a3b523ba562) (q (ReplayFast.packedGroup 6 0x3c447ad8f57218a39e49519485232a4bfca998e6b244e3f6459493e7279a41ac9bf940929c252848cc53e795223f6a997c97b1dfe43148688f09291247fc95a853924524f4473c800d231a3b743168a911f1a3e5483490b121aa4cbc7848f5b1eae1e9c24288f9001a05c458d8f4d23ae4f9c4be84b32396436491283ff25da548c51d89ab27c6504c3eb92851dce4c9c8f1532fa7fa3dec93292a3279a4d0492c8f111e1a5214a998fd91cf24a8c97f92271e123d6c7ab8f412846475c2599195244a41ac90387d729422a1c8cc4f7ba3723a544b78f7aa1a3434419091c6a7a3361486c897d1f114c3692c8f111e1a4f8490c85392a6648a49329484a48348cc767d2591e223c2478692192a2654ca7bbc97b1cf22c6c7bb8ecf246651bc9f0853924524904932896f261a431c92e8edd216222ec8f392daa61b49647bb8ecf27c214e4914926524663c2407e947aa4bb46e49849341222a2c5c48493fd1f8a3a540c28e6b285e4cdc92e905d13ea5014109914ea14b1ca48524ecf8b82499491493e10a713dde92c8e79254651bc7bb9341261246e473c9115162e24249fe91951d2a399c31e9073280a49748138ecf1f8d3ddea4c8d23290d526686392ff244e25ec58d8edd2162100c8f392da9f4349647b792351f425264a529259246a131c7bb930d24ca170491993d1265e14e4805908d208e3ffaa4cd49927c214e2a4cd1b9294a496491a922920164994a368dd7211a411c45192331e223c3490c94992a653e867d091ed261a4ef493285c124664f448b794a52372412484688bb20324c4c9fe910520ca2bac7ce8783268a459c86689831df644ec8cc516fa0164f8429c4fa1a37248d46c2932f0a7248a480593bd24ca40649fe906521b21e0a89dc0fd22753dde07e930d24c951be784946ea26b4314a11897d21b24314a11916b002a472c1ff840b132a3224a0b9243001a361489a8f771f4225bc1348fef22dd3e868dc8d85218a508c8b5801523960ffc7a0840b132a39e49868fa125464cbc7e08539150e3b6c8d093bf201640649fe8a3b265944d66c28f411cf245d483293fd261a4b049518fc11df644d286cd2591e223c348c34fa1a3722654644897b246a49949de8fa120ca4ff474a8185203250bc80590690a7243643af8f149eef4bec20589951912505c921909f1d3a131c9868f77246a4b0493293fd01fa173c97690fb14764cbc29c900b117651ac9e591989eef529492c84c71c3a3a746f5840b1912440c73c904f25464cbc97f94871f8214e491380fd20823ddc8b79195211a3974aa69047295d3f0692c947d290e2b0c8cc52c1a37248d4932901920163fbe9978538a61b48a498685389db73bec89aca87083e448a7ccc4b523714c265b991b89e2732a48dc54a5871a46e297dc5e723714d066a391b8a6a323948dc5319839646e27fbc2f523713c764d991b8a4b7431c205925b263648049428cf9126a3c74a094e238cf6407e77d901ea56b3c5495a4eab92125442975ce6925d53ade881853903923adc910900b154a3aaa8fed0bf23f9384674c8e109ff33fe48cc50659e8e548a924ce9b285d479e5f391e6aa335464998542d8ada1e644eb5259aa4a4962aa6ceaf1e1e41d483f954d285a4924832829d1c4553369568f092999481e90392acaa5f54bc9564e43a55a29844948e42a43f3abc90f5557aaae4ab2a64d4c9255949ee9568eaf1fee49ea98fd31f2559394e9568eaf1fee394aa88d51125593f1e86b92aca15742ac9565561aac24ab2aa5d54b2559549675795249d673abc759542b9d5e388a7d0d0d11f42180ca15509d9e864fea79dcf091e753bf6757802b042e3aca956ceaf255942a6543933c9d571b2c7fa4eafa24e3abc75590d6a7db2ca49f64e3b9c765022983d0c70356471a71dce3b2809477e8a591811bf23fc434591d8a35f3d0c8d751fd86ca47f27fccff9059a100c8ef4fcb9c3229847e54eff8ebe0ee48c64f0191ea0cb4780950e9e1f3bdc6a391909f6f4f347848fb6a4ef3bdc6a38e5d20ea330c97192f79d7a502271ed51b1f8939de77b81cb28de3c0c9e6501da6fe4054782901ca93f52847ab8f5b23fe0c74a5890559dee351c82a52eba0d60a749754ef79dee39dca4f533f87d245228b7c65f132a45ba906d20d1c7a4cfa8fecf4f23f94bb69768f3325ed462e7a68d4123164912a27c65f2769479e40e8ee09f134314a114df9a302452c6fc5347a17a3f127dcc97d28753b0e8d28ec325a14a3e7dc928ea6933ee49a44f839f723e0a7ebcfb91fad441e7dc9106a90b3ee4a42527d9f7249f2a6dcfb929b5527ea4f93469f373ee47cd53719f724dc29c2cfb92709474e7dc91d2a76b4ed47c452419f724902815cfb920553a8e7dc8ea29ef33ee47bc4e859f723a128fcd1f91f11423e7dc908ea30f3ee48c35479a8f24d1a951cfb9254546567dc9194a3734d1c77b8e77293d4f1e40592de9e0f058c7834e9791be484a9dbd08523493a9663592de9bef07249094fbd9ba63ef4006938f1e860cb44968df71fb539c67a295029e0f3a547834fb7a3fe5222753c21b25bd41461a892de9c2f533c7ec54f1875a53c2a7ed045062a53f2a0bd4171f1148b6006919d2011449e4ab8e7725593b868cc951329063b5c77094cf224d50b6a16922c9cf707248f74eb188163ac273bcf891cee) (ReplayFast.packedGroup 6 0x437c7fc502ba8de425c7a087f9264625f4259929523964c2c9128171063a495477587e524fa22ec93253efa46a46526ffd259222a107c7d58fa71f8e44a4146952f28f2102c7a98f9d1bfe54649f789730b4a40aaa6bd34124b246e48398e5b226650248e68fc7295e3af4a6b4df5a4b24d0478490ab1bea5022926d3412372453c70e9175209a37b46f5907f249a4b2c899940928063aec664829d1d665056a6b91f0a92f46e483f8e6b292d3a2e8dc93191d163a1ca0a5541a68255028cad25926824654a6d8feb1dbe3d5c7ad8f551e125214a41953328b237ec7ec92a325fe489c73194af232242ac6fa94f129c251bc83991c2a32349649a092ff244e4644a4395251d5a490c7d58f591eb63d5c86f93b523ce4e5c7db904526fe531c7548fc6a08b2a1c7a291751db625cc912831d1b264b7a731d25923724c648c8948725fe489c54395251d5a490c7d58fa71eaa3d6c7ab8f4521be398c92c93411c3641148c894872a4a3ab49218fab1eb23d6c7ab92e321ca0c549da93971f6e4dfca638ea91f8d4b8e8dc93411cba3c24a4491ff25c641548d5946f1e3641cc97b8fc69cc7453c8ba94e129fa51bc9da90731cc6479c76d8973002a4894812831d29b2439c900926f08163b1ca8854c7950e54947568f5b1eae3d145999479147639f496f89731b26173ca634ea9a68249647db937f222a54947569243276a4644a438fab1f4e3d147549129051a54bca3c90c7081628ec9f78e7d23f24b7c6ed8015233a52649a4932f242a4722a4cc40b222a5264a375397950e3d14234924b1f6a0d548ce938f272e45443eb8a3b261d464692c92ff244e3d547ad8f57232252bc9a092ff244e3cbc83a90411eaa3d6c7ab8e1b22be5384691946ea3234d048c894e11a4651ba8afce5d24ef49dc8998fc69e5f49645c78f2ea32b4964a6d8feb1dbe3d5c7ad8f551e125214a41953328b237ec7ec92a3232a2a1c97f922722be3fdc92c92ff244e2a1c78495251d5a490c7ad8f571e8a49c4872822f06ca4ed4a3d904127f2443c92c8f0925fe489c938836528f62a1c7aa8f5b1e8a3bec7ce8d2322ee51bc6ed90971fb9443e8ba910f27f6552c83e80b9259a348c870946f22f21fe42599263201a48943eb8f8f25bd457e8af9479150e3c24a4491ff27c214e4a928ead1f563e9c7ac8f551eb63d5c8878fbd24b24c2473092ff244e2a1c9218f45212e45148bc87f9045e0d94259929522d64ed4a3d9225001a102400a956120821f5c9fd910d25224d547d091a11df648c48918e5921f649d28d0d22923424efc7fb925922f225f49a48a871e8a1fe425992250fae4d8c8a0916b2396439490b90e11dde41bc92c85cb212e440c0a8927d254a402c2eb8cb3265248c2837d2cd20de3edc7ed93e718164fd42a3927c9f7b46e4a3792df282e18f482c8e77222a3ef48d7515fa2ea538477d946f22be348ca3d4fa19cf2505a90bd363279e485c9fa510f9e1252248ff8fab1f4e443a9fcd2591e124bfc913927106ca51ec543800d233a4fe4784948923fe3eac7d3910f001a4a548bc8d2328dd4fe68bb9174a21f430485e90b52a2251bc7638e76a4e32a1c784948923fe54947568f591eaa3d6c7ab8f45228a49c492c8f57228a51bc8878a871eb63d14763921f27f200344b4938f1f423a0c7518d930b9e1f5a938d27122ea39dc85a950f1f7a4b7a938cefb11be3e749388ddb04da3f748ac90a323c93b1ea928ead07d6505a987cf8f18ee4fd2a6dd25929b63fac76f8f571e125214a4494832a6646646fd8fd925464bfc913930f21ca52848ca8f43217e479400692951ff23b1a987cead2a4a505c92c8f09290637ec95192ff244e5214a2c9199261e4964aa1914f1d3a3ab4a9292df1e12520c6fd92a3290a4664a6d90d124b24d0476f8feb290a54cc7ec8d931e12520c6fd92a3291247fca2c8ead2a4a490c7ad8f5721c6430c7a0932309664a548a09225001a52c44ee92eb0b9e4654a3c91d71cda4ed2868cff928dd4c3e98794aeaa87496478e93411dbe3faca4295331fb23ab4a9292df1b263c24a418dfb25464bfc913945923323854a4491ff24864f8429c8f5b1eae536c871930f295e52fc87d8ff928de430c7a0932309664a548e59141001a0ffca5892eb232a475c9da8c53125233f4a3c83510b9e484caa191a1066e4b82a6dd2591e125214a6d9459158646627bbd3411cd21f34a644fa19d5a5494a0b4eab9eae3e9c7d58eab27ed49ee08d9220a57b434c4a092bca3534c248a789dd0b2a44342e793fd2ac206148d451359b0a48a49328e7927fa173c3eb8a87226a466273cce79030a49ea89ad22911764992736cf1d26123e9c7d595611eb63d5c7368e15125244bc93a90dd0d9a0c7277fd1b924b2505c4bd83551dfe4964a0b8e792486440c6448995081644d47d092a328fa521ca2c8d2328dd3bfe77f8f77212e431486892b51eaa3c247ac8e0127a214e4914932f222a2c5c48493fd279a48d4932896f1ef6406492e906920164bfc980922721263f9a7bbd3091eee4f8c88a8b1727fa3a547008ecf261a489c91992ff29761d1492e53e39eee38043df930d24b24f8c98c91b912f646345488bc7072e490445193e11d9e14e49138f051e06453c8ba8ee528da41a4852900aa7c748d4a429458a79b4d0492c8f09291247fc7ac8f0d1eaa))) (q (q (ReplayFast.packedGroup 6 0x430c84b90931eb23d54980929526453a9e86c8fd912fa533c753943a9c7749649a090d50356431c756952524863804a3792331f8a52bc6fa8e3b276a44548f394e508ae4e8476e92de9fab48cc770509ba32a4f8429c92291c023c34788909b1f8a39a47ea949524b24d047348fa71f565284a6490c71f6a45d4756952524863c347848f111ef24d0478e93ef1cd23e9c7d594a12992230c8638fb522ea386470087bf27c214e46c28deb1bda413492692531cf63a4c8f8916d222e4b84a3f8f04a22f4d0492c8f1d27de3c2491395131cd23e9c7d594c91186445c8ba90df27c214e4a44916d1ff24b84769924ea22f496470c8d85249a437c7848e010f7e52249238f05244e3bd4a898ff9249d39ee8dc8ead2a4a490ca4b940728f239ec8fc4f79a1b23a147ec897d0f063de4a9992df2a26508c91990732812481c88b92ad1cd240cca765117a22a51e483293b4a92b4994709945d2a6622ec90c4e139e3a496419f8e191e12520c6fd8f0d1e2222ec89792190f12384ca999495222d49369a091b91bda37ac73492eb20d644cca04924d1f8e3a4c75e9414a94349648dc93411f6a45d470c8e6921be3c247569525248638043df8fa71f563c3478890e528ba52842b2869b0c1237cc8009533244e4ed48f88fd924322b2c6048e93209a3b7c96592472a223a7c78290771dfa3f1c3aa94049f6b37bc9a08f1d27de4964a6b92271c3239a470087bf27c214e47d58fa71e1a3c44a648fe920aa4b847828fb524663d045d38341204225f4259903f230d37be7888f0d28ba54cc90c94d7080648cc86192591e823c44786945d2a663f64756952524861a6c9da8acb21ca441c58d92010ff24a0494a8b1b29ca3bbc8e58d851bde3b5c45d92cf2546527c7778ee70ff24a04259922523963d046c28e071c063b5c91a93df15963d5c7ad93e1063a49f489385391dee427c87d8d8d1a82402c2f38b73225a4b84a3c90d7166654aa9efcd851176499491493e10a71527e9f08539245249949de8acb181249f2967cd8524a61fe494084b30d22438c773922522823d0497f92271dae527c96752479eb23d5c47a924b248e48027dad3412372391c8398f1b28064c767e3817b26393de692c880b12823de2a3fc6bf1186431ca928ead1eb23d5c0c192df10160234a3f93e6a9af4d0478e93ef24b246e47888f0d1e12544ca998fd927c214e4a508fe925c2060c7348fa71f56532446190551d9e3864a6b90df1c021efca448f591eaa3d6c7ab909f066e3ed4782924f212e3d04991897d23964f7c93e8fdd21f639647644fd5a32a49649a08e0121363f1473493e10a7248a478487bf291254947568fab1f4e3c34788914f277a40ac9328fd5232a4d048dc93e10a7248a48159265277a453c86f8ead2a4a490c70087bf1f4e3eac7868f11244e47446f58ded209a5214872945d0aca1a6c3049533276a38c48f88fd91596302476f951120ee546c77e8fc726fe420c782942b1fd6412c9415485a68249648a7922723a239a470087bf1f563e9c7ac8f0d1e223d5c20194c920aa48cc7828ba729ba40c27eacecf2a26528470a95330806532482a8fd911863f549f78f1d1186437c9f085392a4a3ab47ac8f091eae11a447a924b06aa45048de922f188a0a949709201155e49548978c0901ae51e496f84f524253f56782924f174e4c8c4be91cb0b964b7c7ea83e918324a9276fcf111e1a54cc7ec8ead2a4a4b7c40583e92442172c8e593231ff248caa6ec97d0966461c8a0924aa3a34d047348e010f7e54947568fab1f4e3d647868f111eae361490c90d92a6616b4a2e94c920aa431c78292df200f24b49f3502ba68249648a78e691c021efc78494831f563e9c7ac8f0d1e223d5c81592271176361490c90d91d0a401ca99897d0b5a3ceca2e91cd25d64744a6492331e0a419c1a093e7206236747bc502b91763b3a84dd19527c214e491492ff244e536c84d91952372496478e93ef25fe3c44786947d2a663f64784902b28de3bd472f90c3244e3b3c70a90e327c214e4914948923fe3ab4a9292431e821fe4991910712fa472c58d83550b964044a58900b29ba46e49a8925927de4bec9f0853921863d048838b1b2022402c99191cb12fa397c84b8ecf1c2a413486f8ead2a4a490c7aa8f5b213e00449ef92531fba52bc72c818f150a4b2c1558fcb276a4ffc56590e11dde356c7e9927d1fea43ec63c912d1f8d53769de8eb3276a539ca57818f14c244bc4948cfd29ba51e284dd265252f22ec7674eb395963aca7e5cf1d1f953bd69f79195294a489c76793e10a7248a4756952524863c247d58fa71eb63d5c8a78f410ff24c8c4be84b3252a489458d831d29b23bd47909297276a412c849900b1176004432c931f24c940ae92c947d21be3fe27f5cf591eae492c9238e0ea9b74964a3e90df29b649648ca92ff244e3b3c7888f0d28fa54cc7ec90df27c214e49148f091fd63c749f7919524b23c44786947d2a663f64861902b21ca4bfc9138ecf21be4f8429c92291e123fa445d92e124ca060c7a093232136441c8e5803302e249f46c692549fd74ef4991897d252a472c0b885cb24aa1f9475988bb24c9536e7fc946e9d6730247ea4ebba39649f2815d259232a3c44786947d2a663f6497f92271d9e437c9f0853924523c247ad8f57229e45d4815925928fa) (ReplayFast.packedGroup 6 0x4d9458d897b0b960fa4a6f92e4a9a33c24a418f0d1e225344a1d5019a4b246548dc94a51d5a5494a0b946d2216423496f8f092582544c9f085392452490c7d58fa724ca3b9480c902f246651e4a8890c31e9a3ee444293e928c64a5477f93b49f733c24a418f0d1e22361490c90d91f72533a9d4d4a525f6412470e8deb211a375c74e865928c6275c895942d18ba3a449d48e72a3bf496478494831e1a3d547888f5b1b0a48649c294cf1ea63bec9184e179b323f1a7a2d4cf1e8a55baa1dd43b1c2d3ac658b8eb0a3fb380488a90ab23fa3f12a49d25928fa38047848f5721ca524c7e290bf23c9410e7aa8f5b20854b0675695252582505a79acfc528dd4b067888f0d2a6648648cc8f5725823cd45f991df2372131c7008e571e9e3d2c7a9943728f2417c83f94571f8a18f4a3751dfa3be0d9485f91e51df24ae28efd1991e223c34a998fd924324b0479a91df23724c245f990931d5a549496f8e9d24863eac7d393932a22431ca72880b276a5254a3c8e670c7a558480751df9d5a549496f8ea707d22fcc700946f1f8a41fca1b8e5d1cd645d4a3c867b1df628248a44f35a32a3c44786953324324f8429c92291c0249942e08f351cae3d3c7a5943728de41fc7e24f35a32a46e4756952524863c4478695331fb23e9c7d593e10a7248a4932902f2a2253949da90d50356431c8498f351bb6005481293271dda356c8ef90a89e6b46548dc8ead2a4a490c7888f0d2a663f647d38fab27c214e49149265205e5444a7293b521aa06ac863909325be3cd41b2917723723ab4a929243276a3e9c7d5902f2a2243540d590c71e223c34a9992190b82424c96f8fd91c023d647aa8f5b1eae2c6c22b9453271e4e849d1946f1dba3f1490e907f0b4a50dc8908e5d1f2a46a28bbd3271dda3b9c6ad90a923be1c3c32d8edd22ee487279ad0c71eb23d5496d81fb262e3cd4543933ca15346e497d919527c214e491492650b2a3e9c7d5902f2a224354756952525be3c4478695332432131c74e8e1d1fb23d6c7ab91750ada44d48828df90d4d539686a90c721263d647aa881d29ca2c6c0fd919d262e3cb479a90a8a5834fbc8ca91b9294a3ab4a9292df23323c4478695331fb248649f085392452490c7d58fa7201651b488592c1237251b48858ead2a4a4b7c8cc8f111e1a54cc7ec924307d249ec8dc94a527de3ab4a9292df1e223c34a998fd907d243d4a36910b211a486482484c71bd2466487193e11f563e9c32c953928c64c7c895951118ba43f47398ff5194618b46ad93af22c61bbc05e863d23d651e42ee9220a4f74ed440e811b159649ec2e5923d22aa4ffc73e8ee71e624a22960d265258240bc44294792a22518c7a993b5103a28ec77f919d266150de92c91952372426c70393e10a7248a47569525248638047d58fa7286e436c8ca9259286e424c84d8e0727c214e49148e010f7e3c24a4495251d5a3c347888e0f232a4964a1b90932136381c7028e1d1bda37ac9f0853924523ab4a9292431f563e9c7ac8f0d1eaa3c44939951121aa42648dc8fa71f56381c939951121aa06ac8358ead2a4a490c7008f591eaa170471d946f246653f49da91e729ca07ec22b901727424b7c8fc925d1db94266932909923724d040d5906b2a4a3ab4a0392df280649649a0880b21aa3c347888b1b08ae47ac84793a107d23b749529115073e4dfc8ba5403a0224394a0191332812415414e8fc71d2647c284cd09923f1383e70793411c3a3eac7d38efd25f62fcc8498ead2a4a490c86a935f25be47e44058e9d1d7a0fa47c18b1b03f6115c8f593a124424a9489090fb073e18b42b691051bf13e0e5f990931d5a54949218e010f7e3c24a449327202223d47829227249e479c8398df527693bf6a8894c921ca3bf2707d2650b82493c9198f052a2654cc7ec88f51c1e06ac9938457273e4b7c04692c29c1f4d048dc90931d5a54949218fab1f4e3d647aa9511299240bc87291f91c1e405c0fd50db9f8a51f4a3791990b82499486d925923724c645f98f111e1a51f4a998fd921263ab4a92924321aa4d7c96f91f910160fa474e949528f218f4a17905d24de439c7c18f031f1645d27c1d2591e223c34a3e95331fb2438c784948923fe52c47db914111ea311499350dbaa224e4c8fc90db26bd3e2e33d8efb22913af678490d9141607ec3879327224218b4548941ea6bf49648498f591e1a3d547889099a1324d7c8e992f0a3e347c475e8f8aa4e74d048ca91b927c214e491495251d5a3eac7d391132992439477e9265205e505a77ed2592372424c756952524863d647868f091eaa3c445f99011163607ec847901725be47e49c9908528e648cca2b94791dc2442ca4a5437a3724d0484d8e1d1bd637a48718f091d5a54949218e010f7e3e9c7d594892172431ca8894372a4a3ab47b792dea86f47e4a03902f27261bbca37924f04e217e47e28f05286e3bf49bf535f97e6424c7ac8f55213232cc80b92f125aa07ec9af817d264e49cc8ec549587d2177491085cb021248f48aa9205264e3b9c9964ea79e12520ca928ead1e1a3c4475391b924b23e9c7d5949524b2430c84b90931eb23c347aa8f1121aa4bc498091d3252a4c8aa4ad51121862fcc756952524863c24a4a90db25be47e41f4929f098e4a548e59473163605c493e947920223e0c6a09254a92b)) (q (ReplayFast.packedGroup 6 0x436432d841312d225f40fd8ead2a4a490c8fc8e9d25be4b047008fa71f5640845f9909321aa202c75e5021aa2240848dc84c7272651cc91994791e9a54f2810d0211cae404487294c91e863f12810d02123724d047cc93ef1f4e3eaca88908517e63ab4a9292431c024f847ab8e651d8e41eca1790f120224394a648fc523ae4fec9da9115252246945048933254a18ec7fa5021a482086c81054d1a4ca090c81794d12a2206ac86a8edd2602497484b8f2d276a4904a498e651c253bb68ca91b91d5a549492191f91d3a4b7c9f0853924523eac7d38d85098e53449328eed2216202ca1790852a213bb697d91b91dda47ac9c792951d5a549492191f91b0a131c74e92df2582386486f8e0117e60fa494f92a524420e7c87d91751de615b48828ec91e3a4b0472f8bf31b0a424c70c8e011eae3cb48578e8903f6115c6228df922b2356c9e790dd225e43946f7840323ca3cd2764cec92372131c84992c11c023eac7d38f591eaa3d6c7ab81fb08ae4c5c8ac906921aa515ca888bcd272651e4919946f1e8e535c7e293990d464fea764d0111d1243947a18ec91f8a536a776d1951b0a4f8429c922916360e5c5e38eed1e6e42bc80c926525f64fbc7569525248647e46c284c71d3a4b7c84992c11c324f8429c8bf3264e356c7f891d920720e7c882856d285a082c970921128f13bb68dc919512562c6c7569525248647e46c284c725be424c9f0853924523eac7d38f591eaa3d6c7ab930120d24354a2b9511179a40bca3c926517e60fa499388f51dda3b9c6ad941b0b9e3d1c9c58b130fad534645d92c09d133c749f78d9317e6424c96093e10a723d6c7ab9011264e43947738fe90fae1bf4970501991764b069f79195237249649f08539245254947568fab1f4e3c347848f111eae4b04a89901920163a2491990972186534496f8fb924b2430c84b90931eb23c347aa8f1121aa31ac96a93011d0a4a549f64fb9aa2240bc9328bf304363ee42638ea728e63d24a3c902112fa4a548e59187163600342e58b2925724fec8e48dfd0d46410aa68cead2a4a505a744cead2a4a505c9f7919523724f8429c92291d12499480c900b17e6534472390932a4a3ab47d58fa71d3a4b7c9348e1d098e4e4ca17951120ba417c8349089218e202c7e38ebd07d25254849880b17e6431c75e83e921d23ab4a9292431eb23d54733943725ca4c5c796933721f61fd491093b50b964c14a2d52e5a612202c86381fb0b5a104c593870f25ca3b7487d9552a92b51e4a4a91eb244207248ba8e5b1d1549a69f7919524b24c6474e93e10a7248a474492652032402c5f994d11e124b04a89922728fa3ab4a9292431c021efca418fab1f4e3c347888d852432436484794cf03f625a420989a90cb649a48dc8ead2a4a4b7c5f985dd141249aca4a90f1259149a6a3c8e6724d24c248fe900ea4d34ed440e811b202242fc85c90c724d23c14a88931b236a1ca48ba5337a6124cdc76291dc9d134fbc8dc925926124d049f085392032402c84992c128fa3ab4a9292431c023eac7d38f591e1a3d547888e891dca090c81785c125be41a484495111b0a3f1c86381ab21b2474c4b4870f25e23b74796911524ba3ecc9da921f29263c6c7e24e899d5a5494a0b54d1a32a4f8429c92292a4a3ab4a68925927de4bec9f085392032402c7d38fab1d8e544486a81ab218e442c8749093258251f4756952524864d7c96f91f91d3a3a2431e94791d7a36141f48e1d292a47ac91090fb1a8207249da91750ada173c88288bd273a3f1c3168a91260e4d0470087bf1e12522488a954b203a3f12983cdf90e1e4c1aa68d2651146505aa4ad0931f4e3eaca8890c703563ab4a9290d525be3af4a4a8f09163605c44bd9011260e552c58b9254a03349648dc92c128fa3c24a8995251d5a4b7ca0b946d2032534484b90a3215a42bc919863d28f23e9c7d58ec72a22230c8858f6f21fe380475e83e908ba248c8ef939123d6488495281c92195477e9a08b1b12f64b6c76e90e5222a552ca048fc4a9a346e492c8ead2a4a505ca36910b1bae4b7c7b790ff1e124b04a898fab1f4e3c3478894d1237249647569525282e51b488592df1ede43fc78492c12a26520c7d58fa71e1a3c448ef925923723ab4a92941728da442c96f8f6f21fe3c24960951324863eac7d393651e663e742e793a9276a350456592a724b23c347888d41162e4bb41ff8be526da48f49b89383242a482497252a7aa224e4c91990c327d2315c4be92a7268a432a9b2d1b927de4bec92c8e1d1d5a5494a0b946d2216375c74e92df1e124b04a89924327c214e47d58fa71e1a3c449b291b9294a49647569525282e51b488592df1e124b04a8992431f563e9c7868f11281a46e492c81c91d5a5494a0b946d22164b7c78494831e1a3d547888f5b1186537c0e4910b0212481490954dfa4d648846b183e9270a3f649188f53299d5036a8893932a7248cc9da90c31e9a4fa45658dfd12fa2ca48c353658b9e3d1c9b291b9294a51b488593932a7248cc9da90c327d23504a065365aa22431c461921125c250b432c93b51a822c5c95991bf07fe1e0c8589371292a410a8efcd85243243648e994cf12fa104c21a85dd1ea640849198ec72a22230c93590cb1f3a477aa68d47928e618f4a889233118653444be84b3252a472c9a291872282) (ReplayFast.packedGroup 6 0x3b0e7618e169d6f46548dc8f9927de36149f0853924524b049de95251d5a3b1c83d92df282e381c8428f73285e51e472c8e9b03923d1c2e78a0925663f1c5f28ec3242a3ada968d25926324fbc7cc92c1229e38043df952527c23ab47ac8f0d1e123c447ab90d91fb225f42d695332a26489c94092331d8e41ec72d926f1e06505c8738f052586421402c8fdb1fea444449992d0a5035494756928118ae4b7a7cbd1951f4e3eaca8893c711864f8429c922925824ef4a928ead1eb23c247ab8f97232a46e46c2941f1f4e3eaca888ead2a4a42748ca90e51f4e3eaca8888c31d5a549492193b527c214e491492c1277a3c2492a919527de4c249f0853924524b049de914f1d5a54949218fab1f4e43ec0e486bf28f24b84ab08e6121aa4fbc8ca8f131f4e3eac9f0853924524b049de81c928f2558435f92e121f6416c0938ac7207a3f1a82dd19520ba230c9f0853924524b049de8ead2a4a490c82d93ef23723c4c9f085391f563e9c87d81c90d7e51e497094652ac23f1c52c9002a0b747bc96f91f91016416c878826924d6361486c8412a0b752949f792591d5a549446193e125be202c82d905d1e1a3c44895931321fa31747fa863b244255142e58d5b26e15516a928ead25be202c31692212a8a458a86ac99d201649d486a8e9526be47e292ad2df101649548ca8fa71f56544446193e10a7248a496093bd1eae499c8ca91b91e863e9c7d5951127c214e491493bd229e3ab4a9292431e123d5c8f792df23f2202c6fd8d8507d2364c91085cb23964dac982926d27f6445490f8e9520b239b47ea5255a5ba05c44bd840924aa3bec99f90d908261e0c91092131f2648748c6509da5be465446193e10a7248a496093bd1f563e9c7ad8f57101642741f48d9325f2172c2098109247a4dac9d093a31e424b6c8588edd22423e343eb8f431e8e487284ed2591c021efc7868f091e2243647ec81fb12fa1c3ca9992db2846544c8589227246644848368a911e09507e7d38fab2a22230c756952524864ed49f0853924524b049de914f1c023d5ca0f8f6f07d2364c8fc92f90b9604248e5936b260a48149d193231bee51e484e919523724454756952524864ed49f0853924524b049de914f1f563e9c7848f5728f2487474a90591e86499c91991e51dc24394736509daac2398482c923328de37d484e8fc4a83f549475692de9f2f436450581fb0b5a104c38792f925be3e5c7c9863b1fb64484a0f90b1264d4f1ea928ead278d4b7692c8f0d1e2247ac96e908e9bf749647a1914f1e12520c6fd8fa71f563c347888f5721b23f644be89692a66533ca1193fb2a2648cc90f863d1ca54b069f79195294a3c749f0853924523ab4a9292431f4e3eac9608e1921be3bb48058e4d27ee36146f58ded2092004445d92650806494c7f4905d2a724fbc8ca94a527ee4f8429c92292582437c776900b1b0a22ec9328fe920ba00448248e4d21c63e9c7d59109159632049cf90712a223aac79589091ba6128c8ac9105204a48249b08c0724b642c496d539fa4b2465496093f71b0a4f8429c90df08063c24a449229117649947268f5719023f5c9278acb1c021efca928ead1e0a23d49008457273e4b0c04692deaa734ed462986592a7244ac989931f21ee3f2462e90e51ce652fca1f53f7a7de49649848e4d27c214e496090df1dda402c756952524863c347848f111eae43647ec89692a66544c9fb91b91e3a3c4c7868f111fb254cc86c89691c323eac7d38f5718a6539c32c8f3b1c863d0ca3c93fb222a552c5cd920ca7ef4ed464091d71d564fdc72b8f491ea2445491994791d8e38427f4d4a51e3a4fbc97d92591c9a4f8429c92c121be3bb48058e191d5a54949218fa71f5636146f58ded2092004420192531fd24fbc8dc92c11b0a4f8429c90df1dda402c0088e4d2a4a3ab47ab8acb1902471492c93ef2372529478492c11b0a437c9f085391dda402c92984031c9a3d5c6408fd7246652bca44924f2212004482490f521c638043df90e111ea356c7828ff529b2422c9a88a8518f24aac7e9905323723864a928ead1cbe505c1559406a1173f1c2e1908b1d724aa43658f2aa9b33d6c7ab8f4323ae47dca6c51c5a402115c8ac91d71d563d44a3c9473282d3fa69da8c530cb254e498f95111f92439487b94bf1fd24714a5792e1276248cc0c18e911e922e9ca24948d0d7e3aea87bd2591f4e3eaca888e1922ea43dc84b8f49174e52346fe897d23963bc4985927ca1ef49647898f1d22ea3e9c7d595251d5a3d5c91994af1c8651e490f8f9d03924b7c907c5cf241d3f2692c8f131e3a4fbc7d38fab2a224f847ab8fd7246652bc7218a6128f2487c7e494bf09ea4fdc7fa9175001a2a940e490f69c9b49648ca93ef26a24f8429c92c121be48a47848ead2a4a490ca448e011e1a3c4484d8e4d20fe39bc840905320ae3f147e392ff28fa536c91395331d9e4a5ca578fd924ca100c9278ef5031e33bc7e593b529a2438447a8d5b1f6e3fd463c92aaa9a34964565920116363d0488350dfa4b2437c70090c3217e426c83f8fc528fa3fe4a374eedaa4a3ab47768f6f25bd3bb692c91952372424c96093e10a7248a47569525248638047d58fa71eb23c347aa8f1125be47e477690d9211e3f644b4870f2a6651f4a68925926823c347888eed1fb254cca3e8f092a26)))) (q (q (ReplayFast.packedGroup 6 0x14e491490e324ca4b049de8ead2a4a490c7848f571b0a3acc8ca8d851e8a4f8429c922921c6499496093bd1e1253748d39323246622ec7704eb39d6642fc7a191d7001a4a5499192332a263e7c96f91f9154e42144b78f27285e51e472c8aeb1ade483a7efd2591e8a522497f8fa71f5655bca888f0d1e123c447ab90d91fb225f44b495332a2648cc8618f411fbe475c1a08eb2aadf3d148ca925927c214e491490e324ca4b049de8f091c021efc7868f112ade493c8ca92590816431c9f085392452438c93292c1229e3c247008f0d1e223d5c74591ff23ce465492c934123fe3804960914f1d16431c9f085392452438c93293bd1e1a3c247889295211e4c8c91995132056465492c8f111e1a423c6c2840b218e4f8429c922921c64994a928ead1eae3d0c8eb8dd324123e7c832502b9f8a4154815937f21ca3b84a638dfea3cf00344bd8ea5248248cca8995331fb2479c758947921ea3f147a191d6a3cf54947569064a49f522478294dd1f5e490491995132a663f648d388bb233155be8ca93e10a7248a4871926525824ef478492ff28de489c7a08ea51d9e523445d916b1dc20054ab74f45a32a4f8429c922921c6499496085c11b0a43646ed8f1124324ef478494831e1a20847a24faf9e820d047528faea9bb49647ac8f0d1e223d5ca6e5489a32a49649f085392452438c93292c1277a3c24a448f0d1e22489c9278ecf2a2622eca9991e720c63b82752d5251d5a3a92832d2df20ca3ab4a92924325be47e476e90691ef541962d294789f3f465492c8f111e1a423c6c293e10a7248a4871926525824ef47aa8f5b1f3e3bec45d9198a3ff465492c8e012582453c745840b218e4f8429c922921c649949de8ead2a4a490c7868f111eae47fc94a91bd211e4c8c8328d85246651e487a8fc51e86475c6e99209238e41a48698f7b23f147fea928ead1dfe4b7a87ad19526824f8429c922921c6499496093bd229e3c2482a902b26fe43947708b331bfd438e8ca93ef294a4f8429c922925824ef48a790e31d5a54949218e010f7e3e9c7d58f0929123d647ab90f523fe44245658c0921724af48ca931924b242e48ff8acb27c214e491492c1277a453c70087bf2a4a3ab47ac8f0d1e123c447ab91131d8e41ec72d926f1d6e3c0c96f90e721b23f642d684132a66544c9138f051fb63e4c7c392f8a22746549a0911323fe2b2c9f0853924524b049de914f1e12520c7008fab1f4e3c347889281220e491c85c91ff15963d5c7a18c8123ae3c0486c8968a48f3f1483f8e5d2992426c872924721b23f646ed8e71299d441e92c9281217247fc70087bf1e1252247868f111eae3acc7a19107232a496485c91ff27c214e491492c1277a3c347888f571e8632048eb800d12d2374c8f591812296409484793ef1f3241c45658539205248048058d5b1dde421c7fa92f90d96286c89f5107a3ae3c14006924f220e423a95ed511278e4af46c291ef25be47e41f492dd25f20d545e387a70b96042492591cb240a4c8c909947920be4a049278f052576402c846904904d23cac8828e8b2636439464090551f894af68ca925926324f1c9f0853924524ef48a78ead2a4a490c70087bf1eb23c347848f111eae43647428fd912fa16b43c192bd2a664b7c8fc95132846484c913923328f218f478190071e093a2e9a0911512124dfc7e252bb8e524aea82fd1b91d2a453c730904d0c7a381ca178e0320ba417c7454eb3a32a4d0492c911327c214e491492c1277a453c70087bf1e1252247d58fa71e1a3c447e2907f1cba5324894909b21ca3c14913924f2a263b84a9990639df6418c7ec5281a32a496485c91ff27c214e491492c1277a3c34788947d28de54cc9408fd912fa472c2e58eb2a2534d048898fab1f4e44a285cd3412582453c7848e010f7e52247d58fa7218642fc85c90c72a223c7498c92591f4e3eac863951121724b048a78e010f7e3c347848f111d8e3adc7818fd91e0a54cc91395129e3b493ca378f051f8a44a6a8d937f2a5f44a4a9751ffa6324b048a78f09291247fc7569525248638047d58fa7276a3c7483390c3217e42e48639511283e3b1c72d926f1cee037caa08fc49e3b465492c93ef1e3a3ab4a929243276a4f8429c922925824ef48a790e31e1252248ff8e010f7e3d647ab8f9725a2361475b8e1720ee41c493393231e821fe494784b31c46450492594b11e0a3f149138fd72a263b848728ed31cbe38549708cfd2a51499e8ca93ef1e3a36149f0853924524b049de914f1e1238043df94891eb23d5c919924f28de3f147829267249623d42348ee106aa450472f8e15245e128c970950f19fa2abc872912e9c2f46549f78ead2a4a490c9da8f971c2e4b449f0853924524b049de91a5221649fc756952524863a1c9af91f8a4ff49fc8818b9b1266402c7fa9093073e2a946ad9143254949fe8ca8f9922164f8429c9229277a5494756927f25be505c88883e91b262f34a3c85cf253a37da8d2cead2a4a505c7cc8f971d5a549492193b5210a46947cc93ef1d5a549492193b51f2e4b4496f8d9307d242149f085391f563c248818b9b162a24cc80591611fea424c8888d5b264e2c6c622922f24ae4d849f991daa34b3b0c8d2541fa6823c2470087bf2912493ca378f05227a3f1270bcc631c2d4d7e9f793e10a7241a4843935f2015) (q (ReplayFast.packedGroup 6 0x520c7008f0d1e223b1c90c953328fa54347e2939317d63c3c79d8e291c5654fa9c9cec71b0a43643c186a701063ab4a9292df1f563e9c7848f5b1eae45d49c98e672a2251e47a385cf0b4a02dc74b921308be4fc2763d1951d5a549496f90e327c214e49148f091f563e9c7868f111eb63d5c2e092651d8e54449e390851a4649648ca934127c214e49148ead2a4a505c2e0926525be3c447868f0921c65434a998fd907d238047cc94871f8a41cc72d8fa71f563b1ca8893c71c0e490c7018e051ff24c6431e8e8728f23d4c2ee8f1b23724fbca5290731c8e41fc94193c71d5a549492193e10a7237ac8729331002a485491091030cbe1e449da8f1f201537ae9a090731cb637b46f59055239a5024a1e91f09e373f1c78d8163202a4394aa09115276a546432f8f3d22914c668ca9259263246e47888f0d1e12438ca8695331fb238047cc94871f8a41cca3d92271f4e3eac763951127c214e49148ead2a4a505c2e092651c0e4b7c3df8f031e0a42ec9378355233a422492c93411e12438ca868ff91e223c34a998fd91c023e64a438fc520e6396c78d81631e0e4054872954128f2492475792b11d9a51d2924cf53266142267e39089249142168ba8e6728f2348ca8695331e8e173c6fb8fd907fe364c9b589dc9d8f46e492c93411d5a5494a0b8e071f32438c7008ec727264214a178d231d36521c71e8fc69f334c6492c90e31e123ab4a9292431c021efc7d58fa71f3242d48609511236a54947568f6f25bd46d68fc9393236a3c149138ecf1a4651ea7ccd259232a3e648ba93e10a7248a4a928ead1f563e9c7868f1125be399ca3c8f511f3a4e4ca88921f2582169400691bd211e49146c281c90b8249929c9d1b9232a399ca3c8ead2a4a505c96f9175229e4f8429c9229205e4e4c9328d851412072486c87832425399e8dc914f1d5a5494a0b8e9d22ea3eac7d3863d1cce47048dc93ef2632465492c8ead2a4a505c8a7863d20ba399c70693e10a7251b4805917521c648a478494831e1a3e2ca99950d1906348c51292651b0a3e6ca678791073e4f1c2e5926a9f174fbc8dc91951d5a5494a0b914f0c7a4f8429c946d20164b7c8ba90e324523c247888fd924321704691840324ca54348cc8791278e0fa47c551c1aa2251cc5348dcd23824cdc7e3526b8cf649aa82ed1b91d3a438c7868f091e22417483c942f2a1a131ca564f99a372438c70087bf2a4a3ab47d58fa71eb23c447ab8f991fb2486485f905d20f641e48369511291e489c78292df282e023470393e72282128c960905f0c7a515a85fd1b9232a42fc7888f9924323f649f085392452507c93295251d5a4b7ca0b91eb27263dcc7fc93bd28f23d3c2ee85cf1f3a388c50492e7256547ae8ca8f111f3248647569525282e4f8429c9229283e49947ec92df07d242fc7d58fa72a2247ac8ca91b927de4f8429c9229283e49947d38fab2a224f1c7569525282e4b7c7888f992432396c1aa914109464b0482f863d1d2a409ca368fc720164cdc3c890fb25b947ae937863d28f2487c9608f51001a47ac9c891bd278e3dbc7fc85dd25ba491499987911f3a432a937d3191cb6438c70087bf1eb23d5c781926f1a46439ca4793e71e0a489a960cf5728f2487c96050bf9e223e6490c90e31e12348ca864f99a1c63c3478495332a1a3e646918d849f333c248718f0d2a66543475695252486520c7ab90d90b5a25a451294cf1e9e4fec8eb93b51f32445478490e32a1a41e4a928ead282e42fc05c8ec7276d42fe92c93191d5a5494a0b92df1e12438ca8690792a26489c72d8e010f7e3eac7d38f591eae544490f863d1e0649bc85f8f04a5833d449fd50bfa1ce4f9aa0fd0e31e1a3c2478885c1243254cc641950ca1c7465492c93e10a7248a47008f0d1e22438c932941f0b824864a99947d217e46549a092c11f4e3eac7569525229e4f8429c922921c649949218fdf276a3e84a3c8f47283e17046c290d912d23c3478892192a66524c72d90732156502285fcfc5217e46549f085392452438c93292c1229e507c2e08d8521b225a478892191f4e3eac75695251e12520c9218fdf276a3e84a3c8f471e1a3d5c8f283651042533aa0fd41f217e46549919259232a3c2497f95131e8a4b047d38fab1d5a54948a793e10a7248a4871926524863f7c9da8fa128f23d1c7ad8f57001a4e3c7cf92df23f2364c89a5323a5823e9c7d58ead2a4a453c9f085392452438c93292431fbe4ed47d094791e8e3d5c8f2919525fe3d146c293e10a7248a487192651e120d9445d8ee0a83f4654784941f232a4bfc7a28d8525823e9c7d58ead2a4a3c248a793e10a7248a4871926524863f7c9da8fa128f23d1c9de8f9d1eaa3d6c84b932312fa3f7477d88bb1dc1507ea3792ff1e8a3ab4a9292431fbe4ed49f0853924524b049de914f1c023f14a0f907f234e426c77052ffa32a4fbc9a08f991e8a4b047d38fab1d5a54948a793e10a7248a4871926524863f7c9da8fa128f23d1c70087bf1eae489c91992ff21864c8c94a94dd1636003478293c1227a3f149fd91152a9641c4a4d94169e8b465492c92c11f4e3eac75695251e12453c9f085392452438c93292431fbe4ed47d094791e8e3c3478890d91fb225f4a9995132466430c82893e89fbf3f7c8ca925923723d14a4492ff1f4e3eacab7951127c2) (ReplayFast.packedGroup 6 0x4dbc9b89009206a388c77f5333a6824fec99990751eb23bec7cc8ead2a4a490c7d58fa71eaa3d6c6fa925926824fec99990751eb23bec7d58fa71e1a3d547888f5b212e3d2c9c28f591eaa3d6c7ab94e1232a361499993e10a7248a491893411eb23d2c9fd933320ea3bec756952524863eac7d3867b251e540c89190e51dd23924a649207222a42ac752947923164ed2918c0fd24c94e169c28fd9246254cc7ce94792aae2e3c6618f3a9beb48cc6fa8f2f276a53249039409083e51e488a8f9d1ea644a4a9183ff237a4dcc85190af25be46fc32f8efea253549475685a525bd3c1678291292a21462e7ce918aa51f49647ac8f4b2a4a3ab49478b2925bd4cce92c93411eb23bec9fd8f9921c63c2470087bf1f563e9c7868f1128f6543491392332a663f6499992591e223c3478490e32a1a54cc7ec8f591f3251ec9198f4b212e3bec7aa8f5b1d4a52344be93531db54ccea8893331cba44a4a648f0521ca42dc90d5333a4b23c447868f0921c65434a998fd91f3251ec9198f551eb63d5ca704f59a4b24d049fd8f9921c63c2470087bf2a4a3ab47d58fa71eb23c347888f572666453c72e8f4126824ccc8a7948327f63974820907515863c3c8cc8f3b1c36330c93b5483a7f63e648718f09290638043df8fab1f4e3c347888d8524323b3c92090d92a66533c913897d2a1a51747bb8faf20aa3c127a0d47b2a1a489c919953323323d047ec930b0ff2532482a8ea5218a3c14a4684b322824f9c96f5333a7f63e648718f09290654947568fab1f4e3c34788933324b246549a093fb1f32438c9f0853924523c2470087bf1f563e9c7868f111cd246546f68f9927c214e49148f09290654947568f0d1eaa3c447ad80fd1586499477092bf24663f6484b8f410ff245ac96f4e69a8f6543491392332a6646647ec8e69261622eca649265218a494c7ff93c525d63c141078f412a4a3ab496f92591f323c24871947b24663c44786950d2a663f6484b8f551eb645aa999cd852432490486c9533299e25f4a868f771d4a3e2496f530ba7f6438c78485650c124f147ff516b87d2086c8db897d239645ac98585cb2666358c47e9230a7f749647cc90e31e1238049fd9241246651bca3d8fc52a263d3c5618ee0aa273ab4a9292df24b246547888f0d1e123e649fd92332a2654cc7ec90e328f649049f0853924523d6c7ab92911dc2466c8ca92591f324fec9198f091d5a54949218f6f23f24a447708f111e1a544ca998fd927c214e491490e328f6380492090c101fa49942638e1d1ea251e474a946f1f8a2a1c84f94a32372465492c8f111e1a3c247cc93fb2466544ca998fd91b263ab4a9292431ede47e49488ee1150e4f8429c922921c651ec92090c101fa49947d38fab1ea251e426394732a224f1c7ad8f5712e6005491292091f1a1f5aa51d4a325f64c243fa856d29f222f47e354a3a76a08bca51519ba2ea03f45438d9324ca0c748cd8e22a18349648dc91951f324fec9198f091d5a54949218f6f23f24a447708f111e1a544ca998fd91c0251bc7e28f5128f24f8429c92291f563e9c7ab93bd1df6430492c91951e223c347848f992466544ca998fd91b262a1c9f0853924524ef4756952524863dbc8fc92411eb63d5c878896f24ca0fa433d8e2312e6005491292150fae3e1499950c1a8e654448608e791df6364c54390e31eb23c247ab83e90cf6388c9e38973229245049ac93cf121a4f9c8a64e79a4ca39e49da841f045e48b48eb5291a4b23c248718f9927f648cca3d8ac324814fee8ca91b91ea251e487193e10a7248a47569525248638047d58fa71e123d5c9fd92911b0a4fa492c92911b0a4fec8718e011e923f14a3e9487158646629f4d3e91ede47e47e08fc5217a4a348b58e4f253e3a949328f272a213f066c290e31f814fa6756952525bd4a4692c93fb21c638047868f091e223d5c9c28fd92a6651f47e290bd1e924a329fdd2591ea23e9c7d58e011e1a3c447ab8f4b27f646548dc8f5128f24f8429c92291d5a54949218fab1f4e36149488ea52a224fa47b7821b23f23c9c93253e9aa4a3ab496f52919e963d44a928ead1db646dc59492dea7f743647ec897d12d2196ca99947d1f8a42f49fd91d725223a949f44edba8f23ab4a9292df232a3ab4a9292431ede47e4594916b002a4a544bd84b3244a36147a593e10a7248a47d58fa71eaa3d6c7ab94e1150e1f5c7c693bd1c463b6c9328e7927693e369f79309237246549f085390dfa4b847c68e611d5a54949218f6f23f248a47d58fa7098e2edca9594732ac24c2488685cf23664ff2ab0d1152ac25444932944f23193d46a928ead1eb63d5c7a892df1e9a41442e78c5728464de473f8a8722c94de6a928ead1e9a41447a890e31e1238047ab8d851f823f1485e9378a8474964a928ead1e9a414496f8e011e1a3c4486c8fd912fa54cca11934728f93d3675695251ea24b7c92c91951e223c347848f992466544ca998fd921c651ec92093e10a7248a47ad8f571e9a03f493293eb1b26173c77085dd150e1f5c9128973058e4cb280fd2591e223c3478495132a663f647ad8f5727d6364c2e787d7150e3b826fbc1c91bee4b9c80f4f4da32a282407e92649ea33e647008f511e9a3cd29f5d2591e12438ca3d8ac31d9d4de69bc93ea9d8f2ccc1468fc69f3349647cc90e31e12))) (q (q (ReplayFast.packedGroup 4 0x387482693fb22ea397483f8fab1f4e5444a97951b263953368ca93e10a7248a47ac93bd22ea4fec8718f09299a5432921d195237249649a093e10a7248a47ac93bd1d5a54949218f6f23f23a7482793fb22ea397483f8f9921c63c246c28e1d259605eca9091b9232a3d648ba93e10a7248a49de8ead2a4a490c7b791f91d3a4fec72e904f20fe361470e92cb02f654bca4692591f323c3478891cb26d64dc480f8d93236e48caa46c6751b56173ca4691b9232a4fbc97d93411eb245d49f0853924524ef4756952524863dbc8fc8e9d27f63974827907f1b0a3874965817b2a5e43142638d9321de438c70087bf1f563c247ad8f571f1212cc94a9141244a05c43eb8a871dd63b9c19b91e326d24b84a1691050c5a4b0ca09913d26fe4ed488a8eff0cbe4a127c4cf5922ea4fec70087bf1f563e9c7c490311e095236a4692270966489480f5521a46651ec7979520aa5f4d049fd8f5922ea39747d58fa72a22546ca97919e9eb346e48ca925927f64f8429c92292a4a3ab47d58fa71e1a3c447ac93331cae3974735914f28f24b7ca0b92132a2240bc9328a091bee3a5c9028e84a4273ab4a9293fb266639aca3c8f5925be237c894921324b24fec9998e6b28f244a475695251eb2395c96f88df1df643bc8718f091e1a3c441ff91bd22aa) (ReplayFast.packedGroup 2 0x39747cc90e31e1251e474c949702f60f84a029309232a3d648ba93e10a7248a49de8f111e1a5334a999219209a4fec70e949707c23a648dc8e5d22164f1c8ee89f524c95016a028ec727f55016a02927520ea082ca3d919924663b6c73f51b9a32a4d048dc93e10a7248a47ac93bd1e223c34a6695332432)) (q (ReplayFast.packedGroup 1 0x3d1c8dc91291e223c34a6695331fb23ab4a92924325bd46568ca9341261249649f0853924523d649de8f111e1a5334a9992191c3a41347ec93fb22ea) (ReplayFast.packedGroup 0 0x232a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000080080001000010000000040040000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000080080001000010000000040040000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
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
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [9,34,58,90,102,136,156,175,187,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b45,b51,b68,b78,b87,b93,b117,b121]) rfl
