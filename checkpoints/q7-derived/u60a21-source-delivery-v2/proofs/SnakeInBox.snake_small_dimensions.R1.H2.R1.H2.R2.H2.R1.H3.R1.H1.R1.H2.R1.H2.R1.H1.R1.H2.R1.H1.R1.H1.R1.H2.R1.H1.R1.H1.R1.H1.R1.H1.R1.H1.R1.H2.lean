import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 35736342749209)) (leaf 4407731)) (.fork (leaf 732911281978543932467369525284) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 673) (leaf 123705863938201)) (leaf 599)) (.fork (leaf 138004481728715) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53331750395921)) (leaf 4407743)) (.fork (leaf 99516339658901) (leaf 57826173))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4489665)) (leaf 141304224751809)) (.fork (leaf 635) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1267728283084220674327277469824)) (leaf 4588031)) (.fork (leaf 100617059377319) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 51809779796) (leaf 51129505521691)) (leaf 106114751766697)) (.fork (leaf 58384761) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58384737)) (leaf 58383297)) (.fork (leaf 132503030833297) (leaf 41743278143))) (.fork (.fork (leaf 18143082831881) (leaf 4538755)) (.fork (leaf 4571527) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 76424849481731)) (leaf 48934106603603)) (.fork (leaf 851768033450251791294590943256) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4506097) (leaf 58384705)) (leaf 1143928535577245169356555534414)) (.fork (leaf 53959077) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 40134926082057)) (leaf 822024830477183337389646970892)) (.fork (leaf 443643552467) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 15976151900248694787)) (.fork (leaf 4309265) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 767577834835439091427274276902)) (leaf 35737953542169)) (.fork (leaf 464852542219) (leaf 54483429))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 458677773053)) (leaf 58384669)) (.fork (leaf 4432411) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 26940249612297)) (leaf 42336097181701)) (.fork (leaf 48929945346057) (leaf 54319569))) (.fork (.fork (leaf 88521357598865) (leaf 69825498701855)) (.fork (leaf 4407759) (leaf 1148880900271092483464258715728))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 44531361898505)) (leaf 1015176725534081272640691126410)) (.fork (leaf 42334217707533) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4309347)) (leaf 119309428007063)) (.fork (leaf 11545476112387) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 136904835915945)) (leaf 4358525)) (.fork (leaf 35737416622125) (leaf 4424081))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4473257)) (leaf 54335955)) (.fork (leaf 57449295) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4538849)) (leaf 70926621139049)) (.fork (leaf 55528894341157) (leaf 4555183))) (.fork (.fork (.fork (leaf 435992208065) (leaf 54499815)) (leaf 463241732871)) (.fork (leaf 4506001) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53025075)) (leaf 653)) (.fork (leaf 464449839883) (leaf 57252663))) (.fork (.fork (leaf 4587973) (leaf 4309291)) (.fork (leaf 35737416605737) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 5218508)) (leaf 40669405231)) (.fork (leaf 461496689413) (leaf 47245819920))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 66528305913909)) (leaf 1084509830362490931463398277174)) (.fork (leaf 30238247673863) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 46734412161093)) (leaf 461765157637)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456929))) (.fork (.fork (leaf 4538769) (leaf 122609573945543)) (.fork (leaf 4227373) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 62126769446957)) (leaf 53332555767885)) (.fork (leaf 1049843277800734667185862017064) (leaf 55990941))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 30239724199943)) (leaf 41877512257)) (.fork (leaf 35738356211759) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4211031)) (leaf 139105067163771)) (.fork (leaf 1228113899115946189564484649072) (leaf 4473271))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 26941189365777)) (.fork (leaf 1183547452611514839355532492894) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66526963769429)) (leaf 4497955)) (.fork (leaf 4292909) (leaf 4211015))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4465183)) (leaf 1163737994057491022557568221270)) (.fork (leaf 931005867408065628105368862776) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53332287348821)) (leaf 141303956283625)) (.fork (leaf 53008689) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 53926305) (leaf 4506065)) (leaf 812149115899509319876720771140)) (.fork (leaf 713101822022495500225963294736) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4243741)) (leaf 45501833335)) (.fork (leaf 4522423) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 42145980485) (leaf 56515293)) (leaf 4227357)) (.fork (leaf 140204713140347) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 117110136348821)) (leaf 85214231765019)) (.fork (leaf 136904298930329) (leaf 53188935))) (.fork (.fork (leaf 141302345490653) (leaf 57731139264581)) (.fork (leaf 132507192074449) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4522453)) (leaf 70926889607285)) (.fork (leaf 4210971) (leaf 4473289))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 118207768879239)) (leaf 4440493)) (.fork (leaf 101716972740661) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4522395)) (leaf 4358529)) (.fork (leaf 693292364427837485998026178580) (leaf 136904298930389))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 43488321625)) (.fork (leaf 114912858284177) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 67627817787491)) (leaf 4530727)) (.fork (leaf 990414902064898750246514917392) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 33538661785629)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101715094462601) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 141302345474265)) (leaf 4456953)) (.fork (leaf 631) (leaf 476665144109))) (.fork (.fork (leaf 67626206978075) (leaf 88521357615255)) (.fork (leaf 54494462076) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 443375084243)) (leaf 129208120270947)) (.fork (leaf 53330676293661) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 737863646672391243276268879882)) (leaf 871577492225609516479488393296)) (.fork (leaf 70926621089897) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 85221748859011)) (leaf 110512261111943)) (.fork (leaf 56187573) (leaf 58384765))) (.fork (.fork (leaf 129207851573347) (leaf 476799378221)) (.fork (leaf 1129071441495703231432567619656) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4358445)) (leaf 62129454227497)) (.fork (leaf 575) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 57285435) (leaf 1262776220732490710621275799678)) (leaf 4522465)) (.fork (leaf 4276533) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 86322064891931)) (leaf 4596271)) (.fork (leaf 114908697059465) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 31339772813353) (leaf 742796666782183246296282071052)) (.fork (leaf 5014110) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 123705863954585)) (leaf 911196408632676376074215096368)) (.fork (leaf 70927023349823) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4227409) (leaf 57432909)) (leaf 53582199)) (.fork (leaf 55073325) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1148880900271092483464258256976)) (leaf 57727112241161)) (.fork (leaf 4588017) (leaf 51272843340))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 68725718491165)) (.fork (leaf 24740152582149) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 673482905652448238364382052364)) (leaf 4325661)) (.fork (leaf 95115071037453) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 138003542139035)) (leaf 822053845287149898848545570828)) (.fork (leaf 1059748007188411278803332268172) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66524279119897)) (leaf 4596271)) (.fork (leaf 141303956250817) (leaf 29140078338053))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1010224360840251973481186525208)) (.fork (leaf 138005018599603) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57072417)) (leaf 569)) (.fork (leaf 58384665) (leaf 475322802985))) (.fork (.fork (.fork (leaf 54139323) (leaf 22541666164741)) (leaf 911196409186092209084383756336)) (.fork (leaf 105015642808479) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 58219437)) (leaf 4260161)) (.fork (leaf 53332689936415) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4407775) (leaf 55531042086981)) (leaf 119311441764553)) (.fork (leaf 123710025162959) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 119311307448473)) (leaf 56171187)) (.fork (leaf 4334095) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 55450203) (leaf 132507057823917)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4555177) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 97318389293101)) (leaf 105015105904687)) (.fork (leaf 4522497) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4489627)) (.fork (leaf 35736342732817) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 846815668756377456688769843222)) (leaf 58384717)) (.fork (leaf 62125695672361) (leaf 4440451))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 1158785629363652716749034913876)) (leaf 140204444672231)) (.fork (leaf 99517816021045) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 99509359386645)) (leaf 469282267927)) (.fork (leaf 4235779) (leaf 97318524526737))) (.fork (.fork (leaf 122) (leaf 55827081)) (.fork (leaf 792339658304644129070137081888) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 92919001325703)) (leaf 439079592649)) (.fork (leaf 48051224604) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4456857) (leaf 871577492225609516479219892256)) (leaf 4309293)) (.fork (leaf 85214231748619) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4366867)) (leaf 55056939)) (.fork (leaf 128108608643271) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 22541129293831) (leaf 4473223)) (.fork (leaf 58186665) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 35738356146207)) (leaf 46732801122309)) (.fork (leaf 92918464454791) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 125909316690019)) (leaf 26939175854089)) (.fork (leaf 70927023611969) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4571575)) (leaf 87421443301511)) (.fork (leaf 68727060930605) (leaf 4522489))) (.fork (.fork (leaf 48453926946) (leaf 62128917192781)) (.fork (leaf 123709622493385) (leaf 4211039))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 58384671)) (leaf 58006419)) (.fork (leaf 106113677861009) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 127005338427527)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287234073)) (leaf 134705544077493)) (.fork (leaf 4325697) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 55614063) (leaf 1247920940039705221737177612408)) (.fork (leaf 68726792233005) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 438945358537)) (leaf 52822711)) (.fork (leaf 124802288099427) (leaf 58384695))) (.fork (.fork (.fork (leaf 4563499) (leaf 1228113899115955198962762645616)) (leaf 5218380)) (.fork (leaf 48856629288) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 990414902064898750246649167888)) (leaf 1188499817268446144018875940960)) (.fork (leaf 128106594902153) (leaf 95119232573485))) (.fork (.fork (leaf 40132468775) (leaf 136905641074869)) (.fork (leaf 1119166712108040132263515553860) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4424089)) (leaf 136904298930377)) (.fork (leaf 44) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 476933612333) (leaf 103916265447477)) (leaf 110510650499207)) (.fork (leaf 141302345244833) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 119311441272983)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4506031) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 56548065) (leaf 62129722466349)) (.fork (leaf 29140078370853) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 136904835670185)) (leaf 4587977)) (.fork (leaf 51407077454) (leaf 43085619283))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 464584073995)) (leaf 85218258313243)) (.fork (leaf 100617059360903) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 70927023808609)) (leaf 130304007577645)) (.fork (leaf 57105189) (leaf 466194883345))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 841863304062557166928214392852)) (leaf 56351433)) (.fork (leaf 4342093) (leaf 141303956283609))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 87421577420827)) (leaf 443509318355)) (.fork (leaf 647) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 1105924)) (leaf 44535523156043)) (.fork (leaf 4555201) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 5021876)) (leaf 55958169)) (.fork (leaf 4456905) (leaf 4334095))) (.fork (.fork (leaf 96210421899303) (leaf 990414902064898750246649135120)) (.fork (leaf 1064700371365736244199323451438) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 66528037642341)) (leaf 98416693764227)) (.fork (leaf 4473321) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4292893) (leaf 110512261243017)) (leaf 455590388467)) (.fork (leaf 88521223397517) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1109271653573455062323789299776)) (leaf 138004616012003)) (.fork (leaf 66527500738601) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4571585) (leaf 85221614641283)) (.fork (leaf 72019286728707) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 469148033815)) (leaf 40134925950983)) (.fork (leaf 1148880900271092482364478193744) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4587983) (leaf 980510172086854270676569718796)) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53331750412305)) (leaf 250)) (.fork (leaf 437334549187) (leaf 54628696190))) (.fork (.fork (leaf 107211712913411) (leaf 66526963769417)) (.fork (leaf 457066963705) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 140204444672215)) (leaf 132505178546321)) (.fork (leaf 469013799703) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 53598585) (leaf 137997098901595)) (leaf 4505997)) (.fork (leaf 458543538941) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 69826975031351)) (leaf 53330676293649)) (.fork (leaf 69823216672815) (leaf 70925010083873))) (.fork (.fork (leaf 450892194535) (leaf 141304358985919)) (.fork (leaf 86322065793051) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 42334217674757)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4530727) (leaf 56498907))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 85218258296859)) (leaf 132505178595473)) (.fork (leaf 70926084153425) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 68726792429613)) (leaf 30238650343447)) (.fork (leaf 58384693) (leaf 56335047))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 117110136316053)) (.fork (leaf 96217938911367) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 97318390276241)) (leaf 57088803)) (.fork (leaf 444985893593) (leaf 4440517))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 99517815234611)) (leaf 106113677910169)) (.fork (leaf 4497955) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1247920940039705221737177874552)) (leaf 62128917192777)) (.fork (leaf 57613155) (leaf 55417431))) (.fork (.fork (leaf 70926889525313) (leaf 99513654550581)) (.fork (leaf 615) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 445120127705)) (leaf 120407194820635)) (.fork (leaf 70926889607261) (leaf 4260175))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 86322065875085)) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53762445)) (leaf 452368769771)) (.fork (leaf 76425118900227) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4489697) (leaf 4342113)) (.fork (leaf 57645927) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4440477)) (leaf 68725718556749)) (.fork (leaf 123709085573265) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 57629541)) (leaf 91819355463811)) (.fork (leaf 4538777) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 127005338443943)) (leaf 46843117578)) (.fork (leaf 1079557465668652625655670014100) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4276581)) (leaf 35737416605713)) (.fork (leaf 35737953558581) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4374835)) (leaf 128106595147973)) (.fork (leaf 58203051) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4588005) (leaf 1129071441495734758279226654792)) (leaf 67626341195803)) (.fork (leaf 130) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 72018481422339)) (leaf 4399639)) (.fork (leaf 53332555767837) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 136901614280873) (leaf 132507191861423)) (.fork (leaf 434515632827) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4489645)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141304224751841) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 34637770743847)) (leaf 53331750412365)) (.fork (leaf 473577759523) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 577)) (leaf 122608365592731)) (.fork (leaf 58022805) (leaf 13745036271623))) (.fork (.fork (leaf 58384741) (leaf 4522391)) (.fork (leaf 80814775779332) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1178586625400023222798062420060)) (leaf 140202833862815)) (.fork (leaf 64328477483107) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 106115288703129)) (leaf 72018749874179)) (.fork (leaf 70926889525345) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 106115557138605)) (leaf 990414901474535384244131266576)) (.fork (leaf 52212482138) (leaf 62127843418185))) (.fork (.fork (leaf 57465681) (leaf 5021748)) (.fork (leaf 99517413531813) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 45099130993)) (leaf 464718308107)) (.fork (leaf 623) (leaf 53746059))) (.fork (.fork (.fork (leaf 455724622579) (leaf 47380054034)) (leaf 56138415)) (.fork (leaf 96218744217647) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 457335431929)) (leaf 51944013910)) (.fork (leaf 4407767) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4538779) (leaf 58384767)) (leaf 4506063)) (.fork (leaf 106114751783085) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 141303956299993)) (leaf 53331750412361)) (.fork (leaf 136905641205941) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 123709085573321)) (leaf 125909315919971)) (.fork (leaf 57729259741193) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 35736342732825)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 26941055115281))) (.fork (.fork (leaf 53017886822) (leaf 4276563)) (.fork (leaf 950815326183454880137596502080) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66524279136309)) (leaf 965653078595662189055595044870)) (.fork (leaf 106115691372719) (leaf 4358465))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292941)) (leaf 53332690051153)) (.fork (leaf 4424129) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 133606435217507)) (leaf 140200686117039)) (.fork (leaf 641) (leaf 58384657))) (.fork (.fork (leaf 134702591025205) (leaf 827006209390692394298373619726)) (.fork (leaf 940910596906454227163330347068) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 16084304263614980227)) (leaf 99509896388659)) (.fork (leaf 58384725) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 473711993635)) (leaf 767577834835439091427274276886)) (.fork (leaf 4440461) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 118211393151111)) (leaf 95115071070253)) (.fork (leaf 4407711) (leaf 43354087511))) (.fork (.fork (leaf 120407060602907) (leaf 698225385127853240133640929290)) (.fork (leaf 53778831) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70926621089889)) (leaf 52229017165851)) (.fork (leaf 1119166711812874212685653246020) (leaf 55777923))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 120406926254107)) (leaf 70926889394241)) (.fork (leaf 4473335) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 96211495673871)) (leaf 58384685)) (.fork (leaf 53330676293663) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 140204577906811)) (leaf 123709622067353)) (.fork (leaf 68727329169461) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4211019)) (leaf 87420906365063)) (.fork (leaf 70925010313297) (leaf 4243789))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4260113)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4587985) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4440501)) (leaf 136905372803301)) (.fork (leaf 4432411) (leaf 53328528777233))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 48185458718)) (.fork (leaf 122606352326811) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 127007486189767)) (leaf 124808194449539)) (.fork (leaf 4227437) (leaf 56711925))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 633)) (leaf 807196751205625974773244248070)) (.fork (leaf 4210975) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56875785)) (leaf 4342043)) (.fork (leaf 127007083520135) (leaf 62129856700463))) (.fork (.fork (leaf 4292987) (leaf 1183547452611514839356069757022)) (.fork (leaf 141303956300021) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 822053844696854088489839919116)) (leaf 123705863954577)) (.fork (leaf 4292907) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 54352341) (leaf 4587999)) (leaf 55433817)) (.fork (leaf 458812007165) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 443777786579)) (leaf 1049843277800734667185996464168)) (.fork (leaf 110511187435657) (leaf 96210421866511))) (.fork (.fork (leaf 123709622493337) (leaf 467805692693)) (.fork (leaf 4407703) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 62127843434573)) (leaf 54876693)) (.fork (leaf 105014032031895) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 132506252353737)) (leaf 69823350956087)) (.fork (leaf 16079734143533146123) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 30239724216359)) (leaf 436126442177)) (.fork (leaf 45636067449) (leaf 437737251523))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 96218744414255)) (.fork (leaf 69826572574767) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 454113813233)) (leaf 43432789811215)) (.fork (leaf 1168683104938148213610415063128) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4407727) (leaf 70926889590881)) (leaf 54680061)) (.fork (leaf 138003407855771) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 128107668906183)) (leaf 56892171)) (.fork (leaf 137997098901619) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 53565813) (leaf 68727732084845)) (.fork (leaf 141302345474257) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 22541666164743)) (leaf 4522397)) (.fork (leaf 113811198697607) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 58384681) (leaf 141303419248833)) (leaf 4260129)) (.fork (leaf 935920755438411884356153589818) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 137996964618331)) (leaf 931005867666333555936184696888)) (.fork (leaf 88521223381137) (leaf 4440549))) (.fork (.fork (leaf 57056031) (leaf 38655893521)) (.fork (leaf 4522421) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4292939)) (.fork (leaf 4522451) (leaf 442032743119))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 109410601984131)) (leaf 122606218076311)) (.fork (leaf 52883652708) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 140202699514015)) (leaf 4571537)) (.fork (leaf 123709622509721) (leaf 66528440148023))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 460288582399)) (.fork (leaf 123705863938193) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 131403384938543)) (leaf 99509627953173)) (.fork (leaf 130303739125805) (leaf 4235779))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 53332555702301)) (leaf 96218475782191)) (.fork (leaf 1188499817268455153417153937504) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4366867)) (leaf 4588001)) (.fork (leaf 139103322218653) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4456849)) (leaf 4243739)) (.fork (leaf 437603017411) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 107212249784323)) (leaf 4260193)) (.fork (leaf 457201197817) (leaf 53401953))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 87421711769627)) (leaf 136903762026697)) (.fork (leaf 841863304062539150880236142612) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 125908377215173)) (leaf 70927023743073)) (.fork (leaf 99509359501333) (leaf 84122371432583))) (.fork (.fork (leaf 35738356211743) (leaf 1109271653573446052925511303232)) (.fork (leaf 822053845287203943693542785036) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1257824460501553204927940493436)) (leaf 98)) (.fork (leaf 4227457) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 70927023824991)) (leaf 74225826193411)) (.fork (leaf 583) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4563499)) (leaf 141304224555201)) (.fork (leaf 96214716899371) (leaf 4276531))) (.fork (.fork (leaf 4571561) (leaf 4555191)) (.fork (leaf 54532587) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53221707)) (leaf 4342049)) (.fork (leaf 127008828317795) (leaf 478410187567))) (.fork (.fork (.fork (leaf 56367819) (leaf 657)) (leaf 4268551)) (.fork (leaf 136905372803273) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 46173003905)) (leaf 1148876064014398190837610709072)) (.fork (leaf 95117218521101) (leaf 125906229502117))) (.fork (.fork (leaf 132503030849709) (leaf 53002939)) (.fork (leaf 4301323) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 123710025179345)) (leaf 4391267)) (.fork (leaf 53205321) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 42817151055) (leaf 54843921)) (leaf 136901614280857)) (.fork (leaf 85214097530891) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 649)) (leaf 629)) (.fork (leaf 57729796874249) (leaf 4456873))) (.fork (.fork (leaf 55530505183301) (leaf 96218610196615)) (.fork (leaf 80823433846787) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 72019286745091)) (leaf 4440573)) (.fork (leaf 68725718556701) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 7129)) (leaf 792339655980340863884071403552)) (.fork (leaf 593) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 62125695688749)) (leaf 99513654485013)) (.fork (leaf 129207986053219) (leaf 120406925860891))) (.fork (.fork (leaf 53332690051161) (leaf 172)) (.fork (leaf 139100905971885) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4489713)) (leaf 35736342749201)) (.fork (leaf 42686259806) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489631)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 55040553)) (leaf 445254361817)) (.fork (leaf 439213826761) (leaf 4243757))) (.fork (.fork (leaf 138003407790235) (leaf 123705863905425)) (.fork (leaf 55401045) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 461630923525)) (leaf 955748349207967563039883952259)) (.fork (leaf 4276565) (leaf 44025258081))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 585)) (leaf 435857973953)) (.fork (leaf 473846227747) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 643)) (leaf 4325755)) (.fork (leaf 4227417) (leaf 440556167885))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1208304440598833875863278518376)) (.fork (leaf 827006209981051255601953816590) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 56154801)) (leaf 132507192058031)) (.fork (leaf 453979579121) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 29139004465157)) (leaf 132506789159081)) (.fork (leaf 58399683) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 15971647750865510403)) (leaf 1158785629363639204299945443412)) (.fork (leaf 131403384741935) (leaf 4456897))) (.fork (.fork (.fork (leaf 4571523) (leaf 4555257)) (leaf 113811198828687)) (.fork (leaf 1228113899115955198964373258352) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 46574649350)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53795217) (leaf 4456863))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1188490447982663666200514658400)) (leaf 87421577486363)) (.fork (leaf 55530505150469) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4505991)) (leaf 101717107974313)) (.fork (leaf 120406926319643) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4440533) (leaf 55024167)) (.fork (leaf 141304358772929) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 55630449)) (leaf 55253571)) (.fork (leaf 1010214688548219814063071363096) (leaf 4276579))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 437468783299)) (leaf 25839664226311)) (.fork (leaf 56908557) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 64328745918563)) (leaf 4473241)) (.fork (leaf 53823291506) (leaf 463107498759))) (.fork (.fork (leaf 49796268086) (leaf 440690401997)) (.fork (leaf 138004481663099) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 141304224686305)) (leaf 106114751766673)) (.fork (leaf 137997233119323) (leaf 4407751))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53975463)) (leaf 866625127531766708720460480542)) (.fork (leaf 665) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4268551)) (leaf 841863303177095435342177665044)) (.fork (leaf 68727597867061) (leaf 55810695))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304358969537)) (.fork (leaf 645) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 57990033)) (leaf 137997233119347)) (.fork (leaf 1064685864255900868649226977326) (leaf 4555265))) (.fork (.fork (.fork (leaf 4276597) (leaf 836910939368709853920291733522)) (leaf 727958917284696619459446849542)) (.fork (leaf 655) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 123708011454617)) (leaf 67627683438675)) (.fork (leaf 113809185431687) (leaf 64328208916533))) (.fork (.fork (leaf 4374827) (leaf 70927023808625)) (.fork (leaf 56531679) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 625)) (leaf 639)) (.fork (leaf 4440475) (leaf 133))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 136904835899561)) (leaf 4301323)) (.fork (leaf 105015105871919) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1010224360840251973481320742936)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023825015) (leaf 5014111))) (.fork (.fork (leaf 4424177) (leaf 452771472107)) (.fork (leaf 54303183) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 67626072694811)) (leaf 105015105675311)) (.fork (leaf 44535388905489) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 119311441666201)) (leaf 40133315338247)) (.fork (leaf 4424105) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 1049843277800703140339202981928)) (leaf 4407799)) (.fork (leaf 22541129293829) (leaf 24740957921293))) (.fork (.fork (leaf 136905372803241) (leaf 1168690358751333830316596461656)) (.fork (leaf 767577834835439090877182820374) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4538831)) (leaf 45631544647683)) (.fork (leaf 50601672770) (leaf 4440565))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 56924943)) (leaf 1064700371882249584611865968782)) (.fork (leaf 455456154355) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 138005287166179)) (leaf 103915996749877)) (.fork (leaf 18143888236565) (leaf 139104933028021))) (.fork (.fork (leaf 54663675) (leaf 681)) (.fork (leaf 40134925950981) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22945924b7f964616f45924b7d96461c345924b7b964a101c5914b799646031c5924b77964618845924b7596460b1c5924b73964611cc5924b71964624f45924b6f9646094413a4b6d96461be413a49e593ca2c8a5b5c41516452da60688b2296cf243c5914b658c5a2c8a5b1c2d316452d863c18b2296bf182c26685130dba08c440781410f6e21145aec3ed00e92d6e3b3827e96b3003c5a5c33d095d2c9e3a08b23140e280c5934b498642298452f8a5b16921bdc4898539133e2cec3238b4b09052d5e59f8b3909a61efc47e80b90a7224bc58f4b3586f62cd40e94b55894a074a5a8c80515c22d425a9c80516a321b40e94b4f91fa2d3629c892e9697219c1e149ab935608025a4cb39064202e437b867b0a72172c4978a89042e2d125a3c8a30b7609a25a2c8d1168a26544cb884f0906020421a4b4596261ffc07887350102213c4cd848296872cfc59c8b4309a623f429c87bf01722c7c497821701022d1424189bf150609925a2c61309a623f429c80b90f7e2ca25a1cb39167e1efc26980b9138627245a0c26514fe172a59fc6131673076c59ec79d042e234459d8b3d132e266c59c4b3d967a0a24364879d05da085c489808114ba120a59ec0f1086a1ffc5898995109e295c52c84831226179c17686c8967726644ce8b39929a2c4c4278b378e6a1ffa59ac4a50e752cce1f98a8b150a2cca595c8050afa21b439d8b2a966725bc01985af1663172c4df8264965f0f0c2414b2d82b210f42f584a516570dec56c81d29653172c58f8a89125e120c10b8080964f08640314b25919a2c82591c5e316431b7c1ec4b1f963e26fc4e382651502244a58fc5cb14fe2a1c13289c112252c761f48a330dd92c6e57182af146a2c0c1f44b1995be074a58bc885162b255c1874b138cbe1552588c7af09d92c3e0bb84ec961b16742764b0b807213b2584c63709d92c1e27683af03492c16276872103492c0e27684f103492c06276834903492bfe27683f90e3d2bf627680bb0e3d2bee27688ff0e3d2be627686170e3d2bde4a285d695eb1c7c32d84ec95e71c7c18084ec95e31c7c3d284ec95df1c7c25684ec95db010c38f4aeb8c7e1c7a574c2e50e3d2b9e38f87db084d2b9638f8199084d2b8e38f88b3084d2b8638f8267084d2b7e38f8419084d2b7638f8915084d2b6e38f82d7084d2b6638f8787084d2b5e27681b701bd2b56276835b01bd2b4e276801701bd2b46276897901bd2b3e38f872506852b3638f842b06852b2e38f80e506852b2638f87f106852b1e47185d6958b0b042eb4ac38ef2175a560c46f0bad2afe41e85d6957b15042eb4abb83ce175a55cc6a50bad2ade1c985d6956b014c2eb4ab386f2175a558c5d7006e09d2557c5d70f2209d2556c5d7091a09d2555c5d7027a09d2554c5d7040e09d2553c5d70d6a09d2552c4a301bd2a8e2bd80de9543086c06f4a9f8796037a54ec08501bd2a6e2f480de953325f406f4a978d16037a54ac32d01bd2a4e3e880de9523104406f4a8f81be242c3f44a8d81be0b3c3f44a8b81be11f43f44a8981be21343f44a8781be153c3f44a8581be07cc3f44a8381be0e743f44a8181be016c3f44a7f81be251c3f44a7d81be1ca41a14a7b81be10b41a14a7981be039c1a14a7781be1fd41a14a758f7a175a539c343030e037a538c3431132037a537c3430b5a037a536c7fd068529ae281834294d300641a14a6792f60d0a532c6890685298e3e5834294c30d0c423800094bf0d0c0f6800094bb0d0c1cb800094b70d0c02b800094b30d0c32b800094af0d0c17e800094ab00f40d24a53924e0692528c63b0349293e16f81a4949b01cc0d24a4b8bb60692524c27d0349291e39181a4948b10a40d24a43834a262c2764a41834a1a4c2764a3f8676069251ec1a5117613b251dc1a504de13b251cc1a5083e13b251bc1a5123a13b251ac1a505b613b2519c1a50f1613b2518c1a50f3e109a517c1a5093e109a516c1a502aa109a515c1a510d2109a514c3d504e9289e0478274944b237413a4a238bea09d2510c29504e9287e3a38274943b22bc2134a1b8b92109a50cc263084d285e3898426942b109c2a9871e942707e42134a11884e08d438f4a0f834a049c3f44a0d834a20fc3f44a0b834a150c3f44a09834a07a43f44a0792d209d2502c15f04e9280e43882749403160c13a49ff844a09d24fec6d304e927ee1e8827493f3235c13a49f78be209d24fac29104e927ce39f827493e309d403885d693df09d446285d693db176413a49eb84ea09e42eb49e984ea13cc2eb49e784ea035c2eb49e587ea09d24f1c40b0fd1278606587e893bf189c3f449dd92821fa24edc6590fd1276617f87e893af1fa436b80de93ab1fa404680de93a71fa446c80de93a317cc3f449cf8fd21d0c06f49cd8fd203f406f49cb8fd2143406f49c98fd20d9406f49c78fd2008c06f49c58fd2257406f49c38fd20c5c06f49c18fd21ecc06f49bf8fd2132406f49bd8fd211fc00049bb8fd204bc00049b984ea0b9c2eb49b7828e09d24dac85d04e926ce2b682749363084413a49af8d7e09d24d6c3b904e926ae0438000935319a400049a7862200024d2c7ad0001268e00088210685268600085270685267e000878f0685267600088570685266e00085630685266600083ad0685265e000806f0685265600088c30685) (q (ReplayFast.packedGroup 6 0xe342bc4cff940e27144d489a516da265c4f683b110b20a94443884b071a1ab42bc4cfd986e2b8c1574cfb986e326a67cc7030ec533de07a876299eb12c40a04b258cf6019c5924cf382ce0a640148247112619c408984450ad612c4395814109ca07ac20d8715026e2cf403388fd0b2233c6150867a99df12c42224ced8eb21cc44188b20998b19c46624c71967e31e459e8c710e2933ae5468a8f19320652636cc6d116d2f8e5f1882698e32cbc6388334965f2edc5974ce986c20a4a673c2a1026e019c2c84cb999721fca672c13700ce21f2591cc031645338e4868948964b16441504b23877e1b0c59181291649338660c81ca99bf25fc66ec28d19b730f40ac4cd9940e274c6028a9102d21c9c66bcb8b0aad335616681f099a71634089844519a319c43774ccf87e60c841508cbb99761642664c0af0f6e203c36e8949121a0cbc346841300820e7c2c68877088a05043388cc8999b0e7c665c58d08893326123839500e9331e5a987d3008133161238074962f0ddc58b80aa9987229c3b94cc1924a2f2c31c4cbf866a32f647e84d3089a21f465dc0670fe604dc39584e5083532e6395844d09ca21f465bc41b026e019a65ac36102b532ce59f8c7d0b2e0cd4637cc6f047932c653e8acf15aa2bf40d44caf969607f2656c8b719571b8406a855b12a132a639d84da987b078c61e83fc993326fc54585cb19321fca653c391187a1c0a652cca109fa1fca651cc25087132862e78c9f922e07fc33083df167d32764a6884e99372b8c61e83fd03c62c6415784a50e76284456d837a993330bc22686e112a2156c06a88b701d21af40ea852d0ad610bc395833909ca1c5c20d8789026e0e9c033816b0b2223ac15080330cf60fcc47e811d0a722c7c4338b3b122624bc10b8c6304fd325e1f6880f0f6d325626c81a699270e943934c91867a20da647c469024132365db81a099172b840e94c8987d21bb46188598990f08cc642c7f3035e1cac3ef4c7d98fa265442784351686113437089510ab6035445b80e90fe5320e52083b2990313ac532827098ff281c5b3890703dd31f658987ff01e22d0c22686e112a2156c06a88b701d21fca63dcc43122531e647e84d3089a31de37087f312a203a42ad88b701a931d652b848298e714e437b826498e308f4637c9510ab6035445b8c6d81d21fca625cc4b132131ae62e883698d30d3409a8850965f2f6c3f24b3b933e2cbc59d4b1f8642191c1c3853911fa1bdc33d8b1e98b3301c55c812318b1319e2cb87e498cb20c45904c6394b6297c5a24c61914e06c262fc44f09b205b262ec33d1321316e3938bd718b305a43ea4c578372200c48486b1096931561b083e098a7229c1a64c5189b213ea627c731164131363ab81ce98970cf40074c4986a211a40054c4793220cf44c04b4994c2297c489899f138e2cec2418b4907862c7c433867b188a191a5abc0450d7a0dfc13f8a5b14be2d140ca821716ae113437089510ab6035445b80e90fe52d3e4df89c10b96244c33d8b4e988b23f429c4c3f9672134c2268194988724bc10b4b3f832a20640c48b3e96ab2d546218c3d07fa078c5aa8c3f18622b7c5728b0705c628dc61b8b5309b618ac1cf858d088a19c4377811304fd310e5718b07055e28f41714c4195ba2b841bd81d310da03da61fcb05160e1bb451d82e2987b2b8c5818b05187a30c43768a33147230ea61ec68108aa090c2cc82a306ee2c6a61dc3e9055e2c541518376987330c43764b3595ba2b8459a4b5595be2b9413f81130dde19c4222858d073e104c1978b55087930de1c8890312e62c0c61ac4550b320fa2619c1d5015e1edc40786dd1292243426d857d16a210f41978413073e163422286710dde044c13f4c3192ae199a58acb1502e92c5e58b80a0985f1efc59f4b3981722ce259ec835167930b632f887a964308dc5904c2b8136239a614c5ff0535309e3a58448984b04044094c2386de00ba610c9670ced307e18f87ba983b13440c14c1b912e16a260cc24d0de5305e1f780b6982b23dc3064c1385661db2608c45f022d303e1c08046981b24ac3214c0b85d21e5a604c4970291301e42f8570980b084c3604c03877a01f2600c0ed0ff12ffe28081b497fb0d5c0094bfb92ee1a125fcc3270f892fde45185ba97eb09643854bf3880a03125f8c4d516492fbe2da8b2497db094c5924beb8dfe2c925f4c65f0ad12f9e32f820a97cb197c1da4be3964a0f5c2eb4be1964a02642eb4ac7958e2c925efc51716492f760e18b2497b70db45924bd980562c925ebc96316492f563398b2497a71ee45924bd1899e2c925e7c18116492f361418b2497972c943968b2297932c940758b22978f2c9427f8b22978b2c940d98b2297872c941aa8b2297832c940088b22977f2c944ba8b22977b2c943418b2297772c941928b2297732c9437385d6976f2c941f185d6976b23245924bb38bba2c925d8c28116492ebe32f896c975b197c23b834297571a7c5914ba987162c8a5d3c04d16452e964988b22974719245914ba185de2c8a5cfcb23006209d2503ca0716452e76591867904e92e6e47c8b229733183c5914b978ede2c8a5cac46116452e4e08c8b22972320cc5914b8f8a6e2c8a5c6c1d916452e2e1c18b2297132c943438b22970f2c941948b22970b1f1c5914b839646135c5924b819646) (ReplayFast.packedGroup 6 0x2c6c1db83350e2a2d5c55a860b07da133403a851301fe0254106865d00ba0b444558c4104fe14b435e8cb318fa3404086833f0a560b2c399843317f224a42498ce1104a075c4e289bf183e15ba68ac195138a1af468a819516920cd455a86bd1966340419f82cb02b633ac63e8a570e2232941078a59124233646ac4d159a1a252436e8c7d14b609fc67589951a2935560ca8b49066a2ad4680833f05961ccc63e8cb319fa32941db8b570c1613344e28ceb05c62cac26d890d12921b7440780ff0f6e08341f68d5500e935764078d53994a0edc5ab860b063a1ae26adcac71aad35665788af50afd355652c8a5716361c5467589d3132a04342198495152133664e98cd90fe62a440748305193e06ba6a8c19513e233ac4e98995194a2d2458d83b7066a1c545ab8bb7156a2f6c6a8839f0b1a35541f680751ab2353c6ad8ae1105605fc441827f04e214b419f86bd059631f4399871114ae29646a94d5b994e32941db8b570c16271467582e30d720c7440786dd129224345a984da9ab332941db8b570c1608343a4831d0d71355e603853d0fa935566758d51073e163422289610d71354e2198495152135464e282e308260cbc21e8d2b15be074a6a7cd270ec5351e4e28ca5076e2d5c3058d4712921b74407831d0d7135362608c3d073e163422289610d71349e0348d269a5f0e444818ae31a5e0aba6a5ca11165a0cbc2098b0705c5352660b898c9a8f130467e8b0705c6243426d8d4595be2d4a6a1c4d903593506377811315ca09fa69fc9c5160e0b8c2098b2d065d349e55a8bb70b86143c693805099a7334c13f4d3d984e1b9269dc58d0e92083258ac605162a2c0c1f44d399276227c25a4c6998d2171a69bcab5066934d63f9872b09c934ce05583e9162a181264dc391120625cc64d4d3180ca0dd44a74b19815e271435c8961088a16341cf8b0705c6104c197843d1a562c62697c973160a115437687ab07c934b666d8adb06f530f667e857d087a0cbc2098b0705c5340e60b8d02994313f46504c9f833a327a66eccdd00392cfe11e8b3e965b30f45964cdf99be098266dccdb0bd534ae61e84a496ab30f45aa4d2989b20ae2693cc6b04e12d7641c88de9a3f1a3468f8041101e1dec3db8b5c963707542b58ccf13322cf42328c790d7a14b413f8a6118f6318a61bc4c1072230dc4818b1b0f862c1468ccd19103d31065088c40966b30f45088b349a4b240c4b982ae969307542b5842f06721c5c3c483a7096e31bc65e82a10d7a14e4296827f18c6310c5a44cd599aa250a691c27f192f14b435e4c9997b6227c55e85f90fca33fe3d38d0788d2000a592c5f910722a42679c72702f60e9267accf519e6044c03a856b0ef61cac38a84e5167a106c47e8137164933d60b3829900521bbc449867100ea11141ca8cf499ab103464a88be9a1330ac2a24cd3873e334a676c8110a2a1ddc15f861b17ea33b46848cd510622c846838731120e1c243b48cff144e326466d81d50ad627144cc8b0705c6325c5f989950a5a065466d86bd138a2c1c1718c791a2a2cf438a8d1f0bd62b6c1bd4c9784fe296c5308add18c6244c0ca837b042e333c63e85eb125e1af43468465008a010438a877b1a3e325c03a4d218f6e0fb268fc32f0d1a104c020839f03d621dc0a04c99938a1ddc30d8195194a32641db82e31a37338c68e4ae795ce2d4461b82ae9a3b07542b58ccf13323474296837f0d7a2d7c68d4d1d84fe296c5308c6318fa244c10b86bd125e01142328b5f0e29346e63c8b3d0e2932665468a8f19313356683870919b620c459087310ed2342428a8ced138a204430d8d0719fe241c5138b0705c633242f58adb06f5346637687ab0dd134265b689a5134e14540e08ced140e274c4d48d09182e1c240f78549025a11e415283e7048a1e1413b856513da289c5098d03945628bc0024d11826a0d12683c1c11022341a684cc3d138a0704408861b17ea2fcc6848d11142220c459087310ed2340c60e89071a3209fc52d8a5f14c22b245658acf15ba2b840ca837b03a631f464c84a50d7a0b8c39d8cc1008934464d281c113a634445138cd518fe15241528785142533566848bf519aa1da468c8ae504fd335639888311641330630584cd0a26025432e82d109b61f4c486804112921b74118880f01fe05043db820d19820fb466a4d1999ba274c4e28777057e186c5f989950a5a1af467582e3032a31f46598c7918de345452b8a59167a0cd438a8ab517b62cbc19f80030596097438887a71522125404988df176620e40a0804110ee007468bc413073d345640787b713a6329463e8cb318f231bc1db8a5714b22cf419a837f0e2a2ad4597860b07da0cfc2668075059603fc3998711041a043421984951521344e60a8cb098df31bc59f4d119a221da439888311641344628a8ced102233fa687c33d0c51343668584db121a2c1c1714d0b898228445958c37193533560e780751212254c66a4d09987a02bc3db880f0dba252467689c510221454684876919fe289c58382e3121a136c56d8adf06f61cec25281d29a131cc44188b209a0f20c46818b210ed21cc2682c939043a074a681ca0713a627144d389a9134a265c0f7854908f20a94122884b009e21ac607cc0f0d5934066598c70975f29bc5d74cff940e26a44d28b6d13da33fc42c8c0f110e))) (q (ReplayFast.packedGroup 6 0x1b744a484db121a2c1c1714d4d98ba07f2686ca351a19339620d8ce5066934761b080b296bb345422280af12c215844d989d318fe1ae2685cbb3108a17e26aec37704860a8a5abc80510da2b7c0e94cd9887a34ac0e94b1b931a2c545d280aa97532ea44c64ceb97ee26cc4e9888118fe21e442485671295345615f8bf30eee34545fe83c519d614b4572827e994b27c45594ceb99d6274c35e8195194a2d2458d8cd916ae32cc6ae83350e2a1c9c55a8b2f17aa2b1c19f8991059610243888981144a1f5268acd1513ee1cc44188b209a2b065415f8b49066a1ddc58d871517b62ad45f98bb719b22d5c68a871105960cfc3f285970b8a10240648ae517592d5e52b8a5f16ad336652c8a6116af348c63e4d15832a0afc68a8cb30d7a14b4572827e9a2b2b9468a82bf032a2d2419a877716361c545ed8ab517e62edc3f2833f05961df467589d3175a0f745484d1595ca345258ec45507ca16643d58b1c9a2b33b413f852d0d7a0afc0ca8b49066a1ddc58d871517b62ad45f98bb70fca0cfc165877d175a000c12e87a702b61ccc68a8ca51aba0edc5ab860b099a144c4e28ceb05c6186c5fb89b316ce281c4e98995152212542198cd9090a0b5449088ef048a21241d081ef10f204244768d0b04ae28cc51a8d2f0afa10f45ae8d1c9a17130424a800304ba1e9c171860b099a144c04a865d05a2342c40786dd129224346868cfd0afa10f4346804118be01d46a683ec9a17130424a800304ba1e9c3db83ed00ea0aac62f80410fa6342c67e8b5299b32ad466c8d589a3b24344a482311a3a05045d9809298bf20e43bd88de9a2b065415f8b49066a2ad44ca8d1518be28cc51a8d2f15ba30dc283835f100e32cc441859704821af4427852d086a2d4c13f8b4315922b2c5668acf089a1b844a8855b1982035261bcd1518be28d45198d2f138a33ac1718195194a0edc5ab860b099a0afc5a483350eee2c6c38a8bdb156a2edc5f989d30fca0cfc165877d186e347c1ee8a909a3f2eb45a884db121a252436e80ff041a163c5484c37857e1ddc5f98c5f1a2a186c572819516920cd458d871517b62ad45db87e5000609743d3833f0596056c399877d146a28cc697857d087a32946ae83b716ae33ac4d98b67132a09fc5d6852d0d7a27141718a0713a62a4424a8433186e1b744a4890d16ba07bc42488ef090a33646ac4b5d8d1a030c12b80411a3e2d7262fcd15032a0afc5a48335156a265456e8c5f0a0e0d7c4038cb30b2e090435e884f0a5a10d413f8b4315922b2c5668acf089a1b844a8855b01aa2cd46604c5f9a2a271467582e3032a32941db8b570c16133415f8b49066a1ddc58d871517b62ad45db8bf313a61f9419f82cb0efa317c54884c107ba163c5d6820d01fe1b744a4890d1a1a2b9c26d4c5f98be2b943bb819516361c545f98ceb13a62a4455082bf16920cd45ed8ab5176e1f94001825d0f4e2a741178bb311be32946ae833f05961ccc3be8d1509820edc5ab89c505c6186c4d98b67140e265413f8bad0a5a10cc35e8c3719b21b74242894911de2434686884909b630f467e81ef100a0e7c2be886d0b1a21dc21e81410d1a0b0c020877b00ea0fb43db8749041a029c0e94c5f857e06545a483350eee2c6c38a8bdb156a2fcc5db87e5067e0b2c0ad8d58966b13046858ae6998332946ae83b716ae182c26682bf16920cd43bb8b1b0e2a2f6c4e28ceb05c607542b58ced0c362fcc5fb89b316ce281c4e984db121a252436e80ff041a33040f7884911de252c2428879166a304c62f81ac998332941db8b57138a33ac17184db121a252436e880f183a33046a94add8e6220c45904c378c16133440780ff0f6e08341f6810d00e933064838cc09a2b06546528d5d1a2a1af42968ae504fd355636e80fe9abb075442d820f18fa14b452d827e966b281c4e987f315221cac6ad87df035e335e66b872699831c2468e8cc096572cac26d4d15832a31f467589d31a2a0f745484d1597e60afc3bb819516920cd455a8d01067e0b2c0ad8ceb124233646598d589aa30a940048a3e9a37201426d4a2582d22a4266bc37119ad355e3b581ae989f14d46274b19821627b26a3cc07113e1f52676cced0a6a2c84398888b0eb21da40e0851517ea1ddc15f861b17e626cc5b38a0713a627145b68d4719da2c626a3cceb05c6351c5198a351aae28d44d98b67140e274c5128a4d03de152415287851425355e4f686b70aca122c47782451a5e121423c81ef183a030c12b8a49032a32945a48b1b076e0cd438a8b57156a2f6c6ab852d04fe2b245658acf16a2330426d8d1a9aaf329450389d30d7a083c63e8d011926295c52c833f13222b1c16584090e22260466c8d571521351e4e28ceb05c6351c6a88d150a5a09fc59a84db121a252436e8d5c9aa3354450f819516920cd455a8d55138a33ac1718d51143e30dc296827f15ba0dec6ae86dd1292243426d8ae10e7634ac0e94c37832a32945a48335156a1af41078cb318fa340419f82cb0e22056c6758ab514ae29644908cd91ab135562608d550982271467582e315ce136c48689490dba35726aac27f0a5a1af4680833f06c21c446aa4d47938a33ac17189b316ce281c4e98b6d132a27b41d8856509160a94122860911e21e5423c81ef1a8e28b45178a391a1a252436e880f0f6e30dc0ca8ca51692) (q (ReplayFast.packedGroup 6 0x1634222896113d23454057857d087a0cbc209839f0b1a11144b089070d7127a60f78479048a013c35c8ceb110227a41e34b35960e0afc59a8335186e065468a80af0f6e203c36e89490eee186c5f989b316ce281c4e989c5137e26541718cdf03ea059c14c802915ce33845738d15015e1edc40786dd12922714171890d057e2cd419a8c37032a33b43bb8bf317ee26cc5b38a0713a626fc4ca8cb918b6329c68687f30d6615840f78c1d0e12345c4188b210e6227dc55b8c4110f21134609816f10fa1d8c0338c6919a604da62dcae71a2a02bc3db880f0dba25244e282e3121a0afc59a8335032a1ddc5f989bf132a15f4619843d0ad61a34020877b1882113443e8067026e106c272872b0fe5338603a8247112619c41b584450b1a12c41cf841315ca0cbc66e827f087a0104089857d0ad634343f985610e5607bc272841b026e019c43e844d188207ac0a087090d71334e020841b191613942b5872a9a2f21143bd8141008221dc66e8d1699732fcc3bb8d15015e065415f8b35066a2b9c35c89c505c6337c0fa8167053226fc4ca896106d61114377858d073e104c5728cdd04fe0104089877b0ad632e46204c8b99ba1a342098c8b19a531065a18c2f086a172c427853d1a7212541a688df114e0c0a645c43d1a56322a69ccab702d2356a634c89f180e2b1c49d8c691a712b9e4e282e3186e345405787b7101e1b744a48ced135226cc5b38a0713a62b9c4e282e319be07d40b382990052065415f8b35066a31bc6038ac7186e345467687770c362fcc5fb89b316ce281c4e989bf0d6615842458341132607bc63f80c3058614d4590873113ee2adc43c88ed049602d42998c4119361fcc670853516422adc39889c505c6337c0fa8167053200a459f89510ab6035405789b3137e2db44ca8c5b0a6a2c8455b8731138a0b8c66f81f5167e25442ad80d50f6e203c4d989bf16da2654422893f0c4605042588877088a1d241cf85510ce208345728d4b09261bbc13f8b15187a044c0558c310ad63304395861509ca1f7c69f841b180a0a7409b81af00ce21f42268b43185e10d42e5884f06fa356c2c7810d061a0d3421988a700fd316e03a8247112619c4222858d09620e7c2a8814115ca352c5d98161025609fc58a8c3d0926044c0558c310ad63304395861509ca1f7c69f841b180a0a7409b81af00ce21f42268b43185e10d42e5884f0a7a0df46a68d5a99c3338455b8cdf03ea059c14c8c07158e02bc572827f0d7225841b584450dde12c408981410ad6216c39584e5083604dc033887d089a30bc2e5853d1a1634c462d4ce180ea091c4498671088a12c40a08ae5176609fc089856b10b61cac272841b026e019c43e844d185e172c29e8c5b1a6217e2573cd0d0afa10f41978413073e1634222896115ce241c35c4ae783de11e4122804f0d7233ac44089e9078d34be2268c2f0b9535361178d3196962602620c0af0afa10f41978413073e163422289610d712cd65838c37032a345405787b7101e1b744a48ced0eee0afc30d8bf313662d9c50389d3138a0b8c66f81f502ce0a640148b3516ae329c64d87f31a1a1acc2b08341188230dc5b389b317e60afc3bb8ced1a2a27141718b3516ae329c66f81f502ce2af45db80af0f6e2fdc50389d30d6615840f78c1d1a621edc40789c505c61dec422804119ba104c1cf858d10ee11140a089610e121ae2698c83116421cc44fb8879182634c42fd874912c2163435c839f02de104c3b18cdd0a1e01041388d4d1a7134c64188b210e6230744e282e313a634c40208cdd08260e7c2c6844515c131060f78075183a091c4498671088a17ec2c684b1073e15442098ae5065e337413f843d165a01040898d2b0ad61cac6208abd176e27144df8c1b05920bec0f584930282095c61e8b15186202ac6608ba50c2a2b3c2e58c2f089a1b844a8855b01aa1f7c69789810812264459782710482308c0d78b91061131066208abd17ee1cc44fb887915ce2cbc44181d2988320c45904d2f913e301c5638d470b8e321c6158b910cc534362608d0d1a5e28cc67d4ae192c21ae40b78109041a353e5778d4e9a63304c55e8bb7158e227c5738b2f04e20d7c2cb82410a1e351c3b1833313020d3404f82cb0812229c10683eb095e214446f8d3114f22fe4551838502212b9e44f8c13158e2644001840904ba26040fe87a71a8e34e446f8aa10ec62b9c04f820c965b28445964d5382fe2d4a573c89f180e2b1c19f899100060b2c204825d07d61c444c081fd0f4e1f5469888df04660e1453c8bf91522295c0884b35957a345405787b7101e1b744a489c5159a13046868d1f1a2a02bc2be843d065e104c1cf858d088a258459a89f70e6220c45904b3599da33ac35c4d1f9a5e28cc67e4acf957a2a1c54481691ab60ccc4c082cb08121df44c88bad0b2e2cba5aec55f04ed2b3666f81f502ce0a6468a80af19da0afc30d8bf317ee26cc5b38a0713a61acc2b081ef18fe0b0c29a8b210e6227dc43c8c130cca23b45668ca716ba1d8c2c684b1073e0504209832f087a34ac5678075048e0dac35c4cc1960a1bb269fca430156281c69f875d17460a9c0358a1713d92b3e5db88450a1e09c41a288a7019a016435c896103a617ec415820c959b02bc2be843d065e104c1cf858d088a258435c4c37938a345405787b7101e) (ReplayFast.packedGroup 6 0x32f42b58d410d712d5e68a80af0f6e203c36e8949138a0b8c4868b5709b530ce4e282e31a2a02bc3db880f0dba252448684db19da1ddc61b8715167a065415f8bf7136630cc68686b310f22a6c4d98ced138a345405787b7101e1b744a482e3121a136c6198d0d17ee1acc43c8cdf03ea059c14c8777186e1c5459e8195057e33ac33288ed1a9e0cd465e856b1a821ae254dca9b1a2a02bc4e282e30fe6329c0ca82bf0c362fcc6a9807515c201045aa8b2895370cd465e8b550ad5354e4e282e319be07d40b382990052091c4498671088a16341cf841315ca337413f804102262ca62b58ccf976e2adc6038ac7167a23f44df8997132a333c395846509ca106c09b80670b220a84190867b0dee172c594877502d210d43ea884f1302165c62e87e49a9f329c4e28d15015e0b8c66f81f502ce0a6415f861b17e61ae44b0836b0bf6091c1068d4f00e930ce15f8777186e1c5459e8195138a0b8c619856b197a0cd45f98bb7157a345405787b7101e1b744a4890d09b6186c2be843d065e104c1cf858d088a19c412380751aa609c44c8840913020cfc16587330efa20144368b51180e2b1c47e89bf132a1fcc39584e503a6106c441813700ce1644150867b0b962a1c5448169175a1f5415583dd153610ca5a9cadf16a52cd66038ac70faa0dd426f4c37832a345405787b7101e1b744a48777057e186c5f989b316ce281c4e989c516da30dc59a8d4500ea091c33884450b1a0e7c5738b071a1a0b8c572856119be104c13f81ef03ea33740b384b1053200a444981131926345430d8d4500ea091c33884450b1a0e7c5738b0715ca09fc4e282e319be07d40b382990052224c08984b1082633745b389d31366281c05787b7101e1b744a48c371a1a15840f78b35032a1ddc15f8bf313ee28044f787310e4e0cfc0018b2110b60b2c12e853518fa1c443d38c7f0e12295c52c8a910082050441c8495176608ba649cadd1926030c12b804102822c640f58bb310b634046378d3699272b9c68a861b1a8a01d41238671088a16341cf89c5160e0b8c209832f165a2c1467e8c310dda30dc64d8b150fe62b9413f8cdf03ea059c14c80291126044c2b5872b09ca106c09b806706d617ec2588b6713a626cc50380af0f6e203c36e89491a1a15840f78c1d19ba248424586b3194e2cd40ca8ced0eee0afc5f98bf7137e2db44ca8add10f2304c35c8c7f0e12006c0b78109008205044f68763041a07ac5d9810b1576170c680885b19262d0c5db8c9319e630ac05581bf1a5209c25a1cc2b066a21f42268b43185e10d42e5884f107212541178caf096934064e98c7d1a02295c52c833f00060b2c12e87110f4e2c92573cb57186d35165838b35186e345405787b7101e1b744a482bf13662d9c50389d3138a2db41718cdf03ea059c14c8d451a1a15840f7883116421cc44fb8ae7066a31bc67089e91a2a02bc59a89c505c6351461b8c9b0f6e203c36e89491a1a33b45fb86b3136620c4590873113ee21e40ca82bf15ce0cd46378d57182620c4590873113ee2d9c4e989b3140e15840f78921194e1edc40786dd129224345b68cdd0d1a322c2098b2d10b60e7c3938b190b1a21dc58a8cfd160a11143a48c3112c21bb435c8cc1020633cc38481090ec6324c0558d170282083455d8c2b06ce2fbc6484d578082304c5b389d3140e15840f78c1d124211543f9877717e626545aa856b10b61cac6ab4cb9867a1f8a573cced17ee271468a80af0f6e203c36e8949186e351468686b3136620c4590873113ee21e45b389d3140e15840f78ca713d20b8c66f81f502ce0a6459a81950eee0afc5f98b6d156a2b84020877b15ce3224670c5b916321ae46a0885a991320c45908ced17ee271468a80af0f6e203c36e89491a1a1acc4d9873113ee21e45b389d3140e15840f789210916326c15f861b13522fcc5b68c8916aa216a644c83116422ad45db8c130e6227dc65387b7140e3224393883116422ad45db8731194e281c4e28ae51a9630f458a8b0518621bb466081030ec6324c679850f185602ac13886971322000c1a2890908120974453863d106e1a5406682f101b6250c57b8bef17c932261cf858d088a1d244b086b9003605bc08489ed0ec60834085850f0b86324c1388c2b1a5135061b58d409a53069c694864c95c31edc66e8413073e1634222874915c12d6e1718cdf03ea059c14c80290b4a2b945ad4d57940e335c393877b167e25442ad80d5137e13943ef841b035e04dc033887d089a2d0c61784350b96213c41c83dd092a0c1418688df10ea12bc16584090e660bcc05984bf03fa10cc3d08d570a6212d4155875f08c62bfc6138c2b02e2324c111810319112b9e4e98c7d1a02295c52c833f00060b2c12e87110f4e2b9c5484cc199821c9a6a2cd45186d2b9e24a8c5e9923170c06d864d19221f8a4f7c9ef14021c9c42d8d009983040c3d88c92959b0d841794b199242122c5248a4d1632324a4f4c9c505c6337c0fa816705322cd461b8d15015e1edc40786dd129233b415f8bf713662d9c50389d313d2329c68686b30ac224840f78c7f018614d4590873113ee21e4332824b15ca1d8c13f8abb159a0cd463786b912c20dac22286ef0b1a044c1cf885b1a9630f43938c931862040c66049e99a2a02bc67689a913662d9c50389d30afa10f41978413073e)))) (q (q (ReplayFast.packedGroup 6 0x80258bcb17055d34366008d0c99eb270c4e48b41020a1b844a8855b01aa22dc07487f296a315f421e832f019e07d40b382990052169441787670dde09fc3388b51088a136c2c6862b073d2c8607884350ffe213c4ca8b12994f33f458acb0518713106296820e997f139465bccb70b21299e606894314ce152a5a0c32111fa1bdc33d8b40986328841b180f4987b2b1c60387d4969b296c63e8194969f2b1c603812311592c7e5478a8d15162a141908b1f169e219c1328b3b0dee2d344894cad81d232b26a5cca10fe532f6234835099372ce4269844d0329312e62587e49a1b1e6c5974b5388462f1445e4b55980e2e744008b950aad31861a68c61168d31963988c6498672c1c61989a91a2a277404b8b55015e1edc40786dd12922714171890d09b62d4c6868425138a0b8c4d98add065e104c1cf858d088a258464d4b538f6e203c36e8949138a0b8c4868b5309b531e642d87269967090c3024c9b8d7228a41e34add887a34ac56f81d299bf2b1c2e381310fa92d565838b551a2a02bc3db880f0dba25244e282e3121a136c66f81f518661b2c4ee83c517fa06543bb82bf0c3626a45f98b67137e2b7464d8d0d0fe609cc6598075048e19c4222858d09620e7c209832f19ba010463c8ab718661b2c4e282e31a2a186c6598075048e19c4222858d073e104c66e80410ad62fcc15f8777032a1fcc65e8c330d9627141718d150c3632cc03a82470ce211142c6839f082633740208d4b187a30c41978ae519be07d425881950ad602bc3db880f0dba252448684db132a2fcc4d482bf0eee238404b8add0fe61cac272841b026e019c6868273193627741e28bfd16ce26fc65f8c41087a34ac05787b7101e1b744a489c505c6243426d8c9b162a09fc4e280af0f6e203c36e894905c6243426d8d0d0fce09cc24587f31936329c66f81f5032a2d9c4e989bf159e172c5908c1b059207ac58d8cf496432c84512840913222cbc44181d296432c842188535166a26042048991165e220c0e94b35958e26cc5038b6d132e2cd42e384b31856194c49d86ed015633dc3b14c41866a21f42268c40997b1c5459e8cbd199e0cd263cc72710b631f463c8c6f01d22cf419a88b70e2a035465f855b12a21b842268c2f0b96125446f87a704ba000c55a8c6f066a2edc63c8b3d0e2a09c45978aeb19b132fe60d82c903d62c6c0a04cb3938a345405787b7101e1b744a482e3121a136c5f989a9057e1ddc0ca8c3315ba343413986cb13ba0f145fe8b6713a632cc4e28d15015e1edc40786dd12920b8c48684db136626a4619809715ba343421289dd197e33743468413073e163422289610d720f1c5138d2c997f2fcc15f8777032a30cc3f9856b0d96010465f8c330d9601044188b21156e15ac68a80af0f6e203c36e8949138a0b8c48684db132a2fcc4d482bf0eee0654470809715ba1fcc39584e5083604dc0338d0d0fce09cc2458ca713ba0f145fe8b67137e345c620844d10fa0cd46a38c3119f532fe38a8b3d199e32fa659c72710b631f463c8c6f1966295c52c8b3d066a1c545db8ab50fca345c19f80030596097438887a71522125446f4d178dba252448684db1936306c42286231636345a67bca39144627b428289e7123220b40cf8a130986105a6a3c77b158e2edc4d98a0713a62db43988a2508120324257899111be09c43f28a791846143c1af85970b361d8c6a3868f15ca24245d6852914de2acc4f889ed054e10e2512c731158e2edc2e2882313022cd42e3835f09661314615893b19321bb43b18a770736289467b8a6f19492b7605787b7101e1b744a489c505c624345a984da986730cc4fb873110622c82619cb07186633b456e81950eee30dc38a8b3d18f2345405787b7101e1b744a482bf0c362fcc5fb89b316ce281c4e989c516da0b8c66f890d03ea136c0b382991992329c68687f30d66158443c81ef018616e4572827f1a822d9c4e989b3140e15840f780c3138a0b8c66f81f502ce0a640148b3d18f22db444981130ad6216c65e8b191aa60cd26a0c0750d7235042b5885b197a2c6419a8ccf15c20102664cc331a2a02bc67689a917ee26cc5b38a0713a627144cb857d087a0cbc209839f0b1a11144b086b90b7228a40f78549109211e415288ef048a212c4a5804f10f21b3c0848c0e98672c1c6194cd797f21d925abc16b11d530ce6768add032a1ddc61b8715167a23f4269844d0dc225442ad80d518f2345405787b7101e1b744a482bf0c362fcc5fb89b316ce281c4e989c5137e2db41718cdf121a07d426d8167053230cc5ab8ca71a1a1fcc35985610916248443c81ef16aa15ac42d8cbd0e56335c19a84e50fbe06bc5db8ab5199233ac5b389b3140e271468a80af0f6e203c36e894905c6243426d8b571a1a33b45fb86b310f209cc4908c9b194e30cc56e81950eee30dc38a8b3d18f20afc30d89a917e62b840208b551912216c23a83950e4e2cb458a8b0519fa02ac6188b970dda040c2ab4cc98836090403a81370fca091c033833f0ce20dac2c882cb0bf61ae4150815b02de042400d867b0ec608344f685cb0b86163c4f383050afd2cb660d8a2b145e2cb41a38cc899d726cc67689c51a2a02bc3db880f0dba2524171890d09b62d5c6868bf70d6621e466f81f502ce0a643bb8c370e2a2cf40ca82bf19d619944768d4f066a) (q (ReplayFast.packedGroup 6 0x29865308231028133be0a08c4319dd2d6e1068d5516b5328613f872718823282668c27f19a2044a725c5cb020a19ea724c0330b95346668c83e8996732cc0554add95ba15442494e478d5e124a722c6b900ea2d344b083ec9c871ae44b080ae9a97352c18e86b89a4301d46908b4c9c8321b40e94d2b9a56074a71fc041087a1a3271ec041100a1f4a509c6cd1222284a71dc6cd009d38e62af862f14252e162af8359170938de2af85d29c6b157c04e4e33826a187a718c135131d38be09a85a69c5b04d432849a188d2233c4d04bad88d21c3c5d64e2b88d22622714c469007d389e23482f4979b0cf403c8bcc9c4b0cf42f289a09c470cf40648bac9c430cf41854e1f867a08b270ec33d0f91386e06987fb170928fe47287ef147d320e47284911905386647284a89c2f23943194e1589f20f044d04e1389f2063c5d64e1189f22252521c361003e290a707c36105e63622706c3610e662682705c361097d38261b081849c0f0d840704e0586c219ba701c361090138061b083ea98ff181c1958c7e93a3181c11489d09bff181c4254dfd8c0e1c6a6fdc567002a2e126fcc5670b0e274266cc567109233626fbc5670c9537d638a824f056d37ce38a83f308c937c638a88fd1679333e4898631070e0542590c9130c62333c5904def8eae232c5e64ab38eae14a45594a918eae097c5484ded8eae18945d64deb8eae1e626f4c7570c79379e3c98c829bcb1a646414de381c628fa6f0c1ab147d377e27b8a3e9bbb105c5094ddb85ba2e124f6c20913d9376624589ec9baf215463f4dd5825a33626e9c77f19b137462a48cd89b9f158466c4dcd895627426e5c441148537261dd8bcc9b8f208c5594dc5926e36226e1c193152137064548a909b7f01fc4d04dbd8b822eb26ddc7c3120536e649c86d09b6f06ec4554db58f6e02ba6d9c7f709c936c61f9811c967f254459f4ba989362ea26d7c86717530f0c5894d4d987233f268bcc251a2d349e6008d2698bf2fec62f4d3997f62f2c5e28d390a7a3532618cc251861342e5fd8d0a982f305c5d44dad982e00126d5cc25126936a661286a09b4f30943264da5984a0e3a6d1cc21060d3686608844e9b3f30443a94d9d9836096a6cdcbf709c536665fb88b49b2f2fdc2e64d9597ee1f726c9cc131171364661185f69b1f304c0364d8d97fa0e226c5cc1b044136264ea87a09b0f300c2984d85985212ea6c1ca2b03b9360660b848e9aff2f840dc4d7d982e04fa6bdcc210f5135e65fd80929aef308425a4d759842253a60ccc190a1135ce60c80fa9ae330341cc4d6f981a01626b6cbfb0bf126864d084329ad7300c0a54d6998560f4a6b3cc290ba9359661480da9ac7306c2df4d61984225926afcbfb055134fe61081c499a7308428c4c6998520c2262dcc290cc532465c487c0998330441fb4c8b984a03d26abcc250a0927a6615884099c3308433a4b25984200b2657cc1304d934a660984e699e730342c44b43984a1ce269bca150fad34065fb887898ff27543e649ef98261f82649cc110b652b9e60886fc97732ee403b4d45984a0142594cbf70335290e521895899cf2e746734a9b95a230744314acd93aa12545eb83dd02d214f469c87a1159a0cca652cac71949353e5698c1f0de92d266038b48969f2b045a74cd9940e336258dcc011635356e5eb8d5a99bf301c66f4b2f98022cba593cc07164d2d4e6148b52965b2fec6374c83973e320a5c1cc170fd62e0c2774c59958e3162686cabf1a1932265eb8d38999333241d14ceb982e2824506833716d613ba570cac717ae32926a9cc2505e1268e0a08877101d32fe234859299cf301c03182390aad2d0659d853916820a840ca4b1f98061daa599cc0308b9318e5628bf707920a3c2e64cad995a1af43f981d50a5a15ac6318b330e56085c08e84e5163e106c673819498cf2edc600821518cd2cce3f98b330e5632fc3a84c75867a1bc25aac81513ea2d5264ec493101e1abc36e499b9822041a590c5e7051210d4590899b132e3272590cc7516412d5e38b8789074e2d5a621c1f515bb033c56e832e994332843f94b37865e104a656c7f3195a30fa64bc65d012a29862898b5b899a352e3058b4d969a0edc6a54b51828a2c1c5a88ca716b52d3602286bd06fe2d3263ecc7d0d7a14b4530827e98fb065452c8c7c969b2d3413f4c6398c609fa52fca5f192e2cda52fca5f04fd2cde0ca8a5718f92c4e59b8b1299eb2c6467a853896332c6462189a3132e350258cc99f1992244a6a0c94d168933266648d4101be21cc1a14d419a821fa43da80de9a8300044478342999333246a080010b420d0a6a0c7e90636037a664c0df02c60d0a61bcc03053a218259dcc63042e298452f8647125e219c59d8912994b301c2e34cfb982214826a3c74f1897165c6008bb717ee312c3ee4d17958a2fdc00788370b9a0a3c0284b318bbe0ce2653ca3d147628dc6534c2f98561b5259ccb3904c931c65fd822e96932e7408189f503f5296e52d827f0a5a1af45fd8195169231c443283349937326c0ca844d09a630bc47e85cb167a26fc38a861904c930fe0ca8a8b150a113461f8c2f1661327e0748c9e996330543f68cb09a5b330c0d84cd993a607ba637c6db1786237a667c92f0aed30b603083a3129a30b267bcc030ae52cd63c08948944b1b744074b1b93ca) (ReplayFast.packedGroup 6 0x289c73b4f3197762c7a797cbd7191234c46854f2d8f36395a750ca271d4131865608ae105d6318278fcbcf1e3d34b66cb8d2d1b4d3cae263839b1915379e5148de69e4b34b46a94d178f362b145778d171e4a3962641c5b9136e2df45bd8c831ba53ca65ca8e649e4f1c245b48cd89e4b201c2838dab1a5a365a68bcabb192a317415c800f1a2e318c6d54f2399fe2cba784cc65173a1acc4908d0111161d647844b019aba0c542858b009e4327ec5c98ce69e3f08cc61e4ee39aba17bc2c08ee29e3b1cbc61c4eeb99963bac6da4f1b997a36525f1c55d1a752fae5f58be29c6f38dc23d4f198ed2340278bc61d1452256c5d08de49e2b288c2dc8f1397423c4a77ec9b71df92e064db8c6513ea281c49085b91452373c5c08b7b1bb2042c7324f138cda3792788cbb501de315a786cf0d1ab93c3e55b8ca49e1b0f3c2538ee29e173bd46b64f099cca2de46ec4a5594a629546eb4f0797aa3292782c77b1c913c0e045815d05f232ca780c1331c2e17f46b08ce10bc218746a84eff93ea2e547354efd96d21c246e74e319c62359277dc4711a913be65058a091a7d3bae69d845319892d865b08ee0988f398c6238ed0935f248450089af1dd639aa77bcd791deb2f2c6b24e2d9c5a21fa779c4c706c6202c52e4ef18d56322a651ca2319453bbe2dc8b61136e373a776ca291bc93bae5bd8dce9dd339ac4fd8d3519c93b9e6ae8ee39dc630ea772ccf1137e3aca659cd3319663b8e5198c389dc326dc4838dce9dbf27d440a8e689dbb30e461a4edb94461aac6514e7f999e26644ce899f1cfd3b667278d35196d3b5e6958ca89dab27dc08a8d0095ff2dc457f4ed39afe261c6ca4ed184823952767ca89150e37b2766cca70af93b2e4b88d6a9d932a0c5408bac9d8f27144e58cf116713b161b88e669d8739346978df114fe234c59c4b158f622c52760c21510ca37cc5904ebf9a4228943158ce3073e32b46fecccb1989362e6a48dad1b16108417b8dfd1379362e6a48dad0842362a75eccf116712d367268d2f14fe2ce25afcb5f16993aee320817310ca2f6c55a8eb9060a2cbc5dd833f1a3a2c7a75ccab50b2e2f6c4328e5919fe31c2749ce4f1d253ad675a8b2e9d6f296c24a8eb59c1a0cfa759ce4f18e53ac66658db51c8600344d14ea59c9e3a92757cab517ba3202756cd2f1c9a26fc59c4ea5967a3a946f84eab95722f746334ea993322674753c94d1ca53a964df8cf0992f2cd464b8a251b6a32b2751c82d1ced320e2dc8c829d432eac73b4e9f8e1226dc1e34b1d89822c7274ecc35147230e274dcd2b1c7d3a666368caa982b2ec453f8afb98e22bec7244afd95fa30526dcca3d147628dc6dc8c4316062c1468c4e97941e28244f58e429d2b28245058d3f0d3a334a749cdf1167a29fc6784b3b939634bc4e28a7f1c9a2ce25a0c1d51a4615ac65d8b409c932ec46b64b01960230ea745c9c516723a2c4e58e4918e62cec6688cf10ad632ea748ce8b139639246f88df319e22cec744ccb719a23a224ebce8b139627144eb869718ba341c00787a71b2e2d1c5388a750c0239245488b3d1d1f29dc53c8c709d1b28ec51b8a5d996634cc580cb01187127364e68cf096432c8452e86310c8e054252eca5914ba2d12745cb3116ad3a262b58d349d0f2f5472c4afb91ea2bea4f5c15713d621aa742cbd5156a09041198e839cb2311c61e4b41939627145a049cd9c9e29fc6394e819d0227344e589c51c9e33c45448a8714fe35046398c7a9d0327344e28c4516722a0c5408c7b1a8133566068bb719a9315e4e98be118ad2ea60308483109e244c318824f0ee21a6c5d44c9998022edc64c4d27984a349a567cc0117aa2b3a6d7c0610906213c48983871b5d39fe0308483109e18c40258ba89cfb2e7460383710aad279e4f386cd0ba2246269bcb6f0abe260c69b4e7b96e2157c353865499232dc406988430ca92bfe57f8361080203025f1ca410eae115c5f14af995f21d5c33f8c909cf32bfc3ab8707018135fe4e98757100635fa73bcb6f034634da73ac9e704d62462739ca4101462f8a738c9d3087635fa637c1e117f61b1c24a8c6e9cdf29e45fc82b099af29e466b4afb94f22fe40884d3d95f634f2736cafb184e05c2565cc0b159605f24d5c9e5180226aa607ca0f181d39ae5ce8c0700c539a65ce8c070749399e5ce8c0703f539965ce8c070aad2b565ff851e982b305456a84f49cc7301c56384de9cc3301c56388ac9cbf30140fb4e5d983e2b4c2d54e5b983e2b4c1f84e59976e30043f24c8d98023232640cc01176e320272bcc01176e09c272acc01176e13aa568cc1d15a205325d7cad1183a1b124decc15137a247a4dcc9b908d214745d74e5380c2120c42786471b5d2fa64dc875706e62eba564cc0915922fa25f2cc0915922f925f3cc0915922f9a589c94d109e23445894e5193e208ac36c4d839712157c08f8d82977328543ab86bb17712d4650a81431771327e3f98c9f035d2cc63f98b5116612cfe19a8b3f01aa156a678c19519e2172a697cd2f03292d5e5ab81949c9f065415083209c9b065422684d29883099438a85af08c92cf613287150dee2cf26aac2650b5e04726aecd5d055d310e15783230579336e1bd804119b61a32654cca906f53376171804119ba104a59bc2e3087a2cda671cce305c5325e64b82d105c5))) (q (q (ReplayFast.packedGroup 6 0x36d47d38d2318da32ac7268b05194e2c1c6718a251b6a297c63e8c451d522d146a08a7f1a4631b46558f4919ea319479c8f7716be3cf47d08ca113ea1b1c55c81e1092a36ec139871d084a248431a83dd14fe31b46558f4916ce2db45038cf5194e31945838ce3144a36d44f58b6d136e36ec50386c71572078424a827307ba2d9c53f8c65194e2c1c6718b931e962c5479089dd1f4a30ac1ff8ebf1f5a2f0c5e48bc7176629840068faf15623b9c20e8b031d393b9e6cb800f18a22d2c6378c5f15363b9a7d6cb671b7630ac5b68a0717263d2c36381e102763eb45df8bc117a6327c7c98c231f5e2ac47d5841d1f613eb636381e1092a31c43d38fab197a3eb27d2cdbb12422d247338c3902163e9467e4f219b7624847908b811a9927ae59f8bdb1d76165c7918eb918ce327c75b8c1b176631741b88f4f1716302c530800f1cce27747a5800d1a92305c6cb8b77175633f46098c3913d6294c5278a51186e1bac6608e3908f6303a7bbcdbb124229fc6538b0719c628946da8d2318da32ac7a48a5f18fa31147548d4116ce2db479c8a0719ea27546f880bf1d7e1ddc79e8f771b7624845038bfd02463bbc6508b9513ea3d2c6738d4c9eef241459f8f7719422e544fa8ec31e963bbc6738d4c9f4f3e9c55c8c65194e2c1c6718a251b6a31f452f8dbb027618d449082731ed6312c6918f6119ea31b474c8ea919562f845d88f7d14ea0aec6a08d2f0e9e1b1c7a18d951da63d544c3800f036230744f98deb1696314c7d48ca1102a2e4c7338e650516277c5168bc11ea53ec67928d969f5f1b1c0f08d951ea6261a7d6c41d1b2d3eae58a8b031d393e863638ab903c20f746218acf19122b3459f800b066632f47048d97102e0ffc7c4cebf127e0ea472e4b5f944a36d468a4a2d93e62ec45fd8e4918e2190464f889b1f262c8c6b583ff1352269c516845116ee362c5af4fa997ae2b847248b0b11d22b441ff8d0b1d7d312e4908fa718ca329c5838ce3144a36d463e8a5f1ed63dbc6918f6119ea31b474c8ea919563df453a8d411a5e2d5465080bd18953e9e6dd89211f4e31946538b0719c628946da8c7d14be3dac6918f6119ea31b474c8ea91e7a32ac5f08bb11efa35044fb8d2f1f523d545db8bdb10ca165c55a8a5b0d2e317468389810f4e3e2475c8d6d0c82327c73c8def0c363afc685862315f22c245708fa119412be656d8af89f13329c5838ce3144a36d47b58d231f523d5455a8cf51ec23a647be859714b60cfc4328c6d195634bc63289f71e7226c449086b317f62ff464d8ed51f46328411f8b5b1e9e3afc7c48c9e9f53329c5838ce3144a36d46918a5f18fa3d8475482bf1a813e9e6538b0719c628946da8c7d14be3dbc6918f6119ea3aa479e87771a813e965148dd89f47042422d8d009f4310dc7a74f9997a63e6251acbd719bd3b9e60d86231a922e946594b1587222b8c6924e9d9d3a0e4458a8cf915c63b9a74eca351d392c560de8b1518693e7e15d86c7176239c46bf8cbd02ca366c7ceca6918e13e6e0108edc9f3319046384d1f886e3b526ddcdbb146a347a658c987189a1a447038d81196235f25c6cbd519013e4e5c68f929f2f0aec0f08e8a9f2b2ecc5f78d7c9f27226c58d4f9184320a2c75e4f8f886e0f1475e4f8d97662fec0f58c989667380468e8b329e8b0dc47a28e7c9f170e7c6658c6f1d162f847248bc11ea53e263208f649f0f2f6c55a85971cb23c8c6838e8b0f4e39227c2cbb31af13e0e2cb8e589f033b1c6448e491d15310e24a8c891a622cb2763c6190a7a3b1a740c62b073e332c7408ce3151a2a3c6a08ea91efe33442b54ea99d52267c63d4e819d0232dc69a8cd10ad53dfe6228f7f138a26fc69a8ce3196e2a2c6784d199a32310a7b9cab91ee53dfe7bf8ce3139634d465b89cc9eff2a1465d8eb29ef73df47638a89150e3dea7beca8315023dee7548b449ef3165c72a4f7797aa2adc5448a8702d23aa461e8b450016165c6838e54939b27346224db995c636e26fdcf3b19c631dc61f4a2b945628c46fd4e5597aa39526bbc46b1b4635dc55188db1c193d364aa8f4c9b7713041c88cfd1b762c0c5828a391a31347e2608d1e9eeb28ac5188b849c5b2bc45798d591c5a266a765cb8f06623b2a72ace551d0d39be72c8e55856a3952599cb33163e02b47374f73842a2f546a34c4b8e9e2ae45f989051eaa2f546254f7184aa365465e8bd7001630f278dcf1b001535be2888a6d1add3dbe6918f5f9ebe37c2717c641061a34147178dbe9edb32d42bf4f6b937e348c7ab4d058c8234127b4cab717ae08cc3208c3d1ecf34c46384e7996e239e27b2c10d0476383274cce991e913d8e63b8f489ec331147afce991c993d7655a8f5b90ca165c5974f5990ca2cba7abcc771a5d3d566368b3e9ea72bd45778ab29ea324b47434daf929a36ba7a7cb8b1cf934161868b1e959f21945674c4398863412791c865156a12542cb8f2316593d361558e0c9e9728ac5188dda9e93393459c4f479cca3d1634e8e669e871b1c55c8bdb1a8d3aa67548c7a9e8307843638c6f16b2365279fcd2319ea3cf46228c6d1956393279ecea916413cee63b8b3a9e7318ac1cf8ccb1a96390c5128cad19c62cec6558d2318d939ce6918c6c953701245e58bb3153639ca62bcc210ef62ec462b4f379562369279ac7611e67) (ReplayFast.packedGroup 6 0x3a445838a9095af18ac1cf8ccb15ae2a146718b3b1a6a0afc6724ad79d16338c61f8d35057e3392569c61b19893a465428e4919c6306c5068a0917052a3e4cb856b1efe2a340a789f714b2295c6da89b512421acc315839f17fa3c6469d810d04762a3c55a8597162a2cbc3208697067e31547488a9115a62b5c6cf8d35182632dc6764a8f8ad618ac1cf8ccb151e15ac5428ce3167634d415f8ce4951f3a2c6718c3f1a6a0afc6724ced9daa34046788ced16713a465fe8dfb0ad62a1430c8ce318f22cec7a78c8519553dbe74a8dfb132e18ac1cf8ccb19a215ac7bf8a8d1ebe3dbc5838ce31416283c59d8e8b1d2218ac1cf8ccb1a4602fc6628a7517c233442b58d35151e36d47d289051c0633927d2cab914ea32ac2b58d350e3a24845fe80bd18f22e544fa8f291cfa222c0bc8c85120a33947c08fa518260ea45738d3a9de3288c4fc8ef09edf18ac1cf8ccb19a215ac7bf89971e7a3dbc315839f19962a1467187771d213dbe69a8cb70eee3a9274acc65144a36d46918f6b1e763a6452f8c7d1f4e3aa45a28e951ede3e847cf8ca113ea0aec3638a7517622f847af8273124218d409d8ab90e9e3d0c6ca8ed31eaa261c0078c1d17262d2c7cc8c9f06e23d147338a2d17823d4a6fccdf90a753d5e40a8f56945b2ec46388bf914593e7e5608f9f18c23afa7d0cc65144a36d47b58fa7132e3cf46918e991d2a3dbc79d8a5f18fa3aa45a28f391ebe3e846508e5f1f5a1acc4da8bfd1e322d6c49089f71e9e327c15f8f5502e6190458a4fad8c363afa72fc92113ee2ec415f8f551d72190464f8f4f086e31dc6974b15829e2ad47b2833f1eb13c664fb81091e313e865128db518fa3e8274acc65144a36d47d38d231ebe265c3bb8f3d12423a547b58d2314be31f47d38ea9168a3a6458a89051ea93a5674a8ca09c072edc2ba8ab90e9e36547a989869ebf3d7c7408a251b6a297c63e8d1314573aa46a04ee998022e4c7744f5f9ebe28ac4e28b0719c528ae7af8a251b6a3daa741cab9042a165c5ea8e829a332b245dc4f5f9ebe36d45128d191ebe36d45128a3d166934665838ce2951f08544828ce4951b18ac1cf8ccb1efa3a2c6718a8d151e36de7548b44947b2b8c51e8a3b146e36dc56f8b031a3132b657a8af107993d7e6328f5f14be31f46898ea9168a32b46918f3b14563d7c55c8f5f1a46297c63e8d131d522d146568e9918c22ec415d8a7517c21b1c3a78d950d22261c0078cb51c062d2c7cc8e5f1f5a2f047a94fad976231c45358d5894573afc6918e99057629d47a183ff1ea93e7e15d8a7507fe3dcc7aa4c61857629d43638bd718c22f5c5d882bb14ea1b1c06c874f1b2a3b4c4c3800f036237ac5a58c531a162b845858ad098c331847c38f9f1616261c0078deb16963924685877b15a132b66918f6f120a297c63e8d131d522d147af8e991eaa2c546508cad10023b0c6368caa995b3d7c52f8c7d1a263aa45a28d231e763dbc05f8ebf1d3224147aa8b1519422e545ce8b63195a2db44cc89971d2a04cc2428a2b1f5a3d7c52f8c7d1a263aa45a28d231e763dbc05f8ebf1d3224147aa8b1519422e745b68e95090a2e545b18a2b026629d45f08cad1332265c1fd89d11d2a04cc7af8abf17e6338c79c8815178e2f4464f84dd16be29a47808bf5176e3d4c4c34bf596522fd414f8dc918fd2f1e55f8c67157e2edc6c04fad93a23d7c55f8bb714ea2f845f98fad102a3a540998abf176e2fcc6718f3914d23c047c38f53130d3eb67d680d91f0e3d4c4c34fad992e329c7254fa598ba003c790c74f16513c061d48f011b930a145ad4b5f992e329c725cadf198d3c060998c1307523c045ad82e1016231fa58aca75017a3dca7c3c74f1b2d3e060b98bd11cdd3a565aa8c771a5d3c6e560874f1e363c7a7afcf5f1d2a3d7c4e189bf0c560e7c6658d2f19a215ac7c08db5144a3dfc69a8f3d1f0e15ac69a8f7f196e270c79e89d30eee3a927c0cf6b1ebd3a567b58db51d0228927c3c2bf18662f6c6724ec7821a367a6dcc10d19f538ee0a7877b165938be5e98e2e9ebf3d7c6da8a251d023d7c6da8a250c560e7c665899719a215ac7bf8f3d1c76319430d89cb1b6a2894315839f199633442b58d35196e33c474587771be2265c7bf8f7d166a36e459d8dfb1e7233140a782bf19ca26a47638c791f0e306c3bd8e3d11023a542238df71d2d38ee7af8db5144a2c1c6714f878b2e2ad47ac8d070f4e2f6c4fb8bb1167632ac6da8a25166a3e1c6bc8bfd1202190471e8c8511023d3c74b8e3b05a93b1e59d8ce50b2e2ad47ac8d070f4e31744c0869717b62edc0a78e8b176232dc5408be113963b1c7428f81162a392c73c862316be3722725cca515c22f546f88ce51c952c560a788451f0d29a618a850b1aa13d7e52f8c7d1a263aa46a08f5f1a463a645d889971e7a2d147d08bf3057e3d545ed8597156a396419f8cb51c0629a45ed8ab50b2e396434b8bb717c22a547a94a699d7219045348e5f1ab13d2e4408d0093d72ad472c4fa19d322ec45f08f3b17ae2adc30c8bf3057e186c7b48f551d7e2edc7bc869718ba341c73c89810f4e37245708e491a161e345afcb0915f13dde4fb881519eb10dc7324d139a463d827afc9971a463d7c7d387771e7936067a986969afb35f46c085851a253e9e6918f60994f329c5838ce3144a)) (q (ReplayFast.packedGroup 6 0x29e653c8a7b163d3b5e5698adb15be3b5a64bca8515be34aa598cb311e9234d46724b31937e34d46728d2e95a72b945694b6f8a1e2dba68dcb9702f62d226e5c81d0c22372a768cab517a23b42766cb971ccd2dbe4968b82951b2dbc5464b3782de355a73bca271ced2c1e5838b3715be34aa66ecb070c5633747668e3e99f333e468d4df5966237d25d4cb31175137065838dc09b872c1c6e14d5596623552548cb0715212a165838b3698832cc46204d259a4a346a771cd1b1a4a3c0c67c8ee3162d3a864c28ea09bef2e5459e4f1394423c4a649c2331cc539de5d182ad069e39da7c9c9f31f252ee65dc8d649ecf39fc6a04d77831a32925acc10f16552d765d58a1f0fb2043c73b4ceb869e2dac2388bab1a9134666f48d1897072f6c72b4efb96d6003477d4a3d817e331277dcba510123bea74bc59f07362d0a551cd9914c62d1a552cac104aa1b1c6cb4b3589962f7c6b2499f82a63bfa646cab9042a165c6464e538d8e16dc7c34ea3943e2e8c7514ef190363bc279dc9f3055a3e4a5abcbd90ca6329279ecb191e7931ee6228e4b19563932590cd2f1c9a2a245438c45133a2c8463d8e83168927264e489bf138e39347a48c4516423dcc7be4e999ed6348c74c4e4194be31f45a28ea91a463d8268dc39115be2b945698e411a352cc64b78b3116ad2d065a08f3a933b26744cc894d133e394a5dccbb909d13a264e189c91d122732725cc6d19a231e2684ce3f15be34aa6b5c74d1ad5329e0ea856b1a69340e66d8e3f15b234aa78ecdd9039a2c6a78bc523118230ac7818f171ac23c7461a4d539236354a762cb8b1d89362e6818d8a9e731dec5fd892d19313d4655e8bd71ea224b468387a71a153d165c58f4493af2adc51a4c6b98d63512671c46b01b2365a545cb4b1b892c566368b3e98ef31dc6f84ad3960a2b4a74aca751d293a065a58f98944b29d436382bb1da53a5615d8f429ee729d405e8f7295a72b4c74a8db51d02289274ace95150e2a245698d411d52348c7b04f7f979631c2569ce950c560e7c6658cd10ad62b4c6da8a251efe265c58a8f3d15722a2c6718d35196e2a245438ea9168a2cec4e289d517e626a44eb8bf31e723a54315839f199633442b58ad31b6a28947bf8997162a3cf455c8a89150e3aa45a283dd1516338c59d8d35194e241405f8ce5198a165c6848e4b166a304c2918d3b154a3e1c3488f6515462a847164b358c560e7c6658e9515a636d45128a8b19c626a459a8e97084a28f24ebce93092a07844eb8ab91b6a289459a8b831479275e66283ff19ca165c5ed8d0d1d723c8c4eb8bb31836304c4d18e9719d62d744994b8383c236d4665842504e63a5c5c18c1316b231ba552c3dd153e2a747164d099d06165c55c83dd14fe11ac06c8f870d22261c00781b118a232d46f58c5d1c66121c7558c8d0a1e2c0c6ac8d09154a35dc6bd803b175d392e6da8a251c962cd26adc1691ab62f5c7b34b159d2a18ac1cf8ccb19a215ac5698db5144a3dfc6328a89150e3aa45a283dd0c560e7c6658cd10ad62a2c6da8a2519c634d465b89c51676283c50589d51e720afc6728597156a1ddc749849510ca3d6419f8e0d1816186c4d48cc5162a34ec084876919263a5c6fb867c95a7319474a8d2318da2b4c5448a871f4e3aa45a28a8513ea27cc6508e83167d37ee06c8e3b16b32d647c34a8595a62ae479c8e951a462a146368cab1c9a2a245438fa71d522d142258dfb1e76325c6538eb71572112c6918f3b192e3ce46e98ab91e76048c4828df10d8e32245668c4300160ccc65e8e091f0e205c1ff8f889ba732845c989051be212540f086c71ba60ffc75f8dd51f0e1a440078f4d169638ec7208e3c9d6f2cfc2cb82151d06328475b8b67144a3cec4da8b9511a6374c52d82150b2e2ae42258f3b192e37545e1846b1c952f0e7c38691001e314462e848718ce32347c08bc3178a05fc64f8cc71cfa12147938cd914c230746588395088635d45518e0c94b702fc6904eb79be2078475d8f231d6e296c64f833f18ba2e2c702800f1ba63e1c6ea8e4b04060bec56f8aca9d0705a40918e829bab03647254dd396ce281c4da8b6d0432241c6e98dd51ba2385c7ba8a691cd52a1674a8d2314fe3d246368caa9e7f07847a14ad395a6345479f4ad39d2a348c53f8f4918da32aa63bcc771c99344e2cb8b149d2b3a547408a251b6a297c63e8d411a263aa27b7ca2914920f1a546ca271bb13d3e4fa8f4e9d2b3194315839f199633442b58e951efe265c5468f6f15a62a147cb8b0717b62afc363862b073e332c6718e8b14ea351a7cbcf6f15a63a54315839f19963e5c5838ce29f3732cc5cb8e6b19ce3e6a542ce950c560e7c6658cd10ad637ec6918a851ede265c74a862b073e332c668856b1efe2a345698dfb1a463d7c55c874f1f1618ac1cf8ccb1f2e2c1c6714f8b9f163a2c5838ce2950b33145428e8b19c630fc69a83ff19c92a162b58a8519c62cec69a83ff19c92a3e4f98b93102a39927c5c6c71b6a09cc315839f150a29d46718d95130e003c5a589a91f162e0e5048a0d183621145c189a295a718ac1cf8ccb19a215ac74a8f7f132e3cf46fd8d2315a63ce4315839f199633442b58e951efe265c79e8f6f151a296452b8dfb1a4636d47af8273029e2a3c56b8bdb156a165c59786971a0e1e9c68589a31d62) (ReplayFast.packedGroup 6 0x248468b87a310de3e6a68bc719158a311473a8dab0572314468b4ee399f22b8c5818c3a9db72c743f38eda9a2f2fcc66c4c638d8e12540f083c918c6345c0078f97167e2d2c6428c710ad62ecc6778cd09a4b33146914edd9dba3492589cb131a492c1e5838d24942328447714f179a4a022c0ae8f169f373e6c6924a69942229a2580ca11160132ce6598d249de73bcc6924f0d94223c32781cf031a4930ee5088c3a9a6734cc6924c35986a34926eeca111bb938e65088e38942728445094a3f942228fa6f0ca111bc135765088d5c937728444dd4ddf9422377a6f1ca111bc535465088d5094bb29746924b1794222c5a746ce8d1a492d860418b609b831c046e04bcf979e324a5d0cb97140239aa776cba11dd9363e6928e8d15be34ac5424f8b929a39346228f8b1be1371e5db8abd1b8d37fe6328b1d084a26d45b689971bb20f1c36781cd0a9a2c6c607835d1bfe04e46c74d25942234926dbcadf1d3531f60a78f9896431d3c6ca49c993922c827a5c9b11e9529ce5398a71043d297e52f8c7d1f4e36da67fccff13d53d6e7ad8e951a0e2caa676c619194927864f08e6a9d232f7c0958d6493c327847334ad7999e2d1261fce63153a32927c5c7771e792ab605e8aac9ebf2fbc6bdc5471ac936267268c4517873df45e14c93956e324a623c233188d2ba65d886c7057635b2575caeb15d238327cec2551559332675481e5057e332270bc6c7176229d45608ca50016260465e8b4b1f3a385a4fecb1d12422d526d9c94d1b6632dc7278db118ee3d8458e8341027630ac045815d142234947818b991dae2c1c73b89fd055a2e8c1cf8f3d1b0a332c3638c1b1c86310c74c4e1395862f5c6528981169631d40058c8f0d1e296452b8c65163a04ec5488f27193e3e4c6118af11b493b76045815d1db92b2658e892113ea2e544698dcf149239aa59acb350c4604ac5644da994e629bc5594f8d97aa39541af8e629657295c52c8dc0932b26547268c45141d3d9e4a68a89150e3d9a73dce4d165639ea64ccd35163a04ec6558ce51f2632127a7cb1d12423d3a4f5ca5914ae39245968f49092a29ac6728a910d2e27aa67acb8b038e33d27accbd7156e2ec45408be1176e165c4328f591ed232647c68697067e341c57f82c9001637bc6528b0915f132665fd8c9893c702f47564ce199c2278c6694aad958232926d3cda7155a36a27bacab91ee9386e2db89011dc9379e6f38c911c352a2e5458e131d9e121c0b28d891af60b645964d898c9e3622545c44b151631ba7cbc691001e34745a58f269eeb1b1c3a78a751c2f0aec6ca4e9793f23a5a634cd85149e31a2569ca9d1d132ec474c4c9b97f614f464d4ae595ca3a2274ccae51d3139065728e409a07340c5694d099a122b4a63dcae518f5392e5728e4a9f4f2b947d34acf95ca2b3a7b5cae51ed539ce5728e729d9f2b947674ec995ca3b2266dccdb15a5388e5728e229c7f38fc5694cd195ca33426decae51b7932a66548ad2975b2b945d64ded95ca37b2691cae51a4532865728ca09ba337cc7544e6182d21dd47304d75959a205c6214cb198da32ac5a64ed3976a03bc7694d9d9cf237ba521cc451e7a1d3c6228df1144a3cf275acab510ca3ad26e5cdcb16a6290c6b38a9f08c62f2c5f78c711b39336638c846b1f0d3c9e1828f991776341273ec4951c75331e56989d5078a08647618f3d1c7e125455c8dfa978739d47564a7b94ee29ec6f74a5b95ca3b3c3478c8895f729fc30c8bd717623c7c57d4e3d878a2bf26eaca891cfe2d1275fc28b1dbd384e5728a89150e384a7c4c4951ab53b865b382191dc135566aa8b3d18e620ec4828b191b5d374e41d89051b5d3ade7268c451be21ddc79e4c83967a37cc7be4d3795ca3b3c2ba844b1b362aac7c34b2b88d60fec7564e9b9d362b4a5accae519a13b967728f3c9c8f2a1c5408cbb99763b924dec16d15e63682517ca3919f12bf64e68f7d167233c473aca89150e36da75ec46b07f63af251cca3914662c0c5718c3a945725344e68a2b1efa3af24f6ce7513d939ee6228f3c946337cc79e49cf95763692507c94d14563df47564a2b95122a1c5154b1d942234945818b05163928465088ed69a4b2b8c6924a099412283c2504b07960e2c4e51b8a3b1db927f658c899d13fa0ab45cc89ab057e36ba790c5751e4135f6414827b1af9282e5058a0919a52da63848b691a913aa679e8ea9057e07945894c2d95ca34d465b8ee5133a2c6479e82bf03ca30b268bcc6517b6345a6fdc5b70d8e37ea6adcab70a7a356a6a3c2151572351a5d4ccc9129a2ea279acba3032e3cd27a2c9f51e893cb65ed8abf1e5936be6648dae9ef7273c7bd4c91946232424ddc9bb1cf529f653e8ae515f939e653d8e78941b283451789bc94c3391c5304dbb94461b8c45883c712662b4c2128dbb16b22cac5d58d3699ab300466a4d6f86d235ba784ca011e112a6e5d88a9a9e2330847884ed394ea3b4a59acbed166928965d88a249f4726c47d14c438a7a310a682cbd31a093d062258f409ee32b047b84f2f8a7a3cba795c9f91e5535de5608d769ef32ad47bc4f1993623c62514ca29190526be1e289ae98cf2afc6334ec593ea3b12783cabd1e0d395655e8e549e3f2adc78f4e87957a3a1a753cb191d4d3df658c8f7c963f1b2c6e74f319e6235e2772cee51889))))) (q (q (q (ReplayFast.packedGroup 6 0x2acc6424dcd947e37327b1ca071ec538065418a811bd928265e68a089ec33d8463b87771e79381e1a08b1c9c071f9c58e4c6991822c72643c27316392f362128b1c95ff037458e4a6392422c72674c6351639361609d8b1c9e3f081458e4af58d662c72760cf731b253e2e4dd8b84976b37cc6644a9d9e0e2a747314a379846165c4a68999157a2f545818b05160e0e7c6658cd10ad63b6451b8bb50016341c7ae8e871cde3e2c6558c6d1a46331405f861b1d812ed64a68b0516062c1c1cf8ccb19a215ac58e83411b2632cc5da8597157a2f545f08bb715ea21947ae861919da1a5c6838f1f1ea230ac6ce87a7171238f460d8d851722327c6428d231956331430d89c895eb32d45828b03160e0e7c6658cd10ad62c741a08d9319662bbc56f8af5176a165c55e8bd515022f845db8ce90e022a5474d8d811b8e3a1c7378a631ab208cc7c58aff19562f346368c871712348c5c88cc50bda3614634895b177533a64a68b0516062c1c1cf8ccb163a2ed42cb8bd517c22edc78f8f8b195631b46918e4319d21a5c6ce8b891c063b5a674cbf31d0d28de5828b03160e0e7c6658b1d1b2632cc2cb8abd17aa0cfc7ae8e6f1f1632ac6368d23198a390c79a8ed69b27165c6c98597146e2af45f08bb70d2e3d4c54a8bf3192a0d2c683800b0f4e1a5c6f48e0919d2381c7008c290b2e2af45ea8a7f17c22edc5ab8ca5187a337c78f8f031cf22b6c5788af315be3d4c54c8c651bde10fc5f7848907561e3453e8be51ada33546578d711cb635cc6748e0514da30645654d739ae6335c7064a3797e63a1a6c9c33f17e63a1a6b8ce0918aa26f44cd88f31a9d33561a5840d19aa35c40868d9297372e6c04480f31abd372e7418e749ab7341c72a4cf5940233d2538cf0315c12f0e7268c451786326c53bcbd71c7a2cb424a8eac9f3b2f5c7ce4b37940a288c59b4e3d8c323922664ccc91e7935064a68f3d1ece391c7728e7f150635025d0cb9714022e844f08e3c975b2eb453b8d6c975b32f45d68a6f94de29c46ca4e1b9072386a603c10d0b8626f2552cc851c962ace1e28f4e9cbb34d465b8e4f150e397467289051ba139767268c451be21ddc79e4c11911a256c61a4d639c120f7453f8d6318222c1472e4c1198ca04347b28c11100e2acc4de83a913713496668856b1a6a32ac64c8ce518da0d4c6924a5b94b62c7446083dd1912002c65e8acd13022d2c6378aa5102e304c60d8bf7129a26644cb8c1f13aa2fec6038cdd1ac2296c6448981169631bc6c78623159a0f740058cbd154a205c66e86c7163a230455b853d1b2a2ac46098c1b092a356c5fb8cb91c3a38ac6a1833313aa2f5c5fd8c0718562a6c6e589c5146e28ec77c8b131b1a23ec23389ef1c3230946b44dcb985605a454283dd1b9535866b08a0b19a637e46c64dcb9a562c1c0c8852515d6372a669cd6113ba334a730cdb51996268c7588e43174a2da26e0c00b1e1e39846e04bbb96062c1461acc391869304663283130b3638326a8c9b5163a10944d48da3144e3b5a792cf251f0d368e6d183c695bb288c40d83c694ab2b6c66d4da38a9a1b3a5d7cab90d8e12545458cd90e32261c0078cbd1bd62d2c2ac8c6f059207ac6598baf08c6368a545ccf915c6357458b8c390592017c2318a8a941f39346228a0f136a2c7452a8add102a2d345b385b91b9d2b7652a8f4f1c9a311450789b5163a27d44908e691e5239945248df1170e2dec5c98dcf1e922d347be80b10d8e0aec5d88a7f1eea2ae47ad800f167e2d2c6388f9917f224a46428dd70ad601ec6688add1995380e1a78f3294ab39346228b1d124229547018f4f1c9a31145078b6d163a2e744fa899d167624844df8ee116ce3bf46978d511c9a311473a8c1116762e1c5cb8b93172a2eec6f84d519cd6339c6f18d511bbe378464882271bb630bc5d18a12985f30bc6c1881b14323b6a52acf49169a3df44fe8edf1be2295415d8bb114ea30747388cbd1ee9295652a87411f49295658e892113ea2d3440a8e65170e3d2472689fd1be20aec6228f7d0d8e2ec45078b3b14aa2fe463887a7197a3dd252acb1d124227d440a8e65172e2e1c15d86c701623b7c4da842514aa375c6498a5d00f6288c40d8f75078e003c0068b4b1c920b24095805519ba29825ddc6c703c2112c55c8bbb0d8e12540f08cee97773e1c6ca8aa717761e9c6838e271e5a2cfc64b839f199633442b58c85061a0c146ac4bbb95721b1c24a81e1089631bc6388bbb1766318c24a830d060a3c9c71782491c2231d4713896b1b8a15fc40b8b110eb63972631cc9f1a4636d44d1839f19ba0b246c74cef801e3e5c5a58c5d18e23cb45d98b3f19de3214771ccd10ad5380e7a78e4d188a283c5b689b5163a2e744fa89211c06304c40d8fa5137e2d9c77e8d2f1b9e39d400d8ee31bb22b140858bf31cd23ca47328c2b1be22e1c5c981e118c63e1c0d88cc315de36aa701cc231c9a311458e89f51676248476d8e031c9a31145078b1d13ea26fc7708d2f15e23b8c5828aef1a2e3e6a701cf49169a3df44fe88151dbe02c46f88e6517621b1c15d8b87172e324c5fc8c710f4e32f47ba4fa593ea39346228b3b163a24847a48b4d1efa27f440a8edf016237c47328bb10d8e0aec5c38b9719262fe463887a7197a3dd2649ca551bae35441428227185d3e6e56f8e9a9a2f) (q (ReplayFast.packedGroup 6 0x15fa523cf4f18ee27f47618c6d19552d4e58b82c916a528965318ae31b0a34547628c2b13ea38fc66f8ab91c82297c6fd8b41150a0e7c665874f173a2fdc44d8b1b13520ffc5098a25148e361422c8f3b19f228e45454a4795b632a2512ccf91d32289460e82871c8a30ec5238dfe9427298c76281bd0f62284a532ccdf1a2a39046538cb714be348c5938ebb1ed638fc5a08a85073e332c6018ab917ee165c5358a65162a24141ff8c771c3637ec6908c651e9e394c6c28e3f18ca003c5a58b2d05922b6c5818b0519523cec6594e539ca63dd41018e451d3234ec5e2c9d51a4a35444ee8b4c9eff2f147bf4f379b0a1d3c5fb87191e6e2ffc2cb8a65162a27ec4828b1b18ee308c70d8c6514c62ae47628807185634b279bc7190e9e2ae46328f4f17fa3cdc3488cb51ab13cde7298d9718ee08544828b149ed7319452f8f6b12aa34aa7b5ca631b0a3aec68a8ec518563d3c5fe8cdf14be348c7b58b570e9e3cdc66f8a5f0e9e345455c8a4b14c6297c66f874f1a2a2ae468d8a3f1d560cfc65a8d5894972eec0108a3f1d560cfc65a8d589e6f2c547c98c2317e63cdc2078d2a9e6f2ae42bf8cb50d22077c79b8d949ed7298c6328ec5037a1ec45dd4a139b0a3e4c22c8a131bbd3aee6328e411a462c9c52f8d1516822d545318b1d1b0a27d464f8b6d13322e7408180a5021620547ab8cb118da2d9c4d98cab1bb238e47358bfd1d863aec58a8b1b142e3dac5258ddb192237727b5ca171426377a5abcb0516ad2d565318d1513ea39945fe8d23193e297c66f8c6d19562d545318bcd1c82348c6368cab1a2a27d47328bfd1cce327c66f8a5f0e9e2e7455c8b41137e274c7b58b671366234c4ee8ec30d8e3e5c75d8d97162a304c6e78b1d179a321c3638ab90e9e3e5c6cb8c1317a630ac5b68b9d148228cc0de8021148a2ebc6ed89a907fe33745b88f6f1b160e7c6828d4b1996268c68e8e4510ea342a6e7cdcf0f623c7420e8a2e9e3b2c1c1cf8ccb07fe348472289a91aa20f1c69d8a270406340a5aacb4d1e922d5463b8e818d8e3dd45d88e81001d287658e8d85143a286478e4dcf9b0a2c745b68ddf1bc226ec6ed8dcf1636284c0e68a1d1bb1373e50c8a129c732c7408589f516da2e7465889b31bb22d9c0818a471bc226ec6ed8a1d1c712c9e5318b1d1c82348c52f8b6d1a2a2e7466f8b4118ca27d47a28c9f14e23d1c081810b19622d9c4d98ee104322c9c6ec8dcf1cd629345348de11ca226ec50e8dda94e32ae45ca8b9318ee2c547ad81e11d753d1e5318f469a2b361466f8ab91c82297c6918ca10e9e319468a8a711d062c544eb81231d062c5453f8bfb1b661b1c3a78bd7158632940058cbd1b2a2ac470949d7920a31da538ce9914ea3dcc05e8b1517e6365478d81b1193e314c4828f9318ee29c41568ed69a2b36146348e41194231945638cdf14be1d3c6918999132e2ae45fb8d151826275c4ea81231d062c547d3800b0d1e26041998d43197a38ac7108e1d197234e47208d2313ae337c52f8e83162a3e9c0058e2702d21d3c55c830d1c4a2a9c578857e9c4b390452f89d71a46337c0918e83162a3e9c0058cbd0e9e2ae45f98d949a73327c4828f9317e631dc6118d95188635d45eb8acd092a34e47c48ab11836307c7128c2b17662f2424a8a9b182201546b38b0f15be34f2608cd630c2236dc6088cb29c4b38942d8874513dd389671289551ac23a6a7b8c6c71ee1275e68a8cdf1c82297c3a78d2315723a6453a80bd13ae002c65e8bf31b29275e7b98b15017a29d43a78ab9120a2fcc63b8d9517ae289470b89d7130e003c0d883db161637ac5a58e3315a227a40958e3c9a2b337c7208a5f0e9e348c55c8d151d3229d47b980bd1b322c544c3800f036237ac5a58c531c6624145f98c7717ae289470b89d71c7a23a45858ad1025627a268acab902463a0c58a8fa7001632f45f98f869f4f32244828c7696af2b8c67c8a2f1872357266fcc6519be348c52f8b571f4e2c545ed8f5d0b2e219468a833f1a0e34743d38e8914be2d5c6918fa7162a3d7468387a71a2a21945ed8acf1c7a3a62744cca11e9e327c3208e891e622b4c6bc4fa79f4e332268ace411f4e3cf468a8cdf1a46297c5ab858b1d12327c7a78ca1159e3d6474c4d159a2a297c5ab8cff1d0a2d5c52f8f5d0d2e2ad45db8cdf1a463d3c64f8e8918da32ac7a48be1152a3d4a742cca1159e3b0474c4cff9f4e3cf44fb8cdf1a4633fc52f8b571eba325415c834b1a0e0b14005833f1c12315434b88650b2e2ad45ed8bb7158e2b3c74c8619176233b45798e85146a30f475c8b091b3933fe6508e79196320546584e7994c639945cb8a3e9d13297c5ab8f5d1a0e1e9c4328ebb1d123e6266fcfa71a46297c6538b5717fa319466f8ca1158e2adc5eb8e791f4e332273ccb15176e3d742cb8865159e1a5c19f8d07192a3a147b58e9918aa382400582c506960ae473c8cff17623d646c98a35187a33b46f78af31d722c2639e843f161223d453689e915f2353c5778a371a8a3d4467d8d2899bf3cf41e28437169a31b46554b579c82348c7b04e41929a390251fca3f14822c146594a3f960634ca679cc87182e35245d28a5c95ff2bfc2708cf29f0727144e589cc960f2c0c5828b0699ff21945ed8cff1f052c7e58e89ad120e2d9c58f4ab398da15ac5ea8bd118f2) (ReplayFast.packedGroup 6 0x3bc456e8ca917be188c6118c2b18122fb45dc4f419e82188c76d8b5699e73e1c0078b4b18de306c3118845135236b46798a630362314c6328c891942321c6da8e4313462da45d58ed69943328468d8a3e9b0b31944f981e11572053c4a68b6d1b0a3e1c609841d16ae288c6078dd917760a9c6184d85829e12541ee86911e9a34aa674cce900422eea6f5cc85167d2a26668856b1c9a31146c4894d1a5e2a246f58f3d1ef6186c7038b07073e36146c4814f18ca25344d6843719ea0afc68f8f19167e304c0b78d3b190a2d5c11d810d0b8619041868e151379361663c8cc9162937ae7bd8a891d5a36247ba800f1696261c6f58bfb15722fdc7268a431b0a2f7c574812b05922c0c5684d85947e33446328ead1512362455c874f17f62fdc7268a431b0a2c1c1cf894d136a3dd460e8c511dae3cd4513834f1c0e368c20e8c071a7528465138ed69b0b2d5c5118c1d147e3c4c5dd8ce91d2e31e40548b149db7206c76d8ef1063228fa59ac81b1db52b5e7258b3e950f39845ab4a899a5e39346f88a89167e392c4fe8c64951336244a68e4d120a37c2633cc6715122a1c56b4c679dca2a0c5408ad69b97296452b8bd51b963dcc6338d111b85305e5b58c1696a315ac69a8cb6982f100c60b4af7800e07445f684cb15ee2cd45a84af5869e3cca76ac7371da92ace2cb8ab51d0e39647ae8ab319962c1c1cf4ab39be239346558c77170e33442b58ab318f23ddc7498d35196d3d8e5ce8c791ec5338624c8f4c9cc306f43d88bba9d4f393c6f989fd1dfe234c4e64a3d965607847c34ebb947a3aea78fc49917c2341c3d38697176e2f6c7248a951ea52e6e78f8b9a99eb298c67a4b379c062cda5d0ca631741265675d8b1d176626547268c451d4e2cec1398e61192e0e7a6d1cbcd1b452b765e68adc9947380c6514c6998d233824f0ca6313c1347e57a8d1e9d9b298c7664dff9b0a37fa7a5caf51e953bb67768b1c96c32d8458e4e979c063a5a762ca631d89327664e8d149e273c4c58e4ce994c6346a75fca631d7d3b867708b1c951b2a3458e4efb990e3bea799cf33163939de73b8b1c9d433a8458e4f359e6a2c72751cea316392d765ae8b1c9ad733a46b54ae395c62842774ca631dd13bc67018ef09e8b298c7a24f7794c63dda7d1caf51f453c6657a8f18951f298c5474f2994c63ca2765cce91d953c267848b1c981f380c7954f0d95c63c3278acf151639362e6438d8a9dbf298c76f4ed595ea3b524d7c9af16393bf677e8b1c9dd73bac75d4eff94c63bfa61dcae3187536b64d18d149693298c5a44ce794c6339a7bdce431d75375e6eb8b1c9a7734ec68a4e07998a3aea6aecae31ab93a7e5e68e9e9bb7376c58e4de59bca2c726eccdd916392c5e5718b169d633ac475d4c319c0630c258dcd851635305e6438c16964733a459149ab9b0a26aa735ca631cd539a65318e689ccf298c7334e6594c6399267bcce919ed35266438d489abf3c7c6af4d3f98d234fa62dce0718b5322e7018c8a9aaf380c6ab4b2598d22c924cfcbcd078d2d0e7018b429a032bd46804b0194c62c044cf4f839f063dea6fecb1d1d7633746818a3f073e3cd46fe4c4196c62d9c6204dbf892a21946df4b7f842a3e1a50ecb7d16fe2872675cc87179a2dac4da899717562614513847119d61b3c6d68da31112303c71b8a0c96f7321c5be8b7b1a9134566da8eba96032b8c580874119f129ae5ed886502ca1a5c6388a6b1d0d337e7018c2b19162d5a75dcc6514c63aec6028cdf1a2a297c6918a710e9e2ae44fa835f1cca3d1c5fe8e41162a085464f8a631a46390458a8ebb180a337c68a8a5f14e227d47328bfd060a2f4474c8a751a8d327e64f8aa114ea3d0a550ce9913aa2a84740833f18ba3814706800f1b2e2b7c74d80d90406291c56582fb1e453a067ae8ec318da32aa720ca631d76301466f8d151c82297c6918a7113ea39945fe8e8114c636145e68ce91802337c68a8e4114be348c5388ebb180a27d47338c2b1cca2ff47a3873d0e9e2ae4601889b1f26308c5f989a513520ffc5a08d2d18261c642ae841d19ba34841cf8d3b199639147b78bbb149e349459189df178a34ba5a0cb411a2a284c5ab4e81993e0c1474c8e81120a31da553ca2719513aee5318d8519be345452f8d2314e21d3c55c8b411d762a9c5548e3918ca3d3c762866b17fa30ac7a18b151f26284c5f98c231b2a06c46618da516ad3d0e7a78bfd1e8631dc4fe8ec318da32aa71ccc651c82348c64f8cdf1a2a297c5388ebb154e2d0471c8ca716aa2ff43a78ab91eae32c44698c770d8e3e5c6ca4e3994c627d45388e6b1c723992653c9f51e8e08646584a71971629c464f4ebb9a2a3aec6328f4f17fa337c6918a5f18ca345475d8a470d8e298c6c28ce915c63aec68a8cdf194e32dc7208d2314be2c9c7b58e3f18ca3b14615837113ea3cdc55c8b4114ca2fe424a8e991eb63dd458a800f11362c6c5098cb91646308c67c8c2708a22d4a532cd8515c6299466f8d151c82329c65b8a5f1a462c9c75d8f6b1c7e3cdc3a78ab9168237ec56c8ca91e763d7475a833f15da3db279dcb1514263cec67c8b1705922cb43d38e2713422bb42bf4dfb964e3dac71f8cdf1572390452f8dfb14ca34546538cb71a463aec79b874f144a2c547ae8f5b1e463ad419f82fb196a38147078acb006a))) (q (ReplayFast.packedGroup 6 0x37641538f15160e0e7c6658f7b18ca36244cd8575151239c475681690e9e2b0406c8f870d2206c462a8c5315e62d3c7638c2b1de13c5678a8bd918b2002c4c08cbd1972366c6098cdf1946308c7af8e9e9e2b288c51f8f1517763a5c4168d029d3f332c7bd8dad1d623a7a4cdcd89129a39347148df1160e0e7c6658eba9ce32fcc53a8a8915822b1c6c48c0d130e32f47388d8914ea30340d88c530d2231544c389d3169a39347148df10e9e2a245608b07073e332c5638c1d1336304c6c48a75181a06c4629800f1c3e343c4c38de90d2231547268e291be21d3c5448bf713922b04583839f19963094563894d15b62b7c7a98bc1155a3b4c5798af11826332c25e86031c0e34ec0868da09da73a6c3298ed311d2364475d8be514cd266e5788af31ea62f045568c2b1336332c0798c69164a235460f82851c0e36e469d499b9b6e0f6c0e4899b18ca3bc47bd4e719ce22f247a94ef19de234ea789ca3f1e262eea714cd890e9e2a245608bf7160e0e7c6128e4d17f62f5c3638e2913a629fc6328e17176229d47ba8a43169a30ac7b88691001e06c460e8b0b161a1cf462a8e09169638cc53b8c7115e62b7c60d88e914da24a474d89e91a9e31a45558cfb1dd538a66c486c7160e0e7c6658a89129a3ab47a48c891f123dec0058bb3144632f46d68eb11dfa2ff45448ac11b123e1c609894d136a267c60689dd14ea3d2278fcc13183a267a544ca8919962c1c1cf4c0d8e9e2ae46ca4c0f944616546074c5f944e2e9c30e8de495572ec45ef86231ad93c8653a8f209b37366c5558d96951339346228d891512317c55a8f7b181a381c24c8f1f1be238a479e874f189a35f40128c8d1a0e3cfc7268c451e7a2cec542839f17fa39ec71f8b61169a3d2453a8a9715262ca460983a91a760a145f88dad01f234fa79fcf871b2a036453a8e3f16c23d226becd891512317c7bd8c0d1c0e39346228f1f1be238a479e8c4d0e9e253424c89b5156a2edc654834f144e35f473d8e3f16c23d245f08a751652304c4cf861d1e7e308c4068f3317462c0c6994f3f991a3d4c34b4d7d944e36244a6834f136a3e1c6ca8c1301b229d44cf8e3f120e3d2269fc4711a7d2fc65f888c71af931364a6800f18ba2b6c5818b05191a3aac6548c2319663ad65d18af49e3f31947268c451b123c7c71f8b1f1e7a3a5475a8f48981b39346228d89129a02fc6f88c0d189a3a5479e4c0d9b1239344a680bf1be23d7462e800f1a0e1e9c688869710ca13846068597156a2cec542839f188a3ab47a483dd092a36fc30d8c0b1e7a078479f8dfd147a3ae47bf8ab11836304c5d98aff1b5a308c74f8d19154d31366c4861b1299317e56f8d2a9e3f36247ae8d070f4e21945ed877b1e3e125462f4f1f9b123d7455a8f1f1d5938a66c4877712993ad66c4874f0932165c55a8e4d137e274c5b08d2f1be212546fe8f5d1d6a341c62e8745001e28f258fcd89129a26d458f88811daa2d3273eca8d1a05283e5fe80271e32344c69d4b67976e3d4c4c34dfd83c23c8a5d5cd491756340a779c5951de63e5e5118d569b0b186c79e4a899b1225345448e4d188a3dec1ee8d851c0e3aec1ff861b1be22fcc59f8f3d1c962ae40f08f971b2e36546098ab11bfa33646c48e4d188a29fc7a4894d0c363cf41018c1309c231944d98b671676277464b8a0f1cf92d9e4cf8a2316ad37f66c4894d14fe3d247708e4d188a186c79e84e1136633741cf8dfd16ce31bc3d381651c5231346818a15144e2f9c4cf8e9f183a3e546d64b67983629fc7a48d89129a3b8466e839f18ca3934622861b1e7a07842708b6713662f7c0958dad0e12305c5bd8d491b762eec5d58b571692336c2658d1517e629fc66e839f185639347a48c450e1230cc79e8ac51e4a35445f14f979b12253453f8f4918ca3dec7708e4d1d7637c46228e070c363cf40f08b6707fe2cfc5f984e119a215ac0078f97169632146378ec51e9e306c4ee8a5518ca39346228d89129a381c1ff8b3f19a215ac75d8df10c363cf40f08bf31f2e32140078b4b18de3b141648ce894ab33741cf8ce9025636b46a48bab14a933a66748a3e9b0b31945448cd11b0a39346f88d89129a3b0c63c8905162939f61cf8d3a9d8739346f88d89129a29fc7a48b67136627545ca8ec313ea2b246738bba9b0b36240a78a89092a0f746c288391cfa21d47a68cbf01b2254c6958cc6997f2a246c288391b1239f43d38af3029e12541ee88751e9a32fc65e81651a6e3b1c6958cc79c9a311479e8f7b18ca2a2453f8f491b12296459d8a85073e34ec78c8cc71d522b5a763c11b1d8d36166c4814f1ef625345448a7f1e922d9c4d98cd11ec639346228b3b1b0a31946688a8914fe3d242b58e4d188a36244a68a5917ee33cc63c83c518663aa47a78bd31bd533ce5fb8e4d188a332458a4d859e7a2ae40f08d8503c22ae46c4814f092a0f746328a7f1e9225347708cdd1c7e0e7c6798a7f1e9236244a683a91a76283c4ee8d5099e73e1c3488f4d1a55361663c8b151a12241c6c28a85073e33cc59d8d89129a29fc7a489b318ca27cc6848d85150a0e7c55c83a9083a34ec7a08b3b1b12253453f8f49136631944f98d091b0a2a141cf83a91a76107448389d515622d5c6328b35179a380c50f8999132e26d41a78595078e2824795861d120e373259acedb166a) (q (ReplayFast.packedGroup 6 0x39766658f7a9913332c668856b191232ec6644c4388b23b5a6e8cbef1d213226665894d180233442b58c89199633442b5894d1d6e300452c83ff1c0e2fcc6e88c431cb932261ff8e0717e632244a68ab718022b1c005868f13020ccc6a18e1d1cba12545668f2f18863e243bd893f15de2f246b14c89991239726e8c623120a3742595ca9f18462adc5958e4d19962adc54f8c2319a215ac1ee81691a6a33945ea859719020cfc65a8d589657332c668856b16562cc46838b8c953f2a7c632894d1b963b5c50ec9f3136a2db450e8af49b97332c7bd4a9f99963934668856b153e372c69a8ce4953f332c7bd8c6519a215ac54f8e8318562b8c69a8b37196e389c7724a9d80162cac5ea8abd15392a7e6658e4d19a215ac69a8ce49d07332c2cb8bd5156e2534668856b1d062cac65d8d071e7a39bc30d8e069c4f26740b483dd0b2e2f544fc8c2b156e389c61e8ed7153e287c5a18d570d56304c7168d3a9d07165c5ea8ab702d2398c0058d0717e639626e5cccb19a215ac6e58e8319752b965958b311a0e3d72713c597156e296452b800b0d1e389c54883dd02d235624e3cccb138d2c6658c8ccb99962676583839e97332e640c58b1a9ba7374c6aa4b4f82d22d3a6aacd5518e62672515c0a5189d3bfe4fe89991dfd270621b83c515f929ee3518dae987f3b3c3478c3e9b5338046d48a7b15213e366a18c951f1a31924ccc8d315f934062978d0098db31b462249c7938e33442b549c7938e34d465b49c7938e26644e08a2a96332b9458c4df1944616546ab4e4f9c9e320c6f98df1137e39d46784dd393862ed26e1ca5714b2370a4e1cedd138627046e94eb79dc6393a673cb9511a6339a58fccd10ad634d465b8e4e9dbb36c47278cb71a6a15ac6688ccb160e0e7a771cee3196d2a2665d8f3c9b032b1c6c04c4599563932771cee31a6939367268c4515123cf476e8c65160e2c7c1cf8ccb1ef52a265448eb7193636244a68ac10d8e30847c38c131d5a30846c48f751d6d3ab67568f491f12310c5d98c1b132a296c1cf8ccb1d3e28447bd4c219b123adc3638a8915823b746108c9b17ae38a44a68b3b130e003c0d88b4b18a6330c7198bc31f3a28d461e8c1b18562b8c614899b1a5e3ab45d88a7518ca2a1456f8d2a950b35fc39e8adb150a32a460e8b0b073e31a44f48ccb18262bbc6a28c231d6a3dea4cdc16915113b7675b8e2915123b745ab899b03622a8c6298f9c93373b744cd8cdd073e38a45ab8d891d6e1b1c5448ac119362f5c4a68f871aea3dd46098ead1e923e2462c8c431766350c60d8e9f132a289c5718a3f15ee336a6bacedd15123adc64d8ac11b121b1c7c38f751d5a35d47bd8cdd1999266e6c48eb70d8e2a245608c9b17ae266c6bb8e1700163ab465e8d751f0d3b7676e8b07073d3b766658f7b199639346228f3d1b12253476e8e4d188a3cf466c8ead15123adc5eb8ab714d60c0c6c78c53133633b2535ca6b1c9a311479e8c6513ee2a246c48eb719b23ab45d8814f19363da455b8ccb19a215ac697894d135a2f5c7148ac714b22f0c6858c711556306c49f877b1b5a3ac45fc8b0716d63aa464e8b57147e2e946a48c1d1afe2abc6ce8af90016341c7ae8b3f190a2e443a686fb164633dc0e68b731cf92be65448eb717ae33b40ae8af89dbb186c7034c17801a305a535ca891b123adc7268c451e7a33647568bb1029e326c7b48ab7199633442b58bd71c52253452c81650d1e29ac5e18d0b19da306c49f8dad1d6230ac5718b07182e32747548ba516ae2cfc76e8c850c2a2e4462d4cd99b1225345448eb717ae29fc6198f489d6f36244a68eb71c9a37c47148d89129a2d5c66c8b4d1e9239346f88b3b16c23dec6658c97073d336666c85751d76332c583839e99b336245a68ead1512048c5608e4d1be233640d88c53154605a45a74cd9929a3e1c66c841d19ba333475d4aa3951224ec6c7cadf1d35266e7148f0d15112d367268df11c522a246228b3b13a62d344cd8d89129a39343bb8df093373cf405e8a751336363c5518adf1a552a8e542839f199633442b58aa31b1225345b1890517e639346228f3d15122e6c26e89c91e3637aa551cf0d1c7d363e6c4894d017e363c551841d1c0e332c583839e954729d454480bd15822b1c6c48aa3130e06c46298aad17823d4a6c7ce2916ad3c3649d8f0d19f1266e53a8a89017a38a4571899b1c522a2453a80bd158236244a68bc117b2363c58b839f19f2332c7388a7515122b045638f53130d39c6551841d1d75266e556800b197a36245f98c0c9c5339346228d89129a38a479e899b15122adc583839f199636244a68e4d188a38a479e8e710c36381c4f1814f136628cc5108c2b14922b844c08b4b15563c4a510ca21129a26b45b68a05173e37646658c651ef60a9c64549b3960e0e7c6658e4d188a38a479e89b3160e0e7c6658d89129a39346228e291e7a39c430d8e07029e2a2455b89e318562b844c08b4b155628fc2cf8bba936726cc5dd499b8eee37c24d9ca0518ca3dec1cd8a23191705bc6454e719c9a31147148f3d1b1225345448f490eee37c45eb8c3293c739346228e291e7a36244a68a8919361ddc6f84e29951238a409189e29c532c1c1cf8ccb184a2a246c4894d16da39343a78e291be239c47568f49140e26cc4cd857518ca3dec4fc8a2316c2) (ReplayFast.packedGroup 6 0x34d462249b19dba303c2b589b513623d9c5444c459dba303c6368c79196e319c6228f231c0e3b4434b8c951d9e0ae47c78f191a7634044d88a2302de3c22680ccf90b8601a46d34c33936227d468f8afd18660f146808dae9e47319c11f853f1362347c6d78a1b98662bf2622cc0f18da31e42b58c67190a311467a8afc9dc71ec47714b6d96062db476b8a1b142e308c4a68a5914ae303c7318f631e463a845ee8eab0d2e341c548869518ca3dec4da8c771ef6295c52c8eab0d2e2a4468387a70d2a36fc3a78ab9042a31740078ce3129a26d46328c0f1ec6392c75b89f5151a042c6fb8cb298ef381c5838c771ef63aac6838695129a37f46e882c91b5a33ac6db4c7798ee31e44fa8a8d021627d475b8f7b136a308c607856b167a37dc14b899f1d3e27745f78f4f1ace359464286a90eaa3a6a74fc99d1d3d37de7708df71e8d3c8e611894d14b2295c607856b1e462f747578697152231947bd8f85136a303c7b1856b1ec231e44fa8a8d021634d475b8cb7153e3cf47598df311a63ca2791cc0f0ad634d46724b6d9cc62db47918c6496db2db47458e8d1dae3194607856b16d633425b6cb0318ca296452b8c0f1cc615ac5b68cd115ca3d7434b8b6b15212b96607856b1a6a33925b6cc0f0ad62db45728c0f1cc615ac7c28f7a96db25345b68f7a9b7f219424a8ef69d43303c2b58d3519c93c8e5818ab9129a303c7318f631e463aac6838c5d0d2a003c7508eab18ba003c52b8a590d2e2a446888d07042a165c55c874f129a37f46df8a3d1ef6306c3118c0b18262bfc7034ea19dae3dec4da8a271d420d3c57a8dad16fa2e246bd8b0718ee31e44fa8a8d02163adc7328b3d17fa27745bf8c13133d35ee5ee880d1af53c8e607856b1a6a33926c2c0bf1be636125b5cf851ef53b8e0de8bba99a333445ee894d181e3d8c7258eb713ea3dec4da8af5153e2a345be8f3d0216399477188d31be53346607856b1a6a33927c2c49517be34d47258ce510ca3d7468387a70d2a3bdc7c2894d1c0e13846688b6b0e123bf47708bfd1e46306c1648baa9f0b36b40958f849def2f7c311880d1ded2db64da8b6d181e398c7b1856b1a6a392c75b8ce513ea2f7454f8f3d1dc631046f98ac9172a339c4698de31bc23d3c77e8c911b062e1254fcedd1866311c59e4e639cc62c0a4e1c9051385398e7318a9f18562b8c621865313fe32cc6f88f7a953f398c54f8c3e938720ec6d74c3f9dba30fc7038aa587fe11b46d74c3f987e303c2b58ab71db22a9472789c31aa92a965ec8f9d04aa0bac311800b13022d2c5d64c3f981e15ac5ec8ab7187e32ec6644ef393f23bca75bcccb1d6d2c7e6658b1e9dc7332c7718eb298cf271c6334c45988a332c5524e4d9c9a332c6924cd1999633442b58d35196e29fc7a48eb319563cf4739861b19892c1e6658eba993332647264b5999962d6264ecb07193927b658c89ec98f7332c63d4e4b9996392c6224ee99dd23932648c9c71921279e58c89e69b5b26746d64ba99632271c5d44f7b99963dea667c9c7199d303e6658cd099cb33947264e8b99963a2a69dc99d1a75381e6658e069b5f2c644e38dae990b32146224eb1933a3ac2623c9c716321ddc6234b3199963934668856b1a6a3392731cb031996398c54f8b3118562b8c3298ed7196631947bd8c0f18be2eea598cccb17b2308c55b8ac71dba33442b58c3f16622edc76b8a1914362cac6d48ccb133a3dec55b8bd9187e2b1c3228cdb1f1a395c6d680071a0e002c7ce8d771c9e2d946db84711b3a35226d4ce071b522d72623c6a31b5d2d7666589c71632381c7ce8e4f1d762d726d4c00b1b52323c5778af11b492c166ae8cf89cc7398c5718b030ca632cc6158b051be227e46324e63953e2c0c66589c716322adc5638edd19a215ac5ec8c3f16622edc7318c47101a06fc7038da91d223e7472780bf16b93a4666589c716323b74668856b19763cf429f861b1b5d311e4ce8ccb138e2c647318bb71dba2adc5ec8c3f158e311c7bd8ea11b5a3a4466d8e4f1c0e3aec0928dae99672b7c74d4b0599963dea581cb03160a32ca5aec1251b5d36a64ce868f19122ac46ae8da919f22fbc5ae8dac99b72edc5f785471aca13a45778da89cc7398c448895f19b5398e66589c716323b7455b8bd91656398c7038b390016341c5f98e5696733e747278ebb024a36ba66dcd2b1951398e6658c45138e2c645958ab717b2311c7bd8c651dba33442b58c3f0c8a3e3472b80071a0e002c7838e631f3a35dc5fe8c051c9e2b6c66d8b611a6a321459c8cb7171e33c426e8d9d1abe2dd45b18ecb1b5d36764ce8c1b01f23672595cccb138e2c6455b8bd91dba33442b58c3f19763cf45958ab717b231945db8ac71b022edc005868f13723d4a6c0ce6306be39bc34b8be91b012cae703861b0a7e36ba644cf530d1d393e6658cd10ad632247274d9d9aca2fbc6d64e9197de2ecc7488d9d09d1322669a8cb6953f2a7c6448b2a9abb35745828a39187132266218c891d4a32246658b4f1cba002c65e868f0246253458b8ccb129a26d45a7800b197a1a3c091874f156e3b5c1ff89a9144e11647038bf31a6e365460980d9083a3c7c558899f1a1233e45f5861d18752c5e58b8ed707fe11647038cf9083a34da752cccb1b86314c7ce894d19a215ac4828d35196e3a92621cc4315c5)))) (q (q (ReplayFast.packedGroup 6 0x2f845b64a8395062db66328f7b16da2b1c76e89f317422e646d78e771dad2e865638b6d055a3b5a563cb6d158e2e84010817b17752e865d08b9719762b1c55f8c6497432db45638ba1004205ec5dd4ba1972e3b5c5638b6d18ca3dec52c8ba099772b1c5b68cbb02f600845dd4ba19e6a381a65dcac719763b5c5b68f7b1e6a381c5cb8ac714b2319265dcba119752e5e607856b1a6a339255fcabf13ea2db45cb8c0f0ad63b147358c8517fa34d45e88241196e3bfc6c28e4e97432db4607856b174234d465b4a598b2e2ad424c8a5914ae27d45b68b971852303c2b58ecd1d8a39ac6028bfd190a2f447c08697067e31745488d1d1c160f741be8d8719c238346e28b0f0ebe39b2563cc651dae2cc47258f7b158e2a745b68f351c0e289c3228bd5157a2c14287841d15de395c5788c6a944f30ac513882d1d4627e474b8ef31aae32cc3e78eed18692b1e54e8c2b16da3cd47038abd158e2edc76e8b6f16da2e8c76e8c0f0ad620b469a8af5166e32dc6a04b6f96de2af45638bb71ef21a5c5f48f5296df32ec5b789c716321ddc53d4b6f9c9e2dbc34b8be91ea52a7654e89b11f3a393c5b68f351c0e2f3c74d864517aa2af406c8d77031a002c65e8d071b2e141c72a4e9b9d362d845b68edd181e15ac69a8c85196e2bf426e874d17362dd45b18ecb1b5d3bce614882d1de52dbe5b78b0493633b74607856b13622a7465d89f71a6a32dc4dc86a30eee36ba4dcce4f13723c1c5fe889f1d36220476a8f4b15fa1d645038a8c93732af45638bb7001626e46444a9d957a2db44a68a9d1d6a341c6118b8c9e1b3c346594e9b95be3a6a7cecbd5157a3e7412a879b001626046298cbd169629ba5e7cbcf0482356c0054efb9df636b261ac4a7079e30d25b6cb6d1dae303c7318f631ba630ac636856b1dd234d465b89a5172627ec73389e113ca2bf47c189db13b227746278b9313f6399c4f28ec5169228ac5468923163628646ed8de1138e379a6f0c9bb1bc128ae4f28a2b0216376458d4c4f989e289c54689ed13ce38d44e28f8b0a3628644d58ad5163526964d28c649f1727144ec851b1f1526966078e631ec62db46368dd318562e4c4fd8e671dae25344d289b502162a324d2c9fb172627946278a2b02162c6c4d28dd9942e3762636ce631c95374e6328b031ef63b74607856b1a6a32dc7318dd318da31e45b68f631dae270c7278bdf13aa2a944e18e4f181e15ac69a8cb713f6286c22c8e65102a042c57e89b71519399655c8c2305d6188c4fd8b931cca2ff46b68bad0f4e323c20e8af11b4d2a965528e06975b2f7c5d64d6d9aba33e25d6cbad1ada1a5477a4a1b93f62e4c4d58a1d1b5d275676e8cbb13aa07946d749d59976275450d4dd398ca2c0c6e98b6d129a3b5c1ff8e070aea3dec4da8c4513f6303c7318f63151a2e4c5fb8bdf0c462cf46118459021639944e78bfd18de35b46e18bcb1c612cf650e894c97ef2db44a68ed707fe3b747bd89c3136a31144fd8c0f1cc63d8c5468a271352374c5fb8eb717262cf4770810b1cce39944ee8dfe9ba73194581894d1d6e2db47bd8dd317be377c76b83ff1c0e188c0a789cf185a35e45968bb317fa36b477e8c73199130b6607856b092a30b24e7c7a7191e28746118af115de35744e78cf893ab275415f8ee49bbf253476b84591439374e75b8dd316d927164e289dd1bbe2e9c6f24c459cc6392a5b6ce6316da31145988f7b14022c0c607856b1a6a32dc6368c7918ca2f7455f8c2b13ea3bfc727879b145234445c1809114463a9a500cf7b1dba303c7318c4518da31e45988b6d18563d8c65d89b11402303c2b58d35196e27046ea8e6b1cd2381c5c38b8b180a32147378a01138239ac5bc8b871cd23b7c6198afd135e006c7554e6f956a09047378697196a0cfa514c9f517fa39ac7348edf02062bf45148bba996b347465a8a7914e637b2755c10b1bb13616686879b1a23341c62e8d110f4e003c5374c4596da31147318b031c96361455f8a5914ae165c3a78eab0d2e0cfc5488c65196a303c2b58c2b1d8a32141828d589b0b36147254ea79aba33e2511ca23184620346ab86e31c0d361652b8a5917ba3adc6c2869715220f7468387a7067e32d468e8597156a30ac607856b1d4e219424a8f31190a3b146564ea794ae29645ee894d1d6e361434b8a9107ba0cfc65a8597156a30ac7538cac9e630c146c388531e613a9e607856b1a6a32dc75b8a9f1d4d36162cb8ab5129a3d747378d851c0d3116607856b1a6a3392753cea71e792db65b68b31188a3dec5818d5d192929be5378e8f1b7932566078e6318da31e464a8c23101a06fc7038cf90dc63b8c5018f96992b319464a8cb7181e15ac69a4c95957e303c7318c6d18f23d8c64a8bdd1332393c3cd8f2d0d2e341c76787a70d2a3e447858cb2992b3254607856b1e9e32146128bdd04823b4434b833f1a0e3b3c34a8dd113ea2fec4fe8b011e522bf4602810b136e3bf45998a8d1b5a2ef468186a91ac937467278dd11b5a3bf457e8e611dbd325667c8c0f0ad6398c6368c791e9e32147688c9505722bc45778da49e170b242db8f0a933327f44cc4c4596062db45988c4518c9375630d853f1b5d32ee76e8c0f0ad63cf465d8e471ba931165ee8edd181e398c6368c790ad63dec622880d1c0e3c8c69a8cb6988b35746078bdd0ad6) (q (ReplayFast.packedGroup 5 0x1e9c34a89f516da392c7ae8d070f4e2f6c0a78c0f0ad631f47258c0f0ad63d1424e8c851e3219046898d3a98fb31f46428f4f17fa39243bd8cb293eb3cf44e689f512023c124faccb31c9620540a789f5181e15ac7a28ebf051632146158e790c823bda63ecb6d1eba341c3d38bdb029e2ec43208c7d1af226745074a87950e392a735cb6d1c9627d45d88c0f0ad639ac7628bfd18fa32126f9cc65129a303c2b58ed91ef62fcc6f989d31c96303c2b58ed91b6227f46238f3d139a34d465b4df39be63cf430d8d3513a6392c703894d136a27d465b8ce51d26165c55988151a3e10dc08a8fa3067e304c69d8c551eca08ec0868af317f2367c60f8dd69b5b362c6d64b9d973a392e5b68e4b18f630f476485a300161e9c5f98afa987b2db47bd8e4b1c02261c63d8c3d156e31944f98ba914ea02f45ec8c2913a6392c61e8c0f0ad63b644828c82985330a46fa8bf311422d1c703841d075234ec76d8b56975330f45da8c3d18522ea46fa4c299c9630f46d7883b1c9d2ea6382883b17512f665b68f7b1c963b240058c7b187a2f646148f0e9c97392c4a68c3d1ef63c6c1ff8e06985330a44ff8ae29e372db44e9894d156e303c2b58c0118ca3c6c5558e77155a18645d88bd7029e385c6768f6913022d2c6858e4918e236b460d893f17f2332460b8c9d1a6a32646428cb7097227343a68b23113a1bec52e4aad97c22db44a68ab717e62ed453a80bd181a2ab44c38bc11ea539de5718e771dad2aae5b68f1b156e25346148bd915c62ab45558bb49e372db46328c0f0ad6300478d86191762053c7b48c9908b23b5a78dcb6d129a303c2b58c0117e62ed453a80bd1e36326422c8ed6955718640a78aab1a6233b2556cb6d14ea02f42ba8c0d18922ab24ffcc2913fe30ac3298c431be232ca5dacc0f0ad63b644828bb4987b30f45988c7b18ca2a045418b6d156a2f5470086971c463b247438abd17e6396263dcb6d18f63df261ece4b18ca2db461e8ec11ef62e6c607856b1a692e6e65b8b9b15be2db47bc8d07093225344da85971ee63b045ea8c0f0ad63b646958b031e722f3c5828e3f15062a046838bd5156e2b6c6e08a27195138fe71f8ef31dad2c165828aef1a4e34ec786852316c63b545184f0d95062a0455b8f0d1b8238fa5e7cb6d13a625342cb8d2b1d822c0c79c8f73139a3cf43bb8e929737381c5818f351dad2d8e607856b16c602240798b9b179e3c5c58e4bcf89ba2f3c6424f3996da18645d88f391ea23bec71f4c3d981e15ac69a8ce4957b2db45f08bd5157a002c1af8c3d152a2bbc6e34e8796da380434b859b17e63a1a4e9c9d316d92a065408b6c97c3) (ReplayFast.packedGroup 4 0x3ac459883ff13e237fa558cb6d18022ec455d8c65129a303c2b58ab11c922ac455d87a7191e2bc45984e499f32392464c8e4d1aa6308c48d8e3b106e343c6b74d539802303c2b58c991c9a308c6a94b3193ea36ac48d83ff1c0d39265b68c0117623e64724877b1c9927ee4fa89fb1c952e4e4fa8b931c95300660089f593ea2cc44fa8c0f0ad62f845b68c0f0ad627d474a8d3519c92f865f08d3519c92cc65988e4b1d92393c5a889fd18c92d464e98b509d932db470086971d921e9c2d18bdb1a1a0aec3cd824118292f865b68be113a6392c4a68c0f0ad634d465b82150e9e2ae453a8c65160e392c75f8be116da08545db8ab914ea0fec5908f53130d3afe6598ebf0a160c545dd4b079d262c1c5b38ccb16523af420e8b011965332e665894d1d7615d460649f593ea2cc454189d315022d1458f8b591b62311c6414a8195062a044e98e4b16da303c2b58ab51c021a5c5a28b1f1a6a36c465b8e7f15fa33d4642824117e62cba5a8cc0f16a22bf25acca8116b2333c2b58ed91b6127d663289d316da3dec4fa8e071be6303c2b58d35196e33945f98f5d17b6341c3d38c7d1e7a27347a2890113d60b245818f351dad3d166598e4b1d7e142c18a8bba98fb186c4a649f593a62db46f9814f1ef6303c2b58d35196e33947ae8bdb1a0e))) (q (q (ReplayFast.packedGroup 3 0xffc703890515762ae4607856b1a6a32dc20e8f21001e2d2c6618c2b13c239ac7494cc396da27d455d8ab9129a0ffc703841d1e4206c46618aef15e236aa67cccf91dae116450e4abb981e15ac69a8cb715762a1c4fa89d313f62e4c725894d181e15ac69a8cb717e62ed466489cd13c2392c60089f517262db45d88bfb185631944a68c0f0ad6272c15f8a8f102a2ff434e89df19662ac45ce8f991932393464283530972246c3bd8d6b134e26a45918c571e222ddc2288c1d1b59315e4808c56957727ec5c98e4b13a627d44f089cd19912e765b68b93173a27d44fd8c2b15763dec3d38165191e35fc60e80ef15e2) (ReplayFast.packedGroup 2 0x2d1e5a380d91c0d2d466ae8b5096b32d645a24c679aba319a725ce4b172627ec4f04f7797263ddc7254a8f93ea2a3c7254a758d3a392a4d5c9f513f62e4c4d54b6d94ea2db25a3cb471c02261a5a2cd5d15062d12700cd5d1c022db26aecd5d13ea25347bd8c6519f227d45b689fb1c962e4c4e9894d18ca)) (q (ReplayFast.packedGroup 1 0x32cc6d88daf13562d1c1a989f4968f2fcc5a34c0f98ca2d445478bfd181e15ac69a8cb71d6e36c47bb8c671c9629d455c8b6d19662fcc5a383ff13e9) (ReplayFast.packedGroup 0 0x6328b511eee2d6455c8b511eee2d645b68e4b151e29d45fe8c0f163e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000001000040080040000000000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000001000040080040000000000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  exact peel_all [9,34,58,66,102,106,162,175,186,204,235] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b81,b87,b93,b102,b117]) rfl
