import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56875785)) (leaf 58384685)) (.fork (leaf 137997233119323) (leaf 470624609051))) (.fork (.fork (leaf 4563499) (leaf 57269049)) (.fork (leaf 61026049810471) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 132506252353737)) (leaf 112713566560333)) (.fork (leaf 118208171548823) (leaf 226))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 66524279119913)) (.fork (leaf 4506061) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4366867)) (leaf 4210959)) (.fork (leaf 4489725) (leaf 5014111))) (.fork (.fork (leaf 106115288719541) (leaf 4325717)) (.fork (leaf 69825364418591) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 657)) (leaf 53582199)) (.fork (leaf 56908557) (leaf 53689057392))) (.fork (.fork (leaf 623) (leaf 133)) (.fork (leaf 67627146567723) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 117110136348821)) (leaf 4342043)) (.fork (leaf 53330676293663) (leaf 55417431))) (.fork (.fork (leaf 122606218076303) (leaf 43488321625)) (.fork (leaf 69826572574767) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 51129505521691)) (leaf 54122937)) (.fork (leaf 132505178595533) (leaf 4342021))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1158778375661147563935220793428)) (.fork (leaf 1247920940039705215139034103928) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 69827109511223)) (leaf 137996964552795)) (.fork (leaf 99509359501333) (leaf 123708011454621))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 35736342749209)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 4555257)) (leaf 54680061)) (.fork (leaf 138003407855771) (leaf 132506252353741))) (.fork (.fork (leaf 58203051) (leaf 442032743119)) (.fork (leaf 123705863954577) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1247920940039705221737177874552)) (leaf 4210999)) (.fork (leaf 70926889607261) (leaf 4456929))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4506063)) (.fork (leaf 970605443289509498214958530568) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 437468783299)) (leaf 85218258313243)) (.fork (leaf 4210951) (leaf 134702322327605))) (.fork (.fork (leaf 4424177) (leaf 56711925)) (.fork (leaf 1015176725534081272640691126410) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 693292363247137775041065943048)) (leaf 52231030431771)) (.fork (leaf 439213826761) (leaf 54628696190))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 5021748)) (.fork (leaf 66526426767385) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 138003542139035)) (leaf 4227357)) (.fork (leaf 58384761) (leaf 132504104607917))) (.fork (.fork (leaf 4210971) (leaf 70926889590897)) (.fork (leaf 69827243532351) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53332287234073)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727060930605) (leaf 57252663))) (.fork (.fork (leaf 4588009) (leaf 52228882915351)) (.fork (leaf 114912858284177) (leaf 70926084202577)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1188490447982663666200514658400)) (leaf 69827243728959)) (.fork (leaf 655) (leaf 679))) (.fork (.fork (leaf 4276503) (leaf 757673105447744466510940487698)) (.fork (leaf 52822711) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 120406926254107)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4358441) (leaf 140203907735759))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 124805778268291)) (.fork (leaf 4407703) (leaf 56154801)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 56630151028807)) (.fork (leaf 101716973658265) (leaf 92919001391241))) (.fork (.fork (leaf 106113677861009) (leaf 4424081)) (.fork (leaf 120407194820635) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 990414902064898750246649167888)) (leaf 4358525)) (.fork (leaf 44) (leaf 463107498759))) (.fork (.fork (leaf 58384681) (leaf 56351433)) (.fork (leaf 4391263) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1158785629363652716749034913876)) (leaf 4424093)) (.fork (leaf 437334549187) (leaf 124808731320451))) (.fork (.fork (leaf 66527500754985) (leaf 106113677893785)) (.fork (leaf 68725718556749) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 124806046703747)) (leaf 53942691)) (.fork (leaf 25840603750407) (leaf 476665144109))) (.fork (.fork (leaf 123708011454609) (leaf 117110136316053)) (.fork (leaf 35736342732817) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 1030033818471898054197563752480)) (leaf 106114751766697)) (.fork (leaf 133605897822307) (leaf 66524816023605))) (.fork (.fork (leaf 105014032031895) (leaf 931005867666333557036501631032)) (.fork (leaf 69823350956063) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 121510330736797)) (leaf 124802288115811)) (.fork (leaf 4571549) (leaf 53188935))) (.fork (.fork (leaf 62125695672337) (leaf 123705863905425)) (.fork (leaf 4309265) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 56515293)) (leaf 74225826193411)) (.fork (leaf 70927023611969) (leaf 70926084087873))) (.fork (.fork (leaf 123709085573265) (leaf 53401953)) (.fork (leaf 4440531) (leaf 447939044063))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53332555702301)) (leaf 250)) (.fork (leaf 464449839883) (leaf 99513654517813))) (.fork (.fork (leaf 134702591025205) (leaf 15935667331822084195)) (.fork (leaf 99517413531813) (leaf 57072417)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 72018749874179)) (.fork (leaf 70926889525345) (leaf 4391293))) (.fork (.fork (leaf 4522423) (leaf 134702322065461)) (.fork (leaf 136904298930377) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 138005018534011)) (leaf 822024830477183337389646970892)) (.fork (leaf 14844279480323) (leaf 58384657))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 70927023808625)) (.fork (leaf 57449295) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 57432909)) (leaf 136901614280857)) (.fork (leaf 69826572574823) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 123709622493337) (leaf 4374825)) (.fork (leaf 4210987) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 66524279119897)) (leaf 1109271653573455062324326301760)) (.fork (leaf 88521223381137) (leaf 440556167885))) (.fork (.fork (leaf 122) (leaf 4227441)) (.fork (leaf 1010224360840251973481320841240) (leaf 134702859460661)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 49259331630)) (leaf 87421577486363)) (.fork (leaf 4555201) (leaf 56695539))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 871577492225609515379708264480)) (.fork (leaf 35737953542169) (leaf 4260159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 812149115899509319876720754696)) (leaf 140204578889919)) (.fork (leaf 136905775308983) (leaf 120406925860891))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 55024167)) (.fork (leaf 940910596906454227163330347068) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 70926889590881)) (leaf 25839664226311)) (.fork (leaf 583) (leaf 4571565))) (.fork (.fork (leaf 453979579121) (leaf 4571545)) (.fork (leaf 4309253) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374849)) (leaf 452368769771)) (.fork (leaf 4588027) (leaf 132506252353681))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4235779)) (.fork (leaf 645) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 35736342700049)) (.fork (leaf 56628003266567) (leaf 141303956250849))) (.fork (.fork (leaf 4440475) (leaf 58384765)) (.fork (leaf 4588001) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 46734412161093)) (leaf 4522491)) (.fork (leaf 1049843277800734667185862017064) (leaf 89619526868995))) (.fork (.fork (leaf 4260137) (leaf 35737416605713)) (.fork (leaf 52883652708) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 836910939368709853920291733522)) (leaf 112707257376845)) (.fork (leaf 631) (leaf 140204578791547))) (.fork (.fork (leaf 4440533) (leaf 69827109511255)) (.fork (leaf 123705863938193) (leaf 61027123585067))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 69823216607263)) (leaf 653)) (.fork (leaf 53823291506) (leaf 62127843418185))) (.fork (.fork (leaf 25841275035655) (leaf 18144022437911)) (.fork (leaf 139103053652125) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 53975463)) (leaf 106113677910169)) (.fork (leaf 4424129) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 53330676293661) (leaf 54483429)) (.fork (leaf 4260193) (leaf 105014032031887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4440501)) (leaf 4473241)) (.fork (leaf 911196409186092210184164016208) (leaf 4555189))) (.fork (.fork (leaf 39034206347267) (leaf 827006209390692394298373619726)) (.fork (leaf 86322065793051) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 62129856897071)) (leaf 4456865)) (.fork (leaf 58399683) (leaf 141304358969585))) (.fork (.fork (leaf 54663675) (leaf 42414448713)) (.fork (leaf 98) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 123705863938201)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4374813) (leaf 51132995575837))) (.fork (.fork (leaf 49796268086) (leaf 698225385127853240133640929290)) (.fork (leaf 70926621122649) (leaf 112705378295821)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 58384767)) (leaf 4301323)) (.fork (leaf 48934106505241) (leaf 72019286777859))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 57826173)) (.fork (leaf 53332555767885) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 58384737)) (leaf 53330676293649)) (.fork (leaf 50601672770) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 51809779796) (leaf 476799378221)) (.fork (leaf 121509793341517) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 66528305913909)) (leaf 132506789159081)) (.fork (leaf 76425118900227) (leaf 432904823479))) (.fork (.fork (leaf 57465681) (leaf 47245819920)) (.fork (leaf 46732801122309) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 43433863536647)) (leaf 56892171)) (.fork (leaf 69827109511271) (leaf 4473271))) (.fork (.fork (leaf 4424185) (leaf 53002939)) (.fork (leaf 35737416605737) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 47832447000599)) (leaf 16476099295160590435)) (.fork (leaf 841863304062539150880236142612) (leaf 4342045))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 55990941)) (.fork (leaf 1084509830362490931464203714614) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 62125695688749)) (leaf 58383297)) (.fork (leaf 45636067449) (leaf 141304224751857))) (.fork (.fork (leaf 124801751244899) (leaf 48185458718)) (.fork (leaf 72019286728707) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 732911281978543932467369508872)) (leaf 118209782210711)) (.fork (leaf 53959077) (leaf 54155709))) (.fork (.fork (leaf 47834058006599) (leaf 62129856897103)) (.fork (leaf 911196408632676376074215096368) (leaf 4342039))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 29139004465157)) (leaf 61029942616163)) (.fork (leaf 137997098901619) (leaf 47782756376))) (.fork (.fork (leaf 136905372803241) (leaf 4243715)) (.fork (leaf 668530540958600925356459376646) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 55433817)) (.fork (leaf 665) (leaf 53332555735117))) (.fork (.fork (leaf 575) (leaf 4522489)) (.fork (leaf 46843117578) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4358443)) (leaf 51944013910)) (.fork (leaf 95115071037453) (leaf 734096635537178628))) (.fork (.fork (leaf 4489723) (leaf 106115691372703)) (.fork (leaf 35737953558581) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 633)) (leaf 53332287332425)) (.fork (leaf 68727597867061) (leaf 116008879808643))) (.fork (.fork (leaf 31339772813353) (leaf 136903761928345)) (.fork (leaf 52229017165851) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4268551)) (leaf 99513654485013)) (.fork (leaf 31339638497305) (leaf 4260121))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4424117)) (.fork (leaf 4309361) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 103916265447477)) (leaf 4358451)) (.fork (leaf 4497955) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 141304224751841) (leaf 478410187567)) (.fork (leaf 4555181) (leaf 128107668906181))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 35736342732825)) (leaf 1188499817268446144018875940960)) (.fork (leaf 141304358969569) (leaf 4334095))) (.fork (.fork (leaf 16079800114231795843) (leaf 68725718491165)) (.fork (leaf 792339658304644129070137081888) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 140200551833759)) (leaf 846815668756404478836625424406)) (.fork (leaf 16079734143533146123) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1228113899115955196763739390064)) (.fork (leaf 57731273482279) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4465183)) (leaf 139105067163771)) (.fork (leaf 4325697) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 112706183635021) (leaf 4342113)) (.fork (leaf 62129453998121) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4309293)) (.fork (leaf 4506055) (leaf 100615985504407))) (.fork (.fork (leaf 53795217) (leaf 466194883345)) (.fork (leaf 136904835801289) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 48934106112023)) (leaf 851768033450251791294591041608)) (.fork (leaf 139103322218653) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 53330676293657) (leaf 15976151900248694787)) (.fork (leaf 1267728283084202655529647472768) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 99517815234611)) (leaf 671)) (.fork (leaf 138004481728715) (leaf 4538781))) (.fork (.fork (leaf 16480603444543774819) (leaf 137997098901611)) (.fork (leaf 137997233119347) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 53762445)) (leaf 129207851311203)) (.fork (leaf 132503030833297) (leaf 4538829))) (.fork (.fork (leaf 139105067229307) (leaf 467805692693)) (.fork (leaf 124801482793059) (leaf 139103322218709)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 140204577906811)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973494325) (leaf 4292929))) (.fork (.fork (leaf 444985893593) (leaf 35738221977645)) (.fork (leaf 439079592649) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1010224360840251973481320742936)) (leaf 85214231765019)) (.fork (leaf 58022805) (leaf 4456937))) (.fork (.fork (leaf 140204578889951) (leaf 58384727)) (.fork (leaf 24740152582149) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 106115288703129)) (leaf 123710025162911)) (.fork (leaf 1223161534422098876556561989742) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4571573) (leaf 4227345)) (.fork (leaf 123710025179351) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 54843921)) (leaf 123709890928845)) (.fork (leaf 70927023825015) (leaf 4211027))) (.fork (.fork (leaf 35738356211743) (leaf 55777923)) (.fork (leaf 53778831) (leaf 57990033)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4391281)) (.fork (leaf 473846227747) (leaf 4227401))) (.fork (.fork (leaf 48051224604) (leaf 70925010083873)) (.fork (leaf 4276521) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1109271653573455062323789299776)) (leaf 130304007577645)) (.fork (leaf 1247920940039705221736103870584) (leaf 136904298930389))) (.fork (.fork (leaf 54696447) (leaf 141304224751809)) (.fork (leaf 66527500755017) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 137997098901595)) (leaf 911196409186092209084383756336)) (.fork (leaf 95117218521101) (leaf 4243797))) (.fork (.fork (leaf 4424109) (leaf 53746059)) (.fork (leaf 138005018599603) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 46173003905)) (leaf 101717107974313)) (.fork (leaf 693292364427837485998026178580) (leaf 54319569))) (.fork (.fork (leaf 43756789853) (leaf 742796666782183246296282071052)) (.fork (leaf 615) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 33538661785629)) (leaf 4456945)) (.fork (leaf 30238247673863) (leaf 43433863553039))) (.fork (.fork (leaf 53205321) (leaf 1188499817268455153417690808416)) (.fork (leaf 56171187) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 23641312026627)) (leaf 138004616012003)) (.fork (leaf 112713566101581) (leaf 24740957921293))) (.fork (.fork (leaf 57285435) (leaf 440690401997)) (.fork (leaf 132507057627309) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1129071441495734758279226654792)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 48933972287513))) (.fork (.fork (leaf 4489697) (leaf 66528037642343)) (.fork (leaf 58384717) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 138005287166179)) (leaf 4456953)) (.fork (leaf 136904298930329) (leaf 472235418401))) (.fork (.fork (leaf 4571585) (leaf 26941189365777)) (.fork (leaf 4407759) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 4473257)) (leaf 732911280207620468745741565960)) (.fork (leaf 121506572230797) (leaf 137997233135739))) (.fork (.fork (leaf 4276505) (leaf 1030033819615609698666218192928)) (.fork (leaf 106114751766673) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1049843277800703140339202981928)) (leaf 436126442177)) (.fork (leaf 117111747322053) (leaf 4505999))) (.fork (.fork (leaf 4325757) (leaf 62128917192781)) (.fork (leaf 437603017411) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 112713163448397)) (leaf 67627280851043)) (.fork (leaf 141303956250817) (leaf 123709890863261))) (.fork (.fork (leaf 88521357598865) (leaf 46732801155093)) (.fork (leaf 464718308107) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 66528037642313)) (leaf 4571547)) (.fork (leaf 123709890896077) (leaf 55810695))) (.fork (.fork (leaf 450892194535) (leaf 139103053717709)) (.fork (leaf 141304358772929) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 112705378295877)) (leaf 69826438291503)) (.fork (leaf 130) (leaf 123709622395033))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 136904835899593)) (.fork (leaf 693292364427837485998026178568) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 141304358904033)) (leaf 4407799)) (.fork (leaf 15940171481205268579) (leaf 12645390409731))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1109271653573446052925511303232)) (.fork (leaf 58384647) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 54499815)) (leaf 57731273269289)) (.fork (leaf 112711552868493) (leaf 34638307647519))) (.fork (.fork (leaf 51407077454) (leaf 80823165411331)) (.fork (leaf 35736342749201) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 464584073995)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 4407707))) (.fork (.fork (leaf 70926889525313) (leaf 475322802985)) (.fork (leaf 457066963705) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4522389)) (.fork (leaf 871577492225609516479488393248) (leaf 53385567))) (.fork (.fork (leaf 57662313) (leaf 139105066262651)) (.fork (leaf 45631544647683) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55040553)) (leaf 121510330736837)) (.fork (leaf 140204578660475) (leaf 4342033))) (.fork (.fork (leaf 97318390046765) (leaf 673482905652448238364382052360)) (.fork (leaf 635) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 62129454243913)) (leaf 4227333)) (.fork (leaf 121509793800269) (leaf 50467438656))) (.fork (.fork (leaf 17043571204103) (leaf 68725987057741)) (.fork (leaf 99509627953173) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 58039191)) (leaf 56628003282983)) (.fork (leaf 641) (leaf 141304358985967))) (.fork (.fork (leaf 17044108140551) (leaf 14844413698051)) (.fork (leaf 114912724033613) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 473711993635)) (leaf 67626341195803)) (.fork (leaf 935920755438411884356153589818) (leaf 53614971))) (.fork (.fork (leaf 21441483431939) (leaf 62128917192721)) (.fork (leaf 58006419) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53025075)) (leaf 4358463)) (.fork (leaf 66526426865689) (leaf 53328528777233))) (.fork (.fork (leaf 119310502109321) (leaf 472369652513)) (.fork (leaf 80814775779332) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4260113)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 85218258280459))) (.fork (.fork (leaf 58384665) (leaf 130305886822477)) (.fork (leaf 124808194449539) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 99509896421429)) (leaf 841863303177095435342177665044)) (.fork (leaf 29138736029701) (leaf 17044242358287))) (.fork (.fork (leaf 138003407790235) (leaf 1010224360840251973481186525208)) (.fork (leaf 58186665) (leaf 4243717)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4407803)) (.fork (leaf 85214231748619) (leaf 56629748359175))) (.fork (.fork (leaf 647) (leaf 121506840682651)) (.fork (leaf 4325661) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 97318389293101)) (leaf 122608365592731)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243757))) (.fork (.fork (leaf 435992208065) (leaf 4325657)) (.fork (leaf 4342105) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 141303419248833)) (leaf 871577492225609516479488393296)) (.fork (leaf 4260169) (leaf 112706183602245))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4456841)) (leaf 42336097181701)) (.fork (leaf 57613155) (leaf 29140078338053))) (.fork (.fork (leaf 4571561) (leaf 88521357615255)) (.fork (leaf 139100905971885) (leaf 40266702889)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 4456849)) (leaf 46440415236)) (.fork (leaf 4506001) (leaf 29139004497941))) (.fork (.fork (leaf 70927023349823) (leaf 44025258081)) (.fork (leaf 140202833862815) (leaf 985462537371051437238592258062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1208304440598833875863278780520)) (leaf 70927023743073)) (.fork (leaf 124805644050563) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 476933612333) (leaf 1247920940039705221737177612408)) (.fork (leaf 55401045) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 85218258296859)) (leaf 31339772813337)) (.fork (leaf 101716972740661) (leaf 4465183))) (.fork (.fork (leaf 42334217707533) (leaf 56498907)) (.fork (leaf 66526426865737) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 125909316690019)) (leaf 103915996749877)) (.fork (leaf 1158785629363652716749034520660) (leaf 137997233119339))) (.fork (.fork (leaf 44964896879) (leaf 693292364427729395758477246472)) (.fork (leaf 4505993) (leaf 4489633)))) (.fork (.fork (.fork (leaf 4292893) (leaf 121510062301261)) (.fork (leaf 141302345244833) (leaf 136904298930391))) (.fork (.fork (leaf 99515801968661) (leaf 437737251523)) (.fork (leaf 448073278175) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 133606435217507)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58384725) (leaf 62129856700463))) (.fork (.fork (leaf 132505178579145) (leaf 4506089)) (.fork (leaf 455456154355) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 58384705)) (leaf 4456943)) (.fork (leaf 110511187435657) (leaf 4473299))) (.fork (.fork (leaf 69827243728991) (leaf 138005152948451)) (.fork (leaf 57645927) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 113810124972175)) (leaf 111610833232003)) (.fork (leaf 1005271995260933923337441165334) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 139104664330421) (leaf 61029808365607)) (.fork (leaf 434515632827) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 30239724199943)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 42951385169))) (.fork (.fork (leaf 4358513) (leaf 114912858316945)) (.fork (leaf 45501833335) (leaf 141304224686305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 5021876)) (leaf 673482905652376172523805573128)) (.fork (leaf 112707257344069) (leaf 41743278143))) (.fork (.fork (leaf 141304224686273) (leaf 136905641074869)) (.fork (leaf 56531679) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 87421711769627)) (leaf 473980461859)) (.fork (leaf 140204578824383) (leaf 26941189365801))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 110512261177481)) (.fork (leaf 140204578857083) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 57629541)) (leaf 58384743)) (.fork (leaf 120406926319643) (leaf 38521659407))) (.fork (.fork (leaf 4538769) (leaf 62129722466349)) (.fork (leaf 53331750395977) (leaf 4440477)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58384669)) (.fork (leaf 4432411) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 457201197817) (leaf 39192829977)) (.fork (leaf 4456961) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 72018481422339)) (leaf 67627683438675)) (.fork (leaf 99516339658901) (leaf 132506252353743))) (.fork (.fork (leaf 42334217805837) (leaf 141304358985919)) (.fork (leaf 68727329169461) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1228113899115955198962762645616)) (leaf 56138415)) (.fork (leaf 18143888236565) (leaf 53328528793617))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 54876693) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 643)) (leaf 30238650343447)) (.fork (leaf 4588017) (leaf 43354087511))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18143888220177)) (.fork (leaf 68726792233005) (leaf 55237185)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4489665)) (leaf 139104127393965)) (.fork (leaf 140204713140347) (leaf 16476112489837125755))) (.fork (.fork (leaf 461496689413) (leaf 106115288703145)) (.fork (leaf 639) (leaf 140200686117047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 86322064891931)) (leaf 66526426882133)) (.fork (leaf 44535523123217) (leaf 26941055115281))) (.fork (.fork (leaf 62127843418129) (leaf 127008828055651)) (.fork (leaf 138004481663099) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 7129)) (leaf 455590388467)) (.fork (leaf 473577759523) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4473237) (leaf 138004481728683)) (.fork (leaf 4522397) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 47380054034)) (leaf 4571537)) (.fork (leaf 58384693) (leaf 4243755))) (.fork (.fork (leaf 136901614280873) (leaf 4522493)) (.fork (leaf 4456887) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 41877512257)) (.fork (leaf 35738356211759) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 34636696870935) (leaf 4456873)) (.fork (leaf 4260161) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 137996964618331)) (leaf 47833655336967)) (.fork (leaf 4522451) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4374829) (leaf 54335955)) (.fork (leaf 123710025162959) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 110512261243017)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 452637237995))) (.fork (.fork (leaf 53565813) (leaf 18144022454295)) (.fork (leaf 4587977) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4555261)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 66527500509225))) (.fork (.fork (leaf 129207851573347) (leaf 69825498701855)) (.fork (leaf 122606352326811) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 585)) (leaf 89620063739907)) (.fork (leaf 4424105) (leaf 123708011454623))) (.fork (.fork (leaf 62125695672361) (leaf 140204578693311)) (.fork (leaf 4440573) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 88521357615247)) (leaf 114912858317001)) (.fork (leaf 35737416622125) (leaf 87421577519247))) (.fork (.fork (leaf 62129454063689) (leaf 38655893521)) (.fork (leaf 4424161) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1105924)) (leaf 4473301)) (.fork (leaf 136901614297269) (leaf 460154348287))) (.fork (.fork (leaf 4243837) (leaf 141303956119745)) (.fork (leaf 139103322218701) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 18144022454287)) (leaf 95115071070253)) (.fork (leaf 129207986053219) (leaf 112705109844037))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 681)) (.fork (leaf 54494462076) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4268551)) (.fork (leaf 136905372803273) (leaf 42280214599))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4456897)) (.fork (leaf 16480616639220310139) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 65427854876743)) (leaf 141304224555201)) (.fork (leaf 53008689) (leaf 4440469))) (.fork (.fork (leaf 114912723574861) (leaf 4522391)) (.fork (leaf 80823433846787) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 89619258433539)) (leaf 69823350956087)) (.fork (leaf 1188499817268455153417153937504) (leaf 467671458581))) (.fork (.fork (leaf 120407060602907) (leaf 58384695)) (.fork (leaf 48934106603603) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4440525)) (leaf 55056939)) (.fork (leaf 53332555767837) (leaf 139104933028021))) (.fork (.fork (leaf 95111044505613) (leaf 66526963769417)) (.fork (leaf 5014110) (leaf 52642485)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 841863304062557166928214392852)) (leaf 4522465)) (.fork (leaf 593) (leaf 4309289))) (.fork (.fork (leaf 44535388905489) (leaf 112711552966797)) (.fork (leaf 4530727) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 106115557138605)) (leaf 55958169)) (.fork (leaf 4235779) (leaf 56335047))) (.fork (.fork (leaf 70927023808577) (leaf 172)) (.fork (leaf 4522421) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 871577492225609516479219892256)) (leaf 970605442699177659059233914888)) (.fork (leaf 88521223397517) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 124802288148579)) (.fork (leaf 70926620958785) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 737863646672391243276268879882)) (leaf 18144022437905)) (.fork (leaf 52212482138) (leaf 58384719))) (.fork (.fork (leaf 44535523156041) (leaf 43085619283)) (.fork (leaf 29140078370853) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4227393) (leaf 122606218076311)) (.fork (leaf 1059748007188411278803332268172) (leaf 138004750229731))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 1228113899115955198964373520496)) (.fork (leaf 114912724066449) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c54a4ac984d62a52563c6db15292b162e08170958715f421f84970c7e075c3b881150e321e6c1b9805095832a6c0754abf94fe22dc0f085cd027626644cf8a88957b0b342124a83950629fc45b8021094e08f412281e1027617345454a978d522a544b48965152d26fe4df8aa108921c8c42e8087098222445484abb946e18c405d8ab49573140451b8ab78d3e2ad64b98304956329fc45b89a11336078409d85cd15112ace55089231242246c559892112362aac0fe89d713b62ac429a4ab390ee27644ef81fd0a6a17840434ab191da17840e18aaf90ba2ab6260889095572a8415a80870cb21784260853511222784554c1c311d92a9e3fb852f03fd23b641588ed11ce23a43d283f500b20ec2476ca7d0ebe02c434a80590f4a23b41fa4aa594fe22dc0f0813b0b9a2a3a4ddc1fd13ae14d24dfc5831543063c4dcc6f3038620ac55189b911d223b455049b99372087c31486f30512070c43b8059137e0fd24dcc0b107621d7c53e88e70f4a26e44dd83f510ee15541448628954723ac4778aa1915e29f43d28a9f8d2a1d7a54ec23d05fa0e1a54dc37d056a032c32188b309c2026440580ab0ea52a661a383f4952f071401f4a93904e2a4a54ac551152719041af4a919522245448e81fd13b221da548c53513ae277c0fe891710ed2a3e52d8a61151b0dbc4ca86509517265c4ce8a8986de29643284a87950e28ec52d878913320dba543c24512f2265c3c48a5d06dd2a164bb8245147625d43c44a8390962a063f08a7f916e0a9253ec5c109b529ee2e7846894f30a9c2344a778e2211a253ac43908d129ce09e846894e31f8c2344a6f8a2e11a2536c64b08d129ae0d6846894d311a419b815894cf11a440c815894cb11a4105815894c711a4342815894c311a41d3815894bf11a43a5815894bb11a4236815894b711a40ae815894b311a416b815894af11a41c1868094ab11a4044868094a711a4431868094a311a42c38680949f135c29f4a4d864614fa525c0350a7d292634085b708d1291e340829d08d1291634086ff08d1290e340842308d1290634082c9074928fe340845d074928f6340814f074928ee3408807074928e63408537074928de3408097074928d6340887b074928ce340826f074928c6234816b014128be23482e1014128b62348011014128ae23488d1014128a6340868905a5289e34083ab05a5289634080a705a5288e41f853e9443097429f4a1f8da214fa50ec3e30a7d286e079853e94331e5c29f4a17899214fa50ac2ff0a7d284e29f80230411284629f84030411283e29f810b0411283616980770d01282e16988490d01282616985710d01281e169823b0d01281620d80a0940704840504a018f8a02824ffc4ff014127f60e480a093f718bc05049f9869e02824fbc061014127d641780a093e7156c05049f185c602824f7c5eb014127b615f80a093d71cd405049e9872202824f3c0a110e21d1a4f2c0a104ce1d1a4f1c0a107e21d1a4f0c0a10f3e1d1a4efc0a109b21d1a4eec0a1033e1d1a4edc0a1064a1d1a4ecc0a1006e1d1a4ebc0a1114e1d1a4eac0a10d1a0b4a4e9c0a101520b4a4e8c0a10eaa0b4a4e7c5df0a7d2736159853e93971c8429f49c985a6111c05049c785a61fbc05049c585a603e400049c385a6133c00049c185a6181400049bf85a60c7c00049bd85a6227c00049bb85a616cc00049b985a60a5400049b787a205624dac0db02b126ce25881589363061c0ac49af84fa05624d6c21102b126ae0ac88dd08d126a60ac85f308d1269e1658158934b05642308468934705644078468934305641008468933f056433d8468933b05641ce8468933705644418468933305642ce8468932f056413a8468932b056437184689327056420b83a493230d5c104498f80d208224c6c5670411262e118820893130e941e08158930f0e942498158930b013c1d24983903e0e924c0c547074925fe1d683a492fb11d41d2497b874a1e8c3404979874a16fc3404977874a10a43404975874a04d43404973874a0d74340497182b203d43a3496f82b21e643a3496d82b2132c3a3496b82b2065c3a34969918608224b3c129041125963e4820892c714141044961839e08224afc637041125761aa820892b720d410449598ac608224abc22f04112556353820892a70824026853e92a3082440d853e929f150c104494d8412083429f494b841211bc29f49498412057c29f49478412026c29f494586fe08224a1c4510e8d25063fe8746927f14c43a3493d83ee1d1a49dc66b0e8d24e61c68746926f02443a3493590de1d1a499c58f0e8d24c64508746925f0a5c3a3492d8e8e18e4050492b8e8e019c05049298e8e20dc05049278aca1d1a492c7470d560282491c74701860282490c7470922028248fc74705d6028248ec747002a028248dc7471176028248cc7470556028248bc7470e2a028248ac747087a0282489c74707e60002488c7470f420002487c209050614fa486c1170411242e3dd8208921306ec10449078c460822482c33d0411240e00088230e8d2406000854b0e8d23fe00082190e8d23f6092800091f7072c00048f98c66000247bc0010efe0b4a47ac00109520b4a479c181000123c600086e505a523be00087af05a523b600084e905a523ae000833505a523a6000804b05a5239e000881705a5) (ReplayFast.packedGroup 6 0x1fd45a88a23113630746104c45872e0fea621cbbd00112ee65dc8b22983f2d44511841f075e307a5e3cbc7132a2dea5eecb9d034529a6534878914ce131c5ee838697df0e5c5f782c6985b2d346164c418fa230fe173808297bb29945ee4c3d96221e6c2b54bdd97ba26544cb8651048a2ddc61dc2fd03c208f25eecbf917b930e63cd8be4986f2c2446f4a8d87960dac28a870d151930d63ca86d3107930ce31f80c4986308fc00389a6985f1da422a4c1594463052616c6ed0d8930565a884c50e752f1e54783870632131c4338bc70f1230541224c2b96be0b5255aca3717062ad2614cb5f11bd309e2278162984b2dc43234c238a121abc0d94bf397e61e22610c89b0fea10b260fc42d183b2e8c2994c1b8ea61a3c22f4a7f80fa0dbc53f85729833010417d88b0982f2ae422a4c159196298c609c3cb0ca21c341b54a8f886a078411e85e505fa0f2c122836b0a2a1c345474bcd88f22f325e5c15317952f263d48bc895072a0c29549bf83ba26fa5c1cb830ab92a2621a8a88980330043be4c1190ce232c1224c05980a228a607c09d00060f7c2fa4c0d842a12dc3104ba99676293c549878317520904605c2cd095d30263808c0787be000a602c38f178a204a601c71906e53006328870d0c912ffe5ae8a2897f326744bc8a5f14ca29a41b7865117f21e22545c43506d614543868a8a97ef0f2c544c36b0a2a1c345444b7b96f6091452d8bf7178d2a165bd8245150a296c5fbc4c717ee0dba5fec6630d812f765338bdd04892fee35d861097cf17545f34bf996ee131c5fbc515070e0f2c2f24bf58c0218c25f9c387098d2eae5d5880a97e32cec3c14a99962e2a625f7c10300861f72552c87311512e0e0918b8303e62a0e0108a83154a08f25f6c3dd0ce92f96040871917ca1dc25f5c5d50ca52fa628483c297cf079c0284a8185fa2a0403e4be58a121f4c1e181150baa2f840f3821300a12f8e22785b897c3222454a85a097bf0e5c081804297bb297c534836f153b1e2453f8a9d098d28a64ea8a29145e29540b04bdb817620025eccabd03452f5e4058bd58c86026427088b297a71a7c22a4b83832a03c45c1838697a3060c50a4bcf96de0ed25e6c539179721f40d28bc98b8a0d844df4bc794762afc3c44bc5889e056a5e1cad516962bd44bfc8b512fe138a5e0cb4b08962bd42714bbf859a1e4a5dec3df01d92eee58b81569773189408080d8976f1d4c0b2868f0e7d2ed64d4833895571d8c4a5822495432a8455585e110ee277c29a4bb3826624d40ec4bb1970a21da5d7c6430ea622cc05584e1101602625d6c4c10cb207f25d5c0ab0ea52e365c688e297532d7c109879b162204425d3cb9d0f252e963fd865c97470b6408087a695332ccc3a14aa391e22a645514ba196020884354832c95230ad42d483130982217432c85e115212e7e3fd8166973b0b344714b9b8d76217a5ccc16f0ece21b4308842c972f0b9c1b14b958ff60b625c9c44f08ed2e4635d8184971f18443d3886d0ff61d9c16c816f163614ca5c6c2cd00192e2e16d83df00112abe48a89170a6a21dc2f08aae971321742604b8781960ad455086590bc2130429a891d137a21dc4768b859122070a4dfc4a1137e070c543c9bd138223b255fcabf150e1a040ce83a4950f2a1c23483ef02b12a1e1d2856902b12afe55f8a87074a08cc0ac4a8788d21b5c0ac4abf8d0213541d24ab78a022ada5c1cb830bca0f2c4bc899f157e08f417e8a87048a14545308b7c97071e2451d8a5d14c62e0c5bb8651132a26745c04b838bca0f2c0f08515047a0bf45434b8186de091453f8b7f847a0bf25becb770ca12dee0f0823d05fa0e1c18c84c710ce1e244658a5d16f30f2c28a836e96ef22dc2e64a7f94fe04ea540ca8100f12a860438aa093731e444dc4b7580e6210a5b9c56f04692dc635883c696df031c3b94b6d893a05ea5b5c2f500352da646085da96cf0ac438f4b65888a050a5b1c7ed0a412d860f5865696bf0de40424b5d90ae15fa5adc24b0d8d2d661eb80e496af0c2c0154b55911a16925a9c2850ddd2d463de84f6969f07043134b4d8686015a5a5c0ad0eb52d2616f800e968f233c2f34b4585721caa5a1c7f70a5d2d060fa86669527051c5494b3f8a4e2a4a59ec65f15252cee549835b0a7d2ce6549806f0a7d288e5118a92966f12645494b3582ee2a4a599c2f115252cc600b8a92965f22f45494b2d8bae2a4a595c2af15252ca638e8a92964f110c5494b2582822a4a591c21b15252a56549869115292c86549875915292c7e549847b15292c76549816915292c6e54982dd15292c6654988cd15292c5e54983690a7d2c562e08052962720845494b118a922a4a587c21715252c362e084be961717041884b09862e2a52583c89515292c161468a9496072a5400e820892d325a454a4b01952a17741044aff90b22a5257ec58115292bee1268a9495f31b2454a4af787b22a5257ac0e715292bce3c68a9495e312ec54a4aef831a2a52576c30d15292bae54985e915292ba654982bb15292b9e3968a9495cb2a542268a9295c72a543fc8a9295c32a543348a9295bf2a4c1c58a9495bb2a540478a9295b72a544358a9295b32a541308a9295af2a5444e8a9295ab2a5432d8208928b251454a4ad3952a07ec5494ad1872a2a52567c09315292b3643a8a949597)) (q (ReplayFast.packedGroup 6 0x249a6a8c421124d353e19988f49a9b1a845624d4b89162b126a4c0491589351e0868a6a9a8b09e45354d43880a29aa6a0c54d164534fe19f8b229a7b1e0450a4d3b8ffe27a269cc72910cd34de44c86309a6b1c640404d338eae117a698c0cb056934be1be80ea937f22cc4df4a9f88262a7a5dcc7bf153f0d1c54f4b5f96be2ee40884c1f96d2307a61acb47186932c65838cb098b72d1c62d4c65968631925d9cb43176531b65b78c6c98332da460c4c3d968e30f261bcb5f186d2d865b084ac9a5b2d7c0024d2b96de225a694cb6f0bfd349e5b785ac9a4b2da40204d2396d20a7a5accb590d6d34865a388509a3f2d242f14d1d9686202268dcb63083934665a18702969b2d343c54d17968e1afa68acb730861344e5af84069a232ce40b74d0f96be1b9a686cb5f0221342e5af827a9a132da42e14d0796d21c1a682cb4706b1340e5b4842c9a032da44584cff968e15aa4bdc97b0c3933f65a6811899f72dcc29d4cf996e6027267bcb49119133d65a4872699e72da445f4cf1968e0372677cb47048533b65b4817899d72da424d4ce996d20bca673cb73054533965b985c899c72d540354ce196aa20e266fcb5503a533765b780b499b72dbc2414cd996ea0c7266bcb690bb133565b4801899a72d0c0ec4cd196aa18ea667cb6f0d3133365a187d491eb23d437b4ccb9686109a664cb430a15331e5a18132998b26ac35e4cc396b21fca660cb5903dd32fe5b78030976b2d0c0a84caf960232ba5f6ca2317d92a465a88a9098ef2adc63b4aad943a2ab258ac95f12fd325e4b48c9699072d2c6414c15965e3052627cb51189d2f0e4af8bc295332d2c54c4a9796a22a5a5f0cb5f17c1317e5b98c5e93a3274458a4ac595aa2b12581cb03176931ae5b98c6a99032d1c6404cbd96be1d24572846a95572dbc5554c6f92aa112c6374c61943231825fcc99717f12a16542832a9977288c5978bec99732dbc1474cb796b221543db817f0a4932d608a87d30ee132ce1ef851099632d7c40283bb11bd32be5a8803f03b61372656cb6b0d5932ae5a686c4957328842cd89cd154d31fe5a683d497af2f5c31084b718fd2ad655a82c112ea16441c9845504fe29a455c4ca991ae329e1668654994b1dd44ab8c58994710343b886090c7d328605980bf01b9327e5ac80cc979b2f343a94bd78ea62f5c4f34c9d8b7623de0368b85892e319e21f857d14fb29f419d8c6694fb0c1c4e28214951f179454783ca953f2a7c53e49bb993626ec2604c9b99362e1447b88e91931326e4788a8510ed326645788ec98ff271410a4a85950a31fc05087cf05a531fe63f87470e2e028263fc0010fd20b4a542ca8518fe000428e82d298ff1d1c15680a0950b028409682d296ef25545a589450fe22bbc2714abb96d6098c36986ac95532dcc10149e596d620ea5f6cb510a65318e5a58b171686318c39e4c7b934a268c4d0899b18f52abe47588e90b7a08fc0e8892695472d1c0ea4a91960203244ab81a0970f032c15a837d01d62e1c15a837d01d62a443df89bd1382270c55189c1137a23b40e189c3122e21dc44882b5155e0df42628bec954723b4551887703fa070c448858917d9279e06582b506fa03ac4f389bd13ca2aa263ec321076930764ab8b010e260c8434c81a1183a0d3255bc9c5042a2adc070899b1342194c63e8ab9157625d43288b7712ee2a1263ecc7d0ba92a6e5048a0702ea2cd42324bcb81562f2a63ac9c5042a27044de88ed138612dc63a86210d162a6c50e80eb18fe1652514cb5d0e9a28a264bc929033532565158a310d99324e4b8896b131a116c20c4c91909a186c4a74c8f80ba323627283fc99170ff427286dc99131e54376835895772ae44ba897715392a265308977048a271410a89bd14c62acc5448621079612dc465808110ce1c6455d8771100218fc643c6d911512ace559875317ae032a642c63f0ee1320e4a281a698ef2bf457c82c70d161ee463b4a819502091255dcabb0c0225d43c44a89933626845444c8187a62b7c2bd4c61969631824ddc919123e26ec06586431166138404c880b01561d4a63fc02d0826046c551831310ed2e9650a86cd174a0f3263ec3c308aa14242c8832698f72dec545ca9d16f92ade4e28a37156a085416080e10ca617541e18509064e16441c9845504fe2adc4ba8a68951f2a2c5474c798c5a0ca263bc9bf1166138404c880b01561d4a63ac9c518ce0854639c4b7037131c6459864297bf2f7c28749bb856a217432c85e1137525fe5a5894512fd31be5a5894503122bf40d34c6d93160ba405a4b7f94462d4439d4ab193462ac45bf8244955b288c5a880ef100527964f389e513c6277415a8a91155e1efc0fe8aa30cb22ab443b4c6b808e2b843854c699686038c34b870297af02ac5eb4c67979a1d4a550c3df05b52e1e0658a910f7e26f44e089c315462e1c4958aa098cb241c2ab870298c72e343a14c618de22a6262fc3a1163a204262ecb4b0de2096462b4c5996a22c0462c4c5b8d7e151406e4c598ec22bdc26e4c57962e1d0c5c68aa6973f0b645cf8aa697f72fec0c24c559686256425c813298a71ee43454c5183c215ca627ca230a6603f439d4c4d94460d4c382814c98972d44511873b05f61162624c2cd0e812a7652c8a6114c60dbc54e8244988f0ca460ec62d04d92efe5df87409843) (q (ReplayFast.packedGroup 6 0x261c4c48c909cb32bdc6784e5796d62d5a72ac1451bc9394e50489bd10b617dc6ec8b57049e2c32728c9cf1c09393e5ce8d3c9913098c45680d1045a38fc61f87d102aa322454a8aa89c2f34c45c483b30692385a726c3b30692392e6e18bac9c9334bc4628dc3122a372264ecc87193a321469a8bd69c8f221c4c8858b082a358c5708dea9c8b14b45814e439756373a720c90b15a2352255ac591156a31ec60b4e3f941a28240688c7e9c7b0ba46b14a8d886a2a3271dcb79133a2df271ccb5d18e6244c63d8aa49b8f275c5c48bb1175635d45ea80b31b89244e51b8973170534b66968c37073e244a4ecce1913b2371c5f74e3792ea28fc5f98bab151e373c6e3c10916ed2ec66988bab17a9326e4de8c9b176223ac4778bb898e728dc280897318e52a764ba8a41147e2a745f98013150134de4ba8a3f146e2f6a5aec9bd190e32746428ab31a6a38ca544c975148228fc51b8887151225dc64e8b5d18222f6e5fa8bda96bb221c21a8d9f16f231440098b051acd269651b89a517b725cc5ed4a5594aa2d724d2c9d9134a268c4d0899b1a6e2fd46e38a5d14c630024ecc9d9134626844cd8d391822296c5308c009c6b388446289231242246c5d88ceb9aea372c4eb8dc299db25ac4b68ced0bfa33aa70cc9231c322ec2719c9c5181938c65878cfe9c5f30ec713ce27170138b648d8e21124624846e18bad176138ae4d0899b1c53314453f8e2794b22df2712c3bf0d522a045fe4bb193862ec2711ce1917aa2eac55b8c529c431ad45ef8e1f956e13d460d4e1d9246246c55b8a8709ea35cc60d8dc917be1ad44624e1b961e28644e78a9918ba17dc27d8e0497632ec45434e199712248448d8d311c2f384c6e24e15965a3762709c9d71759384649289230c1927664d0899b086a2fda4edc9db13b22ec464c4c058d6a24846e18d2f124635cc5434b1796aa2c5c6024b9992522ce45cc4a9f807a0fd43d288770b2a07b436585fb153d2e3e5a88a23171d2a6e27c8b4312c63164623870298af28645a58c56981f2dcc59a8b3d0f8e286c0ba8c0f1535308650f8b691841383e01e83f50f4a16540168a9e99132d1c5948c8898bb28645998c5c9c1b2c045a882f709b92fc64d48101109e2fc256bcad7108213342d84947928e2104406887e9a2324a423982291a21382e4a38579073221fa704c94709de19dc43f4e0793521aec1e78bf09c0b24a435d87671a21380e4d480d717e138064d4824117e137fe4d4807b17e137f64d4857717e137ee49484891a2137e6494869d1a2137de49480b91a2137d649483b71a21324e322890b192531365a886cf18992f064a2895d17812ea64d485531751274e4e98b45048d37ce4e98b4501bd30965298c24944b294c5b8813896a72d4c51281e49be325145a58614974325945a88ba0920324045a083749bdf2d3c03a4911968a24443a84ded96022d443074deb96022d4401f4de996022d441964de7928a2d2c45a4de5928a2d2c2714de396022d440d04de196022d4426e4b5d96ba28bc2384ddf96a2288c22c4ddd96a2288c4014ddb96a2288c0a64a4596da291415e49c79682271c3ed4dd9962e2d2c3a14bbb96962eea6ebcb171696204a6eacb4b162e08125abcb4b162e1192513ca2716ae28c4336491396ba244c44249d195a60b340db89d0977300f41fa87a50b522ee26e9cad30d76187c4e84dd195a613cc4e849bf9696286c54d4bcb8ea62f2c0b24c4591b20b1c62289be98e323646228c709793236404c8bc89b9f0b1c4df809909c137360b287570e7d372e0fe86750a460f724dcc1fd0cea19644dc4dc983fa148c0754c3b987609126e3c245056e096a639c305004e1a7c39b4b83860a009c5c185ec97a72f4c1824bdb97b60c1247bc27f081a23dc4398038954b2a9413f4c9d993a09a413f4c67822a06cc63387d301892e165c281d7022930ce0d98c3318cd2f3610a868b18e62f325f5c21517d603826e2c535019617826e1c01f0a693006600836e98a3314403e4dc18c121032601c051180629f2541c7890d822a0c2634bf597ea1e224a7c62d09da253a562c62d07722b126dfc62d069936f631686de9b77139405e8ac49b7313940f14db789ca06c250ac101079a28526dac10111c136ce1ef80d5142936c61ef80b69b5f0f7c2834dad87be1cba6d5c3df05d936a61ef86129b4f0f7c1bd4da587be0e02591c2cd00aa2c8a6d1c2cd0d0d368604a810f129d325e04a8265192d367e04a88789b3b02542cc49a790821d3c4d34d9b90821ecc4a74b03908210245814d999082071a6cbc8410b2d365642082709b2711cc0de8b229b2311cc35c8a1493d311cc22989e89b1f11cc3f54a6b85ce13ac5354d8d85ce19cc4f44d8b85ce10ca6c4c2e70145361e1738370924f15e40e8892691eb15e414888f49b0b15e42204d838af219f26c0c579082123ce277857511e535fe27781af160535f6277879d192d35ee277876b158935e627786829aef19d40f682509aeb19d41be83dc9ae721dc2ca8313023535c635d87b114d535be35d8825164535b635d84ab142935ae35d81f913d135a635d83a8998b23946624d678dd22c0a6b2c1131605358e2fc8b029ac302944d3497b88ce25ea573c27715cd357e200894e9abb03ec64b4d5b87d6325a6acc6d5192d355e2688c969aab139c64b4d538f96) (ReplayFast.packedGroup 6 0x28345038a091bb2315c2fb89eb070a35bc63980bf00c62e1459f8c509f2f2cb42d38c569f2b31fc655807f13a53e4e6788d21103a24427c8cbfd0182378a7c7c0e30eea2a6a7c6c9cf162620a47024f8b8ec2115c738caf71ce237827c4c9151756326c5ea8dc517113e1e4e682730a522a9a7c2c9cd03e23dfc5508b2f00122dfa7c1cb79002631427c0c91d1edd3dfe1ff8aa69efb30347bdcc9b176235d27bcc44b004a37c27bbca41140e28fc5058b2f14463dac58789cf0b123dc46278f751a8a34440178d909eeb273c1a28a4f1ee728546fc4f71939e281c5058a23001217bc6d9802f1c09295e6978c0d176129465288a571a7d3cb65268f2c9e9f273c43286930f5a3d3a7b7cbab1edb2f546e24f6b975e3d5a7b4cd6d0985290e5eb89c3138217dc6038d6b10ca2c3c4e786931be929265248a431ad93d9e4478e149ecb2c440cc8cfe9ec712e468c4e7b9a6e25d45208a3f151e2fcc4bb8c731cf630427b0caed1c1930b65068a0918593d7e44d85af13c9342668382531a112a764ba8a3f17e6290461d8a81153a04fc5be4f5d92ea28fc6398bf3151e04242598de69eb728345048b4f05ee2f2c3768b2919553d666e58c9a9eaf34c45d68c9a9e3b2ccc78e4f558bfa378a7a9cd6d0bdd3d466068ac092372ebc70c4ceb981a2eaa710ce21118a248448d8cea9c83002c7204f4f96d21b4c5878b989e9b308c7a5c6c3198d3d26547810916d60bbc6f38afd15013d1e12f8d549e8b0fe46914f4398fa30c27a0c56d19ad2e7e50e8cbb050e2e7a79fccb51a693cf666e897d19b53cee57d896106da379a79ccaff05a206ac42983511a2a2b946784f3795fa193c6f34f3580c633c2799ca1f17da313c0938a8c9e632b146ad4f2f88760ba46184f25943e2cb424a8f2517d93cb6083849519713cae21d832119b93ca62af87e519e53c9e20f8d7093fb27f461a4f25988632e2791c6d318413c862e88b8095b72b7456d8d5e9d332a3c74c8b809e3f2bd46f54f1d8de2318a78dca2b145a348a78cc3c519ad325e48689571bd637a45708adf0192325c6ab8c311acf26446b34f1796ea0efc65c81751c5139167228d589e2b2fdc4b28b011b2e36647818de919ba2b743c28d9a9e272bdc6f04f118cca2b3c6be4f0f90661f1c5464f0d95c6366a785c8330f8e3a0a784cb8d1bb13c1e3788c5697ef10d40b9871317ed35fe2c58d7e9cd726447354f058de2386a781c43512ca37ac657817317ed32f6351880519793c060b98713186130267188c0915313bfe1158e5898bb272c62e4efd98760aa42478e269df72c3c1318b989df3257457a8cae9def1a4c4e78b989deb30ec09380651d1d3bce58d8e049de330ec2b085031d1d3bbe5638d549ddb2af47184eeb967a381a774cb1d17d93b9e7028b1319693b963618ccc9dc7162c4c888b91dc53b867708c3a9dc72c146b14edb960a3b6a770c22d039a3a3a76fcedf18753b467688bb69d7b243475e4edf8f8e20cc7474edd9746341a662c8450682331276dc5d11ac530de4028c36971f2e3c6814ed79dae30ea664c6c319913b666138d1116362fb276bc353083e3a3a76ac90903be334a769cb2d17d93b465bb8bee9d9f2564766c0e31a313b2e046898b1ac526de5638e8b136e2a3c5b3c6a917f926de57b8ac7122a21a44868d59192e35f46cb89b7108210aa4dbc0710612193475f8ded19ae33a467789b709462d9c46a8dee96cf2d9c4b681be9d932c1468a4ec788760ba47414ec580ca049c1498e909d8703fc6cb856d19e6335c2a7858b18613b064b286a91bd53afe4ab8af71bd5312e0938d7099ef312c67b4ebd959e19946aa4ebb89723192758c61903563ac275ccac71d153ade5648eb5921628d2759c14b19013ac6664893b19013abe5658e589d5b03bc7164eab95ee35d2754c1731d053a9e56f8d489d4b365c48d8ac715ee35f46f58caf135a269a751cc7b14d22a924a4cd35154a3212665c60719b93326664894919953a8669a8c85154a3a7e52f8a6515193a762968e969d370e2474ccb091ac53a5e563890d1aa9252e4c88d629287221c74289431b862eb44a58de91bda252456f8d549d2b37ac4ae8c1b17dd3a264438a6514be3a147444e9394ca297c61d8e8f9d1e2e02748ca7f18a23a3e4ca8b7c9d1b23146e58d75122a370a745c90d10d23552744c94b1bd237b44a48adf10d235524a5ce85102a221c48688691aaa33545728adf136e37ac5be894b1cd62de25d0c3c917413a1e4ab87751bd1250e7428815110e33542a7894316fa37a46f68b7912962b846b14e85891e0aa4741cb7d16f13a060848c8d1cf61b746f54e7f8c0e2f3a73ec76f162d39ee21a848f05522fda707ce0708c633e26b9cd7311d623bc4788e0e9cf32b2451a4e7792b2038c6664bdb92c20db466d4a3588b6352251ec975147a28d45ed4e7592e62f4a739c76115ee37ac738cd211b721b72737cacb1a2d39b6145834b1a4939ae2c5848f1ac526e659a8b5699fb231c67e49db9aea276c4dc4e6985ee378a536ca6d14ee348a733ca7b14de348a732c9e314d52efe67c8bbf1971398e50a81669c2734c464d8b891aea37144168e1295171c4c0b98a8a9cc3300c6428591154a0c9c5eb8be917cd29f648288d317652b0e5618a7c9a5b2c246964e5f8da6066472eccb51805396e2a78ce8930f)))) (q (q (ReplayFast.packedGroup 6 0x27b469d8f570d9e35746394fc597562f22474ca571ae52b565808ac912162b5447489631f8a2c547f44d8597562f227f6cac912be2bec7d58fed1b092abe4ac8cd29fe73f8c6068c9b171227044de88ed13863e2452b8ff30c162abc6cb8ca49fe735cc4828db69fc727044de88ed13863d446b989591fc536de6e28bab17a9354e56488eb11d227044de88ed1386255457d8ac11ae63cc47f689051b6e354a7f8caed1ea93fbe4188e58991f0d247984d2d871234b27ecc45b12163f6430588ab1b2e323c6bd4ee9984e3ba47034fed8c1636544bf4fc592162b544748fc49fd32c044858ad511d22b247f48fc58b7a182c4558e0b1f8a366a7f5c7df082a334a7f4cac909f236127f3ca4d13c9357602d88691ab93f965798bca9dab242c76a4a6996c6335a6a6c90b08b625646a68d9514d13f8e4eb8f311eae33ac5ea4fd992163f627f0c9571ec13f7e4aa8af51fbb1dd46f04fdb967e342a7ecc1df19a5323e56f8de09dcb25640678ee49f272d2c57a8e949e3335f478c48e7971a2eea6dbcc8d1b7236dc4738afb1f252f6e4c6896106da2f6c6478de69faf12545dd4fcd9f9a2dda7e7c45b1592242c4aa8afb1af63f3a528cac9121629427eacac919422b443264fd3931a144c66e4fd18a26336a665c95716b60e6c1988bfd186626347808cca9dab116c76a8dbb00753f3e082897e9e632b344868f3119a622ac6bd869b1af93f366bd81049e632b34486816d11a63cc26c2c90b11ce346466980cf11a624046c28d4a9f272ddc7c94fcb8f5a3f2636987f51a0131663698d00987334d465a8be918722f9a58ac47f1602258c5d98d19090a250458a8c589f8f2bec4bf493b8fbe333258ac0ff04da382c4a74a29939e28a2568c90b00162b446bd4f4b92b2033c7a54faf90ca1b4c7d74d4787663b324c3c9590eea0ecc6f04c4795ea25643ba83b31bc2311c7664a29970a2b0c5144a7d92162b54474822714fa182c4558d9b130e251a528c45b158929262fb8b9d180e29245288d469f57257c57d8ac9121611fc7d58afb0c16365458a4fab9a323eac49d8ac50a3634827e2c2271af53f0e30c890d1aaa1ccc6694fc19212077c5d94fbf965e313a531ca631f2a296421a8b7b13322de2686cd19128237824cbcc0d15de2bd45e58bcd0a1a305271dc9971c752a2e0b98a8b16f126a65ba89cf14ba26a41a28a831bf203043898bf1167a38a2514c8291dd92f1e1d98e76957f0c6455f8b7b96f6265c5e34abf933e304c55f4d8991b62e442f88d891a27344c5148d0c9f7b2b2448585571a921a6c6aa4fab92be29f2555ca1901de2cb46274f95863217945f98abf92f22afc6084f4d97de2ccc7834cc9956e13d46428c1b17be1ad46438d37148225d4751897718222a3430c8c9b0b220c9c5ad8cc916b625646428c871a6e29044bb8c11151a1d1430c87ad020e10bc7a68c7317fa308c4a68f94999339846648b5b12b232146438d37148225dc6088a8d0e8a18644458aab18e63eac384894d1cfd33265fe86e1054231cc6118fbb199139fe73f8c229887310c6954fbb8d2e18ac7254aab951a1d142e58ec7114a2aaa5fccaef17f13ee612c81931c59330e69a8be916b6166c2e383ff17fa308c5f3860709e2330a7dbcd6d098632e270ec145096637c2785c9a113363c2a573cb39161e273c7b94f5f875e3baa77bcb0f1ded3c264ac8c85190e2d6c7d58cd3082a31ca5e1c1091785310e6218dde97f31fc46414f4d92b22d6c2178f4c94d3112c2598df094cf299c5328a5f063229a45fc8c111332267c7414f959d8e332a6c3cd87187e3e525b3c3ff139a29044d28887156228245b38f0918ae27d47164f1b9472282451b8009184e301c6d783f916ae3d7c78d4ad78166016c72549119b862b1c5d64dc19b8620b45d64f13940e282c59d8a4f1ad93c5e59c8a071416293c7ba8db3152a37f27b4c9a1133620c43548ced17fa2d6c5268f691e2d2d9e59c89cd1a6e281c5048a0b0b4e0ffc6ec8c570bee2d241c28d6d1d7e31cc5268b669cdf1a8c7374f9185ee3e42490c95715ee2c045648887035638645ea892115aa23ac4738cf11a423ecc7898ebf1ec22d8c5a28dc112222d3c5ba8bb70f6a2c9c6558ad7187e2b9c0aa8aeb06ca38ac11c8aa89d5b022c7564c05938630144eb8e1c9f6b2d0c55b8a41147e2d2427c87c118a638e45968e531c2a0024793cbed189e3c9a70aca09180e3e7c70a4fb399e220746904fb195f625fa7aac2f71eaa3832645c95505ee2ddc6458de29f5f273c3498eed961e3bb46fb4fad92aa379a7d5cb5b0e123d327d4cafb12aa04244bf4fa792362a945d789e69cfb2d8c41880bf1cc22e1410983ff0b4e39f2482c959120a038c23f8d189d9b25644828ecc99ef33dc5bf4c019676293c6d94d399a721932784c9cd07fe169c7848bb49a7320b44ba87e712ee3a92586caf10586348270aca09137a301c6d38b0d1c293e7e5968f9e96f72a3c21a831917e62dec69c8a5d14c626746004bc7886a2f1a7d2cf691a553e8e4aa8afb1ca933f657882c319f93bce34983851de53e7e7cf8e149f4304244aa8afb12fd37666ec8f9f849e2d5a779caa718ae3bcc46d4f9d964637da7cbc3ff1f2d34464e78b391482281c51f8a0b162620a47b88d111eea313c6a24f9b971e16bc6284f99948234dc4bb8c111672) (q (ReplayFast.packedGroup 6 0x3e043068bab17aa37140c58f8f130e36142c48b2f19362e245d58bd51b8a290464e8d3712ea2dec4bb8c11151e242459c8a07141625644f88959193a24a44ee860b1b2a3ddc5478d37142e287c7dd8e4293e32ecc6348b5b03be04dc6398e6117fa1b4c50f89f0930f2f344b18e171a3216f43058d971b0a326c5d58bd51c2e2e246e28a41193a34dc4ba897718222a3c21a8fdf1d0e261c7218e7b1e022be45fe8c51148626fa7c7c9c1137a23b44e189dd154a321469a8a571ae639e460689bb19362e247c0860d17562f546e2818b12ea25dc4848f7d13b611fc0a58bcd16022bdc4b18f8f153635241e485bd0c1600ec6188e0b1b7226447868d209f772ff40a280251be13cc655b84f518353f0623f8ece9ec7155c7b1860c9d3f327469b8a4112ee304474f8aa5190a34d46068cc99f123daa4edce79193a326c5c489dd12522a946428d35181a26ec7c08bb10c1a276c6c2890919362e244ac84b91992186468c847f1b8a2eac5ea4cc9944634dc64d8b8912ea29045068a07086a2dec4bb8bab18222f546e2847f02963b3c305803b1b2a36e47d18c811c86285c70a8b2d0012394c7938c73017e018c5c28e5f18a1242e3928de49a9311fc0c58d189cbf2c4c59f8d3e9e4f27745208a3f0cc23c9a73ccc9d1a6e2adc27a89c1137a23b464d8a41138639e472f8d35190a3e9c552897713ba278c52f8a6518222a3460d861917be1ad47248e8d1ae6352469a8c85156e13d45528c1b13ce31c44ac8d35190a2adc27a8aa518362f7c35a8a41193a34dc4ba8ea312ee304452f8a65151a390430c8e93145e28b451589e313ba242c64d8591064e2fa46648fc11b862eb45668f31146a3eec5f38c3918e62fec7e54d4998a635245d68dc31a8e29f272fcc0d1cbe326c73c8c0d11d23a9c4e089bd11da270c7a88d7312b2275c5eb8c0d191e275c552890b141213145d58bd51eae2b346bd81091c8228d45c28e6115862c446208bcb16ee3f0a6bdc9d7193a34dc5528bab17aa3d5c4ac8f310c562b34262890b12ea290421a8b7b12ee31cc6088d7b1e9630cc38480e918422cbc2628a23148228345038a3f162211f40cc8d0107f218446138d93189a2412610cb85001630845208c9d1a6e25dc60889d717562f547ab89591e6218ac6398acd165e242c0058fcd1a962b145e58d830a8214346168d2d1a9a30fc5bc8e61065e0ebc7e44c219a962b147218d830a82285c6968b79075e107c5d18cba991f2f346478f5717562f5272fcbab179135264b1890b159a0d246a44fc192b22cbc4858d3718d23f045d98c731cbe04dc6108bfc98832cbc2628a0d14121bb42868cab188234125d1cba31a4524165498d709af72cbc511890b193a28244558ad11af62e1422d8b111cc224147e1ce43142e3d9a7ecc2a1187a2de45be87050ce201946214c3d944628345038a93024e154c61e4ea79aea2ebc69848e99cf227044de88ed138623a47538fd91ef93a9e6068d8494fb221c30c89631602242c53e8ea71a1b258c1d98d0c9a933f0c6a44c3d9b2637fa7b3cb2f1ece223c6038701187927c66108f3313e200240178db2920b290469b8977182210d45068a070c1622ac4828d9515a23ccc5c285ef1ade2cfc6378c509fb32f5c6068f891ed63f6464d8f6b12b232745c48f77142e287c7218905188e25644858c9d1a6e25d45208a3f1f822ecc6348e61026e2ff4541897718e63b5c7a74c479b8a2eac5ea4fd9979a3f6464d8b89188e37145d58bd49fb3390c7ec8bab17a93f665998959193a326c5c48dc51c2e351c3ba86190c163f646cb8e611bd2223c7d78e7a920b34dc30c860b151e36547bc8bfc9cf3327469b8ab709ea27044de88ed193629044e18e791a6a3214552897713ba278c52f8a6513ce304460d8a8d17be186435a8e491ae63ef45d68dc3120a31c273cce79168e327469b89c1137a23b44ba8a41138630347f98dbb13ae3d446b98ad5179a3fb46998c709fdb3d5c7de855717562a3c7988fed1b9e25dc4a88967165a38546088bfd00123cca6ddc9c1137a23b44e188e91fe639e44ba8ad5179a30345eb8b4719362e247c48f6b139e36ec7218fab1edd3fce60689c1137a23b44e18ff313ae3d447f18d730aae3d5c5d58bd49fe727044de88ed138623a47f98c0d17ae39e45a38c9b17123e247b589cf1b76390c6a98bab08fe3db27f9cbcd09f23fca6ddca41147e2cb450b8e531e2638546a18009189d39e6564890b193a34dc4e089bd11da25d452089c3169239e455b84f51b762d24564890b193a34dc55b84f5138226f44768a4113863b5469a8c85154a25dc4ee89e314be29946088c1b151a2f7c30c8d490d6a234c7248aaf1ae53b565a48fe31daa2d246068d531412390c5968a171bb2326c6068b491aa6390c5a38a17165a394c5118bd7171227044de88ed141a270c5038a0b1ad6295c4e789eb0cc235cc7898d6d149235bc4a98a4d15d636dc4d58c9d1a6e25d448286190c1622ac5478b7b12ee269c5fe8c7305d235fa76acff3179936ee6dd8d35190a2a944f38c1b18e136ee6068d849cf3398422d8e791b762a3c5bd897718223b5455b84f518362f7c35a8ac1181a34d46428aa513ba278c7244ed59ae63b544a8895f12c6259c5fe8a4d1d422d1c4e18a071382282c5eb8c0d179a2eac7218a23165a2f5470a8e531ada) (ReplayFast.packedGroup 6 0x28345038a0914163d9c73081df1d4a2ff45268f33187a00242f78c27151a2de46038db31ade0fe43828065132214b44df8315023e2bac6b28c51188622e45368c729dbb278c5528c851a6a30347e28b2f098a278c5528c851a6a30344848c9d12ea290451f8a091e9631546198b5b0fbe077c09b8e611dba04246ad8bcb16ee390c50b8dd913fa17dc5ce8c7311ae2a0c65d8c4f18953b7659784c51a6e25d45208a8f16f62ff44bb8c731822226c07486d31dba3cca7f5cbcd1fd6258c48489e3154a326c25c8f611a32385c5d58bd49fd72eac5e449d9921229044968b5d134a18644d18d37182226f45598e331a6a2ac463d8c9b14122fa44ac8f4b184627647118feb18e61e54074892517ba26f45598e331a6a2424520892d16ba269430c8c7b12b23fac639819916222ccc4848f4b184603a43ca8a39137a3c2423e8d0109be0fe43088dab19662f8c6b48b911a0a3d9414089fb111e2ffc5a98be109022d625eeccb51c82384462a8b5b03be04dc5f38bfd0da6223c50d8f0b17ba2a62492c92d16ba29044d28c9b13b2388c55b84f51836042470c892512462fbc4c38bc30c192f765ee8d0693b326f45598e331a6a2424520892d16ba269430c8f4b18461d1469b8ab118f62adc27a8a0d14122fa44ec8a171e7a285c59784c5121229044968b5d134a0e8c4d18d37182226f45598e331a6a2ac44d0899b12e225ac5048be91c8232d45888f6717ce116c0ef8c9308322ff44a98fd89e7b384462a87df03be31cc4fe8be693b32cbc2628959183638645ea89d9176e1bb42868cab187e0b1460a8ddb143e2dd45fe898d026e3cf2632cab709ea306c70c8e2d18e22adc27a8c1b17be30144848a41125a2d744d281090c3234dc4de8ab31c662ac470c8c7b193628241938be912b231946048909148224b45ae89a50c32268c69b8c11137a2acc7198ab118f62fa47268589165e29044968b5d134a26f45598e331a6a390465a8f79142e34427bcc9bd156638cc69a8a41125a2d744d28e41196a16245978ab709ea306c0848d371c322ac45f78f7917fa287c6884e4d9c2231543ef81df026e31cc5f38bfd1e163d3a604ce231fd631cc4328c09125a2d7463d89091482269430c89591fd631cc43289bd156638cc69a8f4b18460e8c4d18d3718222ac470c8be91c8232d40cc8e4d125a2d745208bc3134939365f78e4d17fa3c2c30b8ef69813384462a898703be04dc5f78be717fa2ccc44786d314363022632cab709ea306c5ef8c0512b22424520892d16ba269430c89a31a6e30444de8ab31c6634d46428e19193628345048e351e2a2fbc63289209e47257c7e34e4d9666324c5f3888f1f5d3de64ac8f789243388c27c8d19124212e47084f1592b204247d84c659212285c70a8b2d1ca63ed40048cd31e4e1f7c71c4f6192c6275c7b18909137624ac64e8d3712ea290430c85bd0c1622ac21a8a8f1b2a365c4bb8927130e30441a48e431e223d845998b8517962c446188c5101ee31944df8bfd131a04dc78a4c658dda0b3c6038c3f0e0230b44fb8d0498632be46578deb002630c2660c09f0cfe33443378cc09ab72cbc2628d3712ea290451f850d185a30fc1628c151bb6287c5fe8a8312ee3b5c639490b95de242a4fecb2f1bb2223c5ce8c0711ae1c044fe8c149d4b263444588a5179d23e673c8a5713c62a946428d35181a26ec4eb8f630c1a27044de88ed13863d446b989091256326c75388f914ae278c5528c851a6a30347528c9d1cf2295c4f18aa5190a34d460689c1137a23b44e18f511ae6356c64d89d71d4e26ec7b1860d12b212e46328f5719d62f52752cbab179123e65e6896309f223e44dd89750b7a182c45589771d4a249a47ccd1911f239347ab8ceb17a9393657b8ac71a7234827b1c9171ed53e3e5ea8f569ab7326c4eb8ea7121226ec69b897514821864455803b18f210d45bd8db912ee2eac6088bd51eae245c2ab8ac70c1a3c445868d5b170a2f2c5b288690a5a2c942868c7316f21b3c20f8a931bb617bc5278e0694af3cc45ef86b51cf227044de88ed19362adc4e18a571d3e392430c8d73121227c47c78f63181a34d46428aa513ce39345208c85154a25d475189771d26279c51589091e4631546384e4d98a6258c7268d19097231c27b1ca5719913c8e5978c9d1a6e2d6c3ef81df026e31cc7308f2317f93e3e73c8f3117be1ad452b89c1137a23b44e18e491ae63a7c64d8e8d1f1e256474f861912122adc27a8c9b18362f7c35a8fc11b862eb448b89191ec53e3e7c78c0d1a6a32145528c7113cd3e3e7c78f01138627047c7895112be390c70a8d3b17562f544f34f0192c62f3469a8fa7190927c664d89db1b862eb448b89190c19276e48e891f0c193e3e48486191ed6155c5638d5502da334a52bce7919362e244e089bd11da270c4ee8aa5190a34d46068a5713763e046b9860d1f1e276c4f88d850c32242464e8d3718aa1f7c0ef81371cc23c0449489dd12ea28fc5418a1f1eed3c064bb8c73125227745208f771e9e287c76b8bfc93e32f346c289090c32258c64d84b91a32385c5d58bd493b73e3c4438619138226f447689c313ba2a946428d3514ae35cc4848c0d19362e247be89db179a2bdc6868f6e930f258c57a8e549f1f27044de88ed138627745528c851a6a295c6b989091cf230344dd8c9b1712))) (q (ReplayFast.packedGroup 6 0x34445c286a3100a30a46158b650712264c5c08a810a063c5a6c1cc9b17122eac5ea8dc50296022c4ee8e6f1a222e127ccc8ed1e1e327464d8b8912ea10d45bd8e9f13ba2a946428d35181a26ec7c08bab17aa37147cc89dd154a272c504808b1f2e39846c28b2d0116272c50c8a41193a34dc4ba897718222ce44ee8a8f1a223ccc5c28bfd15961a8c402898d12b619144458ce10dfa00cc14d8d831b3235e46968f429f332f347cc8e611b0a1d845208d3712ee30444e58b39141a281c4ab8ca50eea09b436e8a511b7218340a58eb31ce20d44351883115a631445c28c73166a2cfc05783851f393e6664e8d3712ea2dec4e58b39151e10d450c8a071412282c2d38f990b4e326c5c48bab17aa37143b08f811376272c64e8977143234dc4ba8957194a1dd407f826d0dba36046df8db919963e2c56c8ac90c1a052c67e8f5319013e661ff8ef31cf63e644b28e4f17f93e6664e8a091de631cc7cc8c9b17122eac5ea8dc50ec22bdc58089bb12ee25d46f58e7301fe0fdc7618ae31c161d942428c909ce71d8457b8deb1ce61b7449e8db91f15393e24a8a4d1c9e2eea7ccca411a6e25dc60889cb14323e640318b3518a13bce4e58a191de53e2e57b89cb14323e2c62d8f5397962c9c7cc4f0f9e1e3d4c4f18aa5190a34d46068e4319363a9c7e28fb1821225547d84f0f9ea6275c4f18aa5190a34d46068e4319363a9c57d892b193a34dc4768975148226f45478b7b12ee2eac6088bd51eae24345638f0f19363d4c4eb89e3154a321469a8c0d1d4e2eac5ea8f57158e24345208c9d1a6e25d44bb8c111c862bec49588ed16aa365464e89d717562f547ab8ac7121a290469b897516f625dc6088afb140e28fc50583ff155a31cc6ae8c8d12fe25547e24d95979a25747098d391f6633c44bf890d0f5604146ca8c8d1d023c4418d86dd1862346a787ce611e1e326c7538e4313ae2eac5ea8f571e7625547e24f3b958e24345208c9d1a6e25dc6088a8f15f6281c51f8a0b1e7625fc5568c8d1aba3d72787cbcd12ba384c69c8fb319e223dc5b1883118e60f8425e8fcf17fa19e47878d0709be2a846d38b0b15713f3e3228bf717b52ab64e680ef143a288c4f18a311b6628546c8800902ce34745008aad06a6107c6a24a3181de293c0178a8d0e0a0d4c1ed8ba315593d4e47a8f531cc23cc45ef86b5193628c47a98e6113ba2a946428d35181a3df464d8b891f0226ec5d58bd51b8a3f3c6c24a319d3e3a340848eb713e23e8c6648d35190a2a9463889e6980b326c6028b8891eb3cc45f78e4313ce25246064cc9981a3322797cb7519713cee57d8c9d1a6e25d45ad82730b363d745fe8f3b17b63cbc3d54fcf9f9e18347d181450492052c3d586eb11e93d4e7988bdf0d6a32744768c9b12ea2adc5208591064e3d4c69a8c851d463e9c552897713ba28ac5168a3113ce3a4c74f8e8d17de042457d8f8919363a341ff89cd15f604240d58d37140e282c5118a1d12fe25845fe8a4d1b6628545d284df02ce084c65a8aa71596316c6508b63183231ca553cdc3175a3af45a48ad7154e31cc095889b1cd93e26629895d12fd3d4e64e8bd7181a3df45528e431ea630347c48fa11b093e264768c0d19923e245eb8d8519362e245d58bd51b8a3e044dd8a411a6e25d45bd8977182210d450e808b15f6272c1ff8df7170a2b2c5c78afb15963f5465089db0fce36547d14b8f98e61a4c5c78d9515a21f9c4998f9b1a2d2e3e4aa8a411a6e25dc6088a8f086a379c637802518a22ff414983e9171d3d4e5e68f531b09361e6c381909ea7257457d8c9b17122eac5ea8dc5194a09b46de897e9e67281c5058f33149a3d4a7cdcb6304563e6a568cacb020a365456888f30fce052c6904f278bee2e7446b8f269bef2c4c4148d11042637dc58e8da31816344a632caed1cd130166e289151ead23b655b84f50b220c9c4768e1918362f7c6028c651e2a27646384f15956e13d460d8e1918e22adc27a8c1b17be38d46328c05121229044968b5d134a18644d18d37182226f45598e331a6a321470c8c9b141a28244ac8f1517de248470c8ab709ea306c63d892d16ba29044d28bdf180a242471a8f1517de256430c89a31a6e30444de8ab31c6634d46428ab1142e2cb470a8fb50012334c3ef813718e62ff43678f0b17d923b64e089bd11da270c73c8a5713c6275c5528c851a6a30347a889bb1ae63d8c30688f91fd623e473c8a5713c62a946428d35181a26ec4eb8f630c1a27044de88ed13863d446b98edd14ae27044de88ed1386278c5528c851a6a3d446b98c0d175631e44ac8bc898f3295c4eb89e3154a321469a8c0d1ec626ec5d588f91cf218344e089bd11da270c7a88d7318f22f244f18aa5190a34d460686191756182c6ca8a8f193a34dc4938a17143e3eec6e74927993a25d430c8b7b1256275c4f18aa5190a34d46068f630b7a26ec49388ab12123c443158c730cca2b3c5208d3712ee30446bc860b1b32360c5478435141227f43058d95181a2cbc5bb8e551796265c2868ca9185927f672189fd1cc2077c752880519622ff46968c5116f2098c6074c7997562f244f18aa5170a186449589d71ec616f44dd89270c16366463c8f67170a2c443058d9516ee38745e58ac318813d9e7218a171622290464e8d3712ea2dec4bb8c11151e10d459784c51446) (q (ReplayFast.packedGroup 6 0x275c64e8d37106226dc7ab8ceb17a93abe63983e104e633645ab8e0d07f204c46a289e507b608b46918d0708fa2d8c7578b849afb290469b89771822326c7538af7143210d45478b7917562f547ab8e13121a2b1c2968d7d07ee19347818e5917fa2d8c1a886a3106229342cd8c51170a2efc6394e459d4e10d45bc8f8318a22eac4c88b0517aa3d5c709890d158e14b47224e2582fe1edc6714e0d9726363c7064cd9859e2e7461f800d1c1b244457b89fb14023f1465589571c1a2f2a488c9cd07c209cc68e4e659292278c5528c851a6a23b47878c0d1936275c7538c2b1cfa2f344e68e611ec626ec4958a19193a3c4c46d85f70c22399458e8b27166a2c3448881ab110e205475b860d19b225244f18aa5190a34d46068c2b19363a9c4768f0f1cfa2f344958e1319d62f5266cccd916fe31cc4188f8e99b3273478983e71416281c59d8a4f1b6633641d78dfd16ea3afc7e24cd992ee296469b8a4118e633641b388311c4a335c5b28dfc9f1f320472c82c3158e37347c74911948234dc4bb8c11086a24441818c50961b3d8c64d8ea7137625d45bd8bab03563adc5ea860d1eae2b1c5864e6594322734789863d0c2217dc46d8a0714162cec5278d3d1b66275c7b18c9b1d4e26ec4958a39141228dc5ab8b6b1d2e24440d5809f1d6e18347328a4f167628345038b3d1a7e2b4c4e885531bfa0734639811d1fdd39964f28b7f18e6047469c4b7f8b3627341f083af0f8e3474737ca031a4534e61b38831190223f46714911948234dc4bb8c111936275c7538af7125610d45478bab17aa3d5c709890d158e24445fe89bf18a20d4472c8d3912ae2f22488c98d12ca19147818bf719a309b46df8cda9d2f326c7538af71ec626ec4ba8b7b175606ac04f8eb717aa18347ab8e13158e3a5c690816d0d3623f46684e7d939a39844eb8f631376278c5528a19193a29045038a39147e28245058a37144603bc5968e7d013e3adc3068911143227340778e6f165a288c5208a07147228fc5048a0b146e14345bf80090bde235c1628c071b5e36cc7898ca716ae29347328e3f13c939be4eb8f631376398473e8eb70c1a06ac5968a2313c62a945208a07147228fc5048a0b146e3e545d58bd51eae2b1c5e58af1058639bc68b8b8516c60b941a888f71fce288c5038a0b149e362454985531b663b146fe4fe79e322aac00488d7180e36bc6d98c4916ae39047f349119b063c645558009184e2a846038daf1b660fe45ab87c3149a00bc5b589e51a3a15844238a031a4630cc639817f0f6e20c46714d83965a3c4c6c485ef024e2fb2720c561167e1de45544f1981de288c4e689e31ae2399446d85ef17a22dfc3e18a011a3939f659680ef1446273473089e3154a275c50c8b4b193a34dc4ba8a41140e28e45048a0b146e10d45478b7b12ee2eac6088bd51e663d5c5fe890d158e19146c48a8d16f22aac2968009180e36bc6d98b570f8628c44f28c731cfa016c1748f189b132cb451c8a09146e3c4c2fb85ef0c7a2d5c5f6850313c930ae4a489e3154a3c3c64e88ed0b4e275c6428d35181a3d8c64d8ea7137624ac4f18a191482281c51f8a09141627347cc8bcd176a236c0068f131ae22e746ec8bbb16322c6c58e8b27166a12546b68c2b0b5600bc0d58d89170a2b2c7208b0d0c1930ae64d8ea715ee34dc5208435151e25dc5d58c1117aa3d5c7098b79132214b45448f0317f92c365d58bcb17aa384c5864bb587fe27347bf89f517693e664e680ef1f2d25267988bdf0d6a326c4a488ed1e1e3cc45ef86b5193a25d42c883271f3230ac6c18c0d1a6a32147518aa5122227343a28815110e06ac5208d3712ee30447498a6514be34d45ef86b519362adc6e083ff0b4e290469b89771822301450c8a071412282c5118b2d1f3e3e5c72785f7169205245fe8d6d18e616ac7638c709b83314c6e08af707fe169c5328a5f143228247548bfd092a29347278bbb163217dc5e28b9d18ae2e6c12b877b192a3cb468f82130df232d47488acb1dfd24467308a4112ee3a4c5328a5f19362adc4888eb713e2290469b897718223a4c5328a5f05a2027c0d58a1919362cb47c08b4915ae31cc1398f1b17da2dd444d85af17fa3a44322888b15fe0d446718d1511fa2b9468b4f81965a3adc4f88a411a6e25dc6088e9314ca297c50c8c9b1f0231cc0a482731e362fb45ba889b0b5e2ff479c8e909223314c6e08af71d6e27c45208d3712ee304444381ab1432326c7548f8117fa31cc526859b12220d444c98b6306a21a8c7488bbf1969244672c8eb3122125267468f7d13ba25224c9cb351d212efe37c8175167e2efa754c965195e3aa46f54a6996c602fc5f24ec79d8e144c4c68b4b12b63cac66d8b7d16d62de458b858b14d137063b08dc09c9f281c5048a0b1c9d360e6158c0517562f527c0c1ab10623acc6e18eb9175930ae7cc88ed1e1e27745528c851a6a30346158c9b17123e044dd89dd154a272c103809f0356286464e8a0901162cb47cb8e611d6e18346c18993165a022c4ee8a1914122b8456f8d11170a1a8c4028c2907ca05b46398ce11e4e395a4c9cc9b1712264c64d8b891f0226ec75b860d029606ac04589dd1cde34445c249939b8a2eac5ea4c2b979a361464d8b89110e32946e28bab17a9360e4ba8a3f17e6360c04589cb13ba29045708adf15fe) (ReplayFast.packedGroup 6 0x2c845388aa8968723b44e68fa713c62a946428d35181a30ac0c98b43140e28245058bcd18ea288c5978bd7152e39845478c9d1a6e3e9c4f18aa5190a34d45e68a23148225d45bd8977182223b45a18c0d18ea27346158193165e3ccc5fe8645086a281c5058997001217bc46b8db31e26329c3e18a31151a2de4639870505d230b47ad8bda932f19144cb8cbb16ea2f6a78ece4314322ccc63086f11e3a315c2fb8c0713f61f0c6b6870115472c7c5514d6793ae2eac5ea8f570a5a2bd46b38c8b160a2f2c6288c899652322273dc97516f639ec63981c51bd52d460e28c7297af2f5c7214f5b95de2f2a54bc8ed18560a1c7d389e3154a321469a8c0d0326327450489cd07fe2a5c7ad8fc513ae2eac5ea8f57148234dc4ba8b7b12ee304421a8193050e2d445bc852d13222a344ae8af5139a2a3c4f18a0714162fdc5fe8a21149a2ae446d800d1ada2af458c8b1f154633fc376858d0da62f2c5448f5518e53d6e7ad8e42952f23b44e68c2b050e290464e8d3712ee30447d389e3154a321469a8b43179a31d47c28bb50e0a236c7898a8c9eb72ccc62b4bf792ba2bd44a289d717562f547ab890d12d2290469b897516f625dc6088bf7004a3d6c54b851319a13d6e6398f5b1bc609b46de8dbf129e320c1808cce9eb73d6c17b8c3f17961f443768b2918692d465208d3712ee30445478a07141629646098e6316a22f22731ca4f167627345108e6315712d460648af516a22ff44c6802518393e9e55b8fa71eee314c6068d35190a2a944ee8e9f102a04245208c9d1a6e25d475189771822299452f8a2f145630ac7988bdf0d6a23b464d8a090b220c9c7bf88ed139a2adc7d38f7718a6303469a8c85154a277474f88871482327469b89751d4625dc60889e714ca297c5178a2b18563cc45ef86b5193628242c8832716aa0a1c1ff88f507fe0a1c4438109148234dc4bb8c111d26279c5328a5f13ba2f7c35a8af512ba3e5c62c8c73145a137c5508ab917fa0094641844b18e123d647a8b3318c2315c2fb8b490a522e446398c391d0a3af45d68dc31d0e31c27bfce611efe23d450c8c610de217dc5ce8b91001a3e1c63983671d0a392c7448943175a0f942c58dc3196a2de45888b7d0a9e33cc7948b631fb63a427bfcaf512ba25fa62ccab709ea326c7428e4b1f2528b65168a2b18b13e5e5208d3712ee304455b84f5169214a47c98e8518e53dde6158b2f11da28740f88a231f4e303469a8c85154a277474f8f31140e282450589cd1eee23b44e68a1d185607c45118fa7181a34d46428aa513ba3a7c3a28a41193a25d475189771d2628b45158d37140e282450582871f2e0ffc7bf88f5173e236c5c98b751ada0fe44a98a4d1f962ff46398961004a3f427bbcf771cc2321455289e717be1ad46388c85154a27744aa810912fe387456f8eb513e13dde47a8bd798c21bc462b85f70f8635b2725c221038a392a74dc9911d35386e57a895d12fd3e9e7d38c851a6a332470d8e61185623b412c8b0f1f4e321469a8bd7193a28247bb8bcd1e0a23d457a895d1ede2cdc5948bcb1e6e04244bf4f3792ba2bd459c8d3719362e245208a07141610d45478977175630445ea8fcf18a237145fe8f3702fa28846468f750dba3e0c6f14f6f92ba2bd47b7810912fd3dbe64d8b891ede290469b897718222a3c21a825913962c3c59c8a0d140e282c57a895d1f9e2ff45108a4d1eea2b9c69e8b7916ca1a4c4148b2313223d7473d8b8515d62c0c1b38221091a3d02782c2591e09386e61588ed04b228241438e1b11ea39f444388ed18560a1c12c8b0f1f4e321469a8bd7193a281c5058f77179a2bd44ae8a29142228846c28d971f5e3d3c5948b751cd22f2a6cbcc9b1712365c4ae8af512ea28fc7ef87750442378c6398f9513522a0c4bb8a8a9b2f37145d58bd49453272c59c8f7f11b638140178d6c9eef24a450e8f769cfb326c5c48bab17aa37145208c9d1a6e25dc60888ed18560a1c12c89cb1f4e39f457a895d14522cdc5948bcb02fa365c21a8c5104da36f46378d849b2f378c5ba8f4f1cf528a65208c9d1a6e25d45bd8977182210d45aa8faf145239ec639822107ca37ac6cb8d9f0ada33f46b08b791cb60d145b18eec9cfb24a47d38c851a6a2f5c4768b4318ea3ddc5e64cfd9612359a56ccad9159233f44ed4f0f9396022c7cb494986ce20c43758ce2985730ac730894913ae278c5528c851a6a30347b18c9b1d4e26ec49588ed1e1e327469b8a411cfa2f347328d7d164e2cd44bb8c111c8a3adc3068f8f1c2633ac5ea4f8f83563e3c1a88a7f1d3a3daa6bece651292278c5528c851a6a23b47878c0d1936275c7538c2b1cfa2f34730892b143232746be8c9b13ae3a9c49589e312ea290451f8a091f2a2dec74b8b0d175606ac5b58bd516ae3d5c70985f7059e2b1c74e8d71187e39644d588ad1c7e0d447144d7d9afa3abc7098ceb17a93abe4eb89e3154a321469a8c0d1ec626ec7308eb70c1a205404f8887035623b473e8bcd143232745208a0d147e28247578a4d0b3633645268367106234e46408b6b11fa2d5c66f8bc50d36095c7978cd699b331cc66c8e0d16ae095c6a28b6b10663f146958b6d0ce230cc0bf87b710aa3302757c9e3154a321469a88ed181a39f45e68e61143232745208a0d147228fc5048a371d5e278c5528c851a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x26247054e09931238224eac9d5138a2952523ca471392289a541ca830a012fce5f98500998305fc6604b1796962c5a5cccb6917313dd659d8f7498c728646314ef384e63bca56cc6b315b13cae4ad8f2a9d6311fc7584c6992b231a2607cb4b181d3d1e5678f46993b287464e4e15942e38527a5c9091e953b964848ee4985b2ca46164f2d94363cb2765c2e91d95305e57d897e9c7b262c71e4e3f965638fa632c95718c93bd677a85e49da7285c7694f9f942e3e7a54eca9d182d23c647888ee9c331a940c881551a5229c462f491b9a5e246c6e44abf982e2afc0848c6e944b2adc27a8c1b150e270c4de895512b22fbc6b98d311a5d38de60b8e37179529ae4328b0f139e1a4c3848e050c22348a529ca531b1629ac59e8a249ca32c3c1a28e5091db27144764a9795f204fc5484bb98442071408e88eb91d635d2478cd75122e2474475cdcb1237275c6e14c37871230da533c64519b52ff64478be69cff256c5ad81a91cfd3d6657c8de29bab223c6ea4e1f81d2348a47fcd71149e3d7a481c90311fe357a747cc3b0d4a18d47474c879c762fba6a7c9351266353a6f8c955089637c26adcd5b190d27c670f89f09c93387c7244bdf97be3d62746ce1f1d1928f65fe8a3c9aef2f7c6bb4a9f97be2a7a4f4ca6713d134ee5338d3a9b1b299c6c64dc39c3e370a6a1ca671a8529ae5338a6a9ae3299c6b84dc997be37226b5ca671ad5372e5ef8dca9c772bd44ae8de69deb3bd409380651c75299e5338c169c6710546f54edb93163b6a5fcc95517f132666b98c989e8f18ac7a34c9d82922fb26eacb331ba930965958c24990b14645be4bf5823a3afa519cb310b5e2fb2617cab709ea326c5768af7176e35d45ea8d30947b0c642808973190e28f44768c2f14662f4a617cc87147a23b4617897517e92f7e4628e1f8d6a387c5ef4c87990e321469a8c9d1c66246a477c8ef11d622bc4788bb894c7305c4ba8a3f17e5305e4e28c1711d92fae5d58beb18a52afe5318abe91db164419388ed152e2adc27a8c1b1c3231c464d8ab709ea306c7168ead1c423e1471189cd1f7229044968b5d134a19fc0848d37137a2acc7198ab11c3225c44b68a091986386c7a64a97952e04247d389e3154a321469a8c0d185623b40c98a071412282c4e68f1d139a064c5038a091416288c50e8b2f17ae2cbc50e89cd032629045038a3f1416387478985ef182a3f142868b771795387678c8fbf0e0a235c6538c2d1f8a2ddc5e54f1d979a3c740848e1a9e0f2bac65a8b111add3e164e68be91f7229044968b5d134a19fc69b89bd156638cc5588e1912e225b45048c71165e3e146618be71e0e29044968b5d134a04244aa897f1c3a2b7c75a8e109e0f3c1c5f74ead99362adc27a8c1b1c5a3ab47118a41125a2d744d28109137a2acc7198e1917d225bc55b84f51836386463889cd15ee2adc27a8c1b148224b45ae89a5110e268c69b8c111c322f545588c7b12ae3ec45f78a190b4e2d9c58c8b27166a393c5db8f911c5525be5f38e1b17de286463889bd156638cc69a896f12d629044968b5d134a081c65e8cb5190a20546768e3908fa0f8475b8e110e8a19fc04f89a31a6e3044558897112da330c4ab8cb71846211c7858847131a19144458cdb12922dd471c83e1122211f47a24f0b97fa24447858f4499db0d9c4188cec9e8b03a45c98f449d5b38644968b5d148226945058a3f140e31c47d88bef165a28745f48ead0cfe34dc4de8ab31c6634d4558897112da27345558a091f322fbc7d88c7095572f9c75b8e11198632dc6118d83108e3c6468e8b8b155538b664d8e2d1e1e388c71a8ab709ea306c520892d16ba26940848e1914123c1470d8bee9c6b38d470c8ab709ea306c6388be91c5a26f45598e331a6a25bc4b58a41125a2d744d28207156232144438c9b1e1e388c70c8ab709ea306c59c89cb1f8e2fbc7608be7197a32d44148b131d6e384450c87450cfe027c69b897112da281c51f8a0b1986255c65b8c231f1a286457b89cb167229044968b5d134a205444389a31a6e30444de8ab31c6634d46428ab1140e282c5a483851bd63da471c4f8d9f1a3dd46fc8dfb0c2229ac50a8953149a2ff4322888b19b625245ba8e390f1e348a760ca1915ee272c59c8b5d1a6e28241ff85a71de6393c71c8bfd023a3b027e3ca41125a2d744d2810912ba3f1a787ca1d1d5a38b459c8a41134624b45ae8d37182226844cd8a0714163c3c5878f711eea3efc7414f0f943a2fa47568e2d156e13d460d8a41125a2d744d28207137a2acc7198d351c3225ac4b78a091c6a3c3c55b84f5183638d4520892d16ba269470c8fb118e13c3e5f78f0f165a2f9c6888cbd196928d64868acd146932fe2cd8a4d1442273451c8a591e26236c24384c31a3a32fc4238a449cc32ca44568c2c9f0b28744e689e3148228fc1438f85176a1c1446d8f131ae12a5e54b8e611f4e278c5528c851a6a303461588ed032632745038a09141627345a18f1d139a275c5d58bd51eae24344b48a411a6e25d44bb8c11151e10d44dd8193140e282c4a28af512ba386c7e787ab020a36746468bfd0dba2884526859b151a28844e68a411a6e25d45bd8977182229647898c1311b6184477c8b7f16a12a365468b79132232447058e7b10660f6c6b38f83166e098c68484df03462ef46d98c491a56) (q (ReplayFast.packedGroup 6 0x2df45ba8a07141628544bb8a9d156e314c4dd8bcd1a6a3b6c5268b7514c62ad41938be9151e326c5038a0b177a36cc6958f2d16722db43388be7175e3d8c6118a350c1a13c442a8cc0942b137c50a8ab718a62ad41938be917d62f545e68c9b16322ce45d789771482298c61d899516fa30141ed8f63158226ec69a86e1149a2a3c04f8619156a0c9c5f48a09172625dc5208a63187626545be8c0507b62b0469a86e1151e081c30c8ab5064e2fa464d8a090ce2308c7a58d731562315c3788a6d1a0e169c753847d16c62f9c5638c3719692e4e6958257178a2e4c6ec8be7146a183462a8d7315622444683884716c638946114a159b22285412b81671a563cb45b6867117ce308c2788b4112c236945394b4194c62b045478c0514b635cc4888b41198133de5118fbf1b66002426f8a5d1a7619845394fbf8dc229344e189c1139a273c18a8ba31a7635ac5de84a50bde34ac7df8a79142233da7dfc7f51f7d2e8e52e83db0d9e2e8a6d6cab5064e2fa450f8a1b11d936964948a63151e186455a832717d2326c5c48ab7169219845f58c5317aa2b044c48d7316d324247674a7392ee3b6c5ba8a4114c630ec4ca8b7d150222e448989610d26273c59c86e1149a2a745038a39141628dc5368d231a06399c3c78a7316d236945de8dad1b5e36cc6948a47143632b43e686cc96d324a45318a8f03562ad41938be919362e2455b8a0d141207a40048df516362b4c5878ddb18fe2fac6298bd515823dec5e589891ae62bfc22b8b6892c31a4c4e78b390dc229345038a0b14420e146d98d9109be095c5368d2a998f24245318a8f0c32077c6634a5b94c62a3c30c8f4a9e430e1468e4edb92ee29045318a8112ea28dc73a8edb14b63c8276dc9771482298c54089751cea168c55a832717d23b6c4ad89651dae25dc4ba8e751482298c5408ab709ea306c5478a39141228dc4a8895b12ce25846388c451a622cb44f28d2f001235cc4e68c9d12263b8c5c08f131f3d3b6e4bb898d14c62a3c3a28a411876336c667816d1db53b5e5f58bc8993b25dc5318a411dae327276dcedb1702296414c8b7c9f3f17dc31e8f9e9ebf018c6ba49e5965a28e45048a37180e36bc7cfcb571f3e2792541c977163a298c5208ed7144630ec5038a0b14221b3c52e8ddd16fa28144ca8b81149e0ebc6fe89991b66184408f8d2294232cb45928a63156e13d460d8a8f021230145ea8bef176e2ddc6384e5396ea394c4bb8b75193a288c5208a63187625d45068a071422285c50f8e7515061b3c6268ddb16fa28144ca851917022a0459e83af1ebe3804591861113a2180c6844a83956e13d45318c1b151e042464d8c051d1a29847918bee9ca7327455b84f514c6306c5478c9b138627045f686cf180a35ac7468c711ca63ea45f749c5938a04246374c9796562cd471b497992ee25e44e288871dfa325a51ec48d186d23c62898f2a9aa325dc5318a8f110e290477e8af5152126266e289d71ead3f4e5318a8f0e8a25d451b898f18fa39d25d7cbad156e34c46298bae9bdf1f646f7494d9432311249dc9091275366e48487df19a52f4e34b8e76926f37ac49b8de29e7f3cfc60649af811626ba4efc1f1135d315648481df18a932664e2888719493b465ea89c50212306c7684c17938a04244aa8c1693c322bc4f089df1931251e60d89c502122f545f78bf9176d3f864e288871fc13a0e1f28cb493432a4c52581070aa62a7c5de8dfc9ebf28447af4e5d87d2180c72e4c85816620c46794ce78896320a4d7ca1d17d9349e6938a111a5136d66da87a6992f071464b4d159a2a26bc6734bf395261d7470348ed97d6373a4e2ca8f14c52e1e5a38b86999327146644beb938a2faa7bec9c51ef9244e48988ec981b27146064bcd938a2f324ccca4f1c0d38be3b68ce4933f0884743497992f2267c4cc8e2e94bb1b3c3828ddc94b7296c52c8a5d12ea25dc5f98c3b190a2a02558c3e1070a30124b9cb3d149e0ebc7758dff0c22340c4e089c307c20e144f44b838ba629744ba8bf3151e1d141f6898d16d62e0c2e983ed16b604dc289897297072f3c5c188ed0f5a244a5c1c96712e723b44b98b831562298436783af134129867248d729563087433089a1967a340c1fc8611184e381c5088a32950f27144c68beb18a6373c5608961179e04dc6b9c9bd138635cc543499b8bca266c4d08ab114b629847414bf397e623b24dacde9136a221c5478a62936b26d41e4899f160232bc5748add15ee2be44a38bd31232366c73a4bd38e8a26845e9899f129a1d9466e8e7497a72f4c4c68fd3199e357c4818b6b131235444ce88f097a7267c73a498f91da26344c78bd3133e28f451d8a82944f289c3788c86933b23b44ce89951482298c4898b8115020ebc7708263149e2cf47074a3b933a265452e8a3b170139d64768a37147e2a0c73a4d9b931a2b7c4868d9b1c1615644778d569b3724344c68adf15ba366c6d08d5909fa23be0b68cdc9393286c6224a2782122a3c5314a558dc234a24a3ca8f14c53d1e1318d0894ef34a453b8d0697e72fcc73a4a9f9496049c50f8cb8985319945678c2896d311fc6904efb90ca2da477d4f17939e0d1478b4ef796d2219477b4ca1968e2b2c6504c7d92b62dbc63e4e4792c6123c7234a85950a22bc54f4907920e3d1a7f8c9571fe126264c489469c17) (ReplayFast.packedGroup 6 0x38c23f8d3d198e35d45ce8be7111e2a62767c9091db62adc62989bb179a34c47678ab5064e34d45318a8f0c323b9461182a117d2326c504891718aa3af475d8be7196a35d424a82131666223c58b4ecf94c62a3c30c8c9b17123b3c4c44bb58a5a252a473c5a7092a239c5da494b960a252a5ddc5a7092a2eec5c68ab8962f1e6c58b4ebb922e25645318a8f0c323ef475d860c942b25dc76d8a4114c62a0455a832717d2287c50d8a21142a25dc5208a631db6287c5408a1b18ee28844a88a9d156e13d460d8a8f110e326c6f58bd112ee29045318edb143e2a0450d8c77151e221c4a88a9d126e2adc27a8c1b1876326c5c48a9116fa29645c08b05157e26445f78d630a5a26225e8cc711a62385c6d64a1597d626b65ea8dcf1a6234bc4d64dad9a5e35ca4d6ca351ae52a764bb8edb1482298c5408ab7153a26b450f8a211b5a314c5608a351ae526b64bb8a4114c62a0461d89ad14b22df43f289131db61b844bb8a15153a2ad41938be91482298c5e88beb150230ec4d68a5916fa1f944898edb14962dd455b84f518362a3c16883af13f22bf44bb8b75135a29045318a81187629645be87e512262a7455a832717d22f445f589f9138627045968c1f1ad617bc76987f51ca52bf65f78afd1a2a270c4e086cf0fea35ac50885ef1ca5345654180090bde2e545de8e070f4e32e45758d0316d62d8c68a4a1597a22eac6068d351a6228544bb8d3114c629045e88bab181a34d454e8ab5064e2fa45f58a81187626b452c8b7d0fca244c76d8a4b16ea2a3c1038c051eae1b3c54180090bde2ef45f98cb5159e1b8465c8cad092a32c45f34cad92ee29045318a81156a0c9c5e88c3b135a29645be87e512262dd454e8be917d62a0c1d78cac95072a0c5f64cad92ee29045318a81187626b452c8b7d0fca244c76d8a4b16ea2a3c1688c9b147228dc00485ef172a2ef46d78e070f4e32e45758d0316d632b45b186d31a2a2bfc6ba4c1f92ee26b45208a63150230ec52c8b7d0fca244c1d78edb0dc22a7455a832717d22f445f586cf14962dd45b78a8f05a22adc27a8a09165a3c947698c1f1b0600242f78b63139a301c70a8e0716ae356c5758b6b15e62eda6c1ca171b052f464bb8a4114c62a0461d89ad14b22df43f289131db6292c5ba8a3917aa2f4437083af13f230143678bc512ee29045318a8115fa2f546988d2f187626b452c8b7d0fca244c76d8a8f02121b3c51a8d73197e2f245b58fac978b373c7698009172a2ef46d887a71a56348c0748a4493f3198478b4a3595fa298c547810912be25fa4bdc60d0dd60be44bd4c5594c62a3c30c8c55146a18325e8c977153a2f3469a8bd51a6234bc5208a63150230ec4d68a5916fa1f944898edb14962dd464d8a090dc20ebc50a8baf180a2f444e68d7313f22f144bb8a9d1936298c5d78bcd1a6a29045408c3b135a29645be87e512263b6c5258b75151e06ac55a83271f6625dc5b58a9d156e314c64d8a63175e2f3469a8a41187626b452c8b7d1db6292c5ba8a81151e0b4455a8b0719c60fe43088be31c0e2c7454a89ff12ee2b3c76d8a4114c62a045478207156a0c9c5f48c77092a32c45f349ff9a2a2d8c11584371d4e328c1408d049f6732d45f986111a46340c67184bd03322b845728ca31aea155c7d94bc59972095c2618bc51c0e2c745ab8dcf138a2f225e8c9771a622a745e68d35142a301464d8a63175e26b45208a81187629645be87e512260ebc76d86e1156e314c5258b3b16ea2a3c1688ab5064e28345038a0914162f446d98d91187e137c6fe825715d62c745498cb9196a2dac4ff8a63151e2d2475e49ff9a46340c4ff8a0516c632ac7f28d1493f3298c54781ab156a0c9c64d8b490f2a27e46ba8aff158e33c45b1822b1a4a32d45f98610996319946584af395e63452671c97716d62a745e68d351482298c5408c3b135a29645be87e512262dd476d8a8f05a2027c55a832717d2348c68180e9097a2d8c6118ca31a2a31dc24a8be7046e06d46714a1592ee26b45208a63150230ec52c8b7d0fca244c1d78edb0dc2292c59d8b75151e0b4455a83271936281c50589cf1e2e36cc6c888651bfa095c6ba8aeb152632e457f8cb516d608ac68a49ad92ee2a7455a832717d226b450a89771db62a744d68ed7149a29045318a81170222e44898c3b132a2df45ba89c3140e27045058cf6942b2fac5e44ed7956a0c9c5f48a1f1dad26b64bb8a4114c62a045c088b9122626b454e8b751db62ad41938be9151e326c55b8a071412282c55f8dad142a2dac58c8977142a2dac76d8a9d1482298c5408b81157e36b445c8913187626545be8b7514b92c665f58c5317aa373c5608d31149a1b8465c8257178a2d5c58c8b331b2235d448789cd139e35cc5d785571ddd297651189c3140e27045058a4d0dc232e412b8bbd184e364452e89cf1a7528564bb8edb153a29045318a8117022afc6d688b9122630ec4ca8b7d16ea270c50389c11416293467b89771482298c54088b912263b6c3708a4d153a2afc6d68c3b132a2df45ba8ab5064e2fa455b8bcd17d6314c69a8bd5158228544e689cf062a088c6b98c0514b60f6c61186711a5606445de8b9709be327c4fa8d22942b25dc5208a6315022afc54e8ab5064e2fa45f58dcf17aa2f3469a8ab718a622e44898edb0dc229346d68c3b132a))) (q (ReplayFast.packedGroup 6 0x24dc5a78e0716522c9c5f78e129c0f25dc66b89131db61b845268a4114c629645c08edf12622eac6068d35142a2a745408a8f156a0c9c5068a09137a252c74d8b65196a381c5368d231a0634ac1ed81991b0d2c6e5da894b1d362d9465a8f7398e23d5c59c89cf16263dca703ca151db6283450484df07f22ef46c78d2b14e231fa66bc97714c63b6c5208931156a0c9c5f48cd717d63bd461d8a8f15023b8c5c08a5916fa292c5d58c0d1a6a285454e82d1156e13d47038bed163637fc5748b25196a2edc4308b069bff2cec5038a0b1526154c6ff8e011b22368c60588931a252c1e5838e2e9c0f25dc5058edb1482298c5478a811dc62e045258a07142a2cec0048db3177a17bc77a8c3b14b22df44988bab181a34d454e82d1156a0c9c18a811f1c0e2a7c5498b6b196a1db47674cd792ee335c5208a63151e2a047718b8119362e240e28415044204744c488eb177625dc5208a63150224c45d58c0d1db62adc27a8c1b156a0c9c5f48a071416398c513828706062f9a5ddc91b1ae5335e4bb8edb1482298c5478a811dc62e045258b3b12622eac6068d35142a2a7455b84f51836221c55a832717d2326c5038a091416335c5b180630abe1db45f38cb51526154c5d48d751aee34c45dd8977193635d46988edb020e292c4988a9d1482298c5408ab709ea306c5478887156a0c9c5f489ad17d63bd47928a3517dd2eee6b989cd177636cc5f78dfd1f263bd45f549ad95f2258c6f54ba992ee084c2a98a931482298c61d8a5916fa2cec4988a9d1db62a3c4438ab5064e2fa455b84f5141a281c5d48b111dea2d7c5f58ae9165237b424f8bb69cef298c5478619193635dc6b989090fbe39dc69e88ea99af25dc5208a631502335c57f8a8f102a2a7461d8ee3170229645be8e5b135a326c6748bad1b8637244988edb05a2221c55a832717d232fc4bb8a63151e2a745208c3b15023b8c5c08a5916fa26b46748f571db6292c4988bab181a2adc27a8c1b156a0c9c5f48ef519e62d6c1b38be71e4a31c44e28bee997f2fac6f58ded12c626cc6b98c6b16d632fa66bc977135a298c5478a4115022a7461d8ee3170229645be8ce91b923d5c40a8edb14962cec4988bab181a34d450a8ab5064e2fa45038a0b17be335c4bb8a9d1db629045318a81151e221c55b84f5140e282c57c8deb1d2a258c6b986f11cc5335e5f58ef5197600242f78db3139a0c546b98e070fbe2a4c7418cd699e725dc5318edb14823bd461d8a8f15023b8c5c08a5916fa24c45d58c0d1a6a2a741688815156a0c9c5f48cd719e60f944d88cb518d62dac18189a117cd33a6168881510d23a2c6748ae515be26c467249ad92ee298c5478815153a290461d8a811dc62e0452c8b7d1cb6285464d8a071416275c6e189ad12ee29045318a8115fe285454781ab140e282c7ba8ad319e126b66ba8b0f1ee9396e2a78e5b0dea33ca6f3c95f1bcd24c65e4897717aa34c46978a151db629045318a81151e06ac30c8c9b171224c44d68ef5165a24c44d68bd51f7e3d5c6378a4d1db531be6378e1f001131be4bb8bd51f7e24c44d68f570cc2298c76d8a411dea2a0476989c51b9d2cb64898b2d12ee298c5208a81151e04246374b2d9b9e2cb44d78b2d14c6288c6988d2f142a2a3c30c8c9b171228246038b5716d63cd44948989158e25dc6038a15153a3b6c5208a6315022a3c1688c9b140e282450589cb18c236cc6ba8a4b15fe018c7648b80958f35cc4ac86971b353cd64bb8c07141234c46978a4114c62a0454781ab19363d5c69e8d7318c235d457f8ac71e6926be0048ed31bbe2d245c389f71aea30146e28063135e247448f8d731d9a32040a5860c9e6b016c79a4e1f944628545038a0b139e36ca7dfca631db6290449889ad1dea288c5ea8a1519362e245038a39141624544948dc50d9e2a0c0048b95177a36c43d38fbf0dc23b6a7dfca4d1b6634ac7df83151c3e2912498c97717aa2a745208a6315022a3c4438c3b19362e244ab8af91bd624dc548898916fa24c452c894b17012f4e5e989889a7b25645318a8f0c3218ac6cd4ecf84aa31aa4d6c97717aa29045318a81135a3b3c4bb8edb0b3627345268bcd1a6a34c450a8a9d1482298c5408a8f05a22ad41938be91876326c5c48a071412282c69e89771db6166c55b8c5313762f346988a15153a29045318a81151e0b4455a832717d2326c5c48a0916922eec5f38303175e25dc5318a8f14822a041818a9d1876245c498892f12962e0452c8b7d09a6095475a897a975f2ebc4c48c5d123a35d41a88eb718d618344c189851a9d34f669e89151d7a371465a88e717ce0c0c5da8b811676296454985531e2636cc5be8dfd0bee09543e38c6118d63d7c4894d3d92ee2adc62989bb179a34c450a8edb1482298c5408ab5064e2fa464d8b89140e28245058baf13122ce462e8d3d1aea2e747eb891d14c62a3c0d583511d6e3acc3064fd797ce169c7eb4ecf938a373a4d6c9771db6293455b8c5313762f345ea8d311a5e28545208a6315022ad41938be91ae626b47678a99122e31545f384951db629346988a1519362e245038a0b166625dc50a8edb14c6326c520862b0aae244c6ba8edf1baa2e9c7964b33975e262459c89cf08fe34f46ba8b9d1ba92a664ac8bcd1a622ad41938be919362e245038a0914162ebc4c48b39139e) (q (ReplayFast.packedGroup 6 0x3f845db8b2b13e634ec59c89eb13de219469f8b3d167e2e046a18cb51c7e034474d8a7b169a05cc4e98e750df61b8469249f792ee2adc27a8a631482306c66b8c7117aa2d2400481e915022ad41938be91386270449d8beb16623bc44fb897714822a045318cd717aa2ad41938be903d22d2455b84f5183631c449d8beb1de22cc45d58c0d1a6a2a3c1038975141a281c5058b3913d627b404585891a7e39dc5758b3d167e2e0465a858b159628f471e8be71cea0bbc0838a4d143e3eda4fbcd3b13ee27cc6ef8a171da124ee4bb8a8114c62a3c4438a4118762adc27a8fe112ae3bf45db8de9169e032471f8b7c99af25dc0f48a81156a0c9c5f48a4114c62a3c4ba8a0d1386281c51f89c11416335c49d8b2b13e634ec6f68cd7156a0c9c5f48a63156236945e48beb1a6234bc6b98909151e221c30c8c9b1712270c4e08d3b1b8a21946ba8af71a1937b659c89eb13da244c69f8aeb167a2e046a1858b1cd638fc71e8beb14de29e473a8bc9149a3694510859b1f4924ee4bb8d3116922ad41938be91482298c61d8a8f19362e2455b84f512762edc5f58aed1bda127c0be8b7d1b8a262452c890d170214b474e8d551aea2b943ca8e6b122537b64bb8d311a5e2d245318a8f110e29046f68de11dfa258c4898ab11ae524ee4bb8d3116922a045318a8f19362e2455b8a41141a281c5e4893b1aea325c5e48b4914c62a3c2cf81ab19362e2455b8e9d131232646298bcb15e2115c56c8d20992f2e0459d8b3d1b4a2ac44898eb91eae26244f58c991a7e314c64b49f395022cac5068a0913ee27cc6554cd79386270466b8c9b1a622e1c6ba8a811662288c6978b490f0e083c5318a8f0c322ad41938b89141a281c75c8f57131227ac4f7808b1a7e35cc59f89090fbe27546348eb11b0a2d8c41880bf17ca303266bc91319eb1b3c3308d3a9b4b326c698893b1aea34bc6b98da513ae3d5c48c8eba9b4b326c698893b1aea034c5c489c3138234ec6e28da519e924ee6988d2f1692298c547861919362e244e189c11276270c4e08259032634ea49dcd7312b224ec4eb879512623d5a49dcd3b1b8a2194071893b122524c669e8912953b2edc7f08bea9b4b298c5478887194a3692540c977156e13d45318a4118362a3c4438ab5064e2fa45408a9d1262335c5a48ef517d62be46f5895718e225dc76d891314c62a3c4438a4115022a7466b8b4912622ad41938be91dea2fac4d68d31156236b276dc9771db624c455a832717d229045318ef517d62a0457c8cd716922a3c4438a9d1bd6255c52689ad142a2adc27a8c1b140e282c7718b81167626cc6d989cd1ae634bc6388d30936725dc4d98931156e13d45208a63153a2a0455a832717d23bd45f58af919ae2d2454788871bda30ec6f589571dc62e0452c8b7d093e2edc5a7895d183628344e189c1141207a469d89f319562c9c62249b392ee29045318a8f150224c455a832717d23bd45f58af919ae2d244438a9d1dc62e045d58c0d1a6a0b446f68c3b14b22df44d98b07196a2a4c55b84f5093e2edc1e48b3b1db6293450a8c9b171228345038a0b125227ac4f689891b663a545938d3e9deb25dc5318edb14823bd466b8a1515022adc27a8c1b151e042464d89c3138229344f4897714c63b6c5208ef519ae2d2454e8a81151e205461d8c9b1dc62e0452c8b7d177633a44bb8a4114c62a3c5408ee317023b6c5268cd7169224c45d58c0d1a6a285455a832717d2326c5b180630abe1db45f38cb5175237fc6e58ad31d1533a66748e5b19e62eb40778dc299e725dc5dd8a4114c630ec5478a811dc62e0452c8b7d19ae2d2454e8cf319d21f7c6e48d7293d3244c367866102921fd437089e91a7630145308e8d04ae385457f8cb917de2dac6f34bbb92ee29045318c3b151e2a047718b8114b22df476d8a4d1dea335c5a489311756303469a8a15153a205455a8327125227ac0458dff196a1db46798e5b0fbe2eea66bc97714c629044988a151db62ad41938be9140e282c66b89131dbe2c6c5f58a2314da252c54185ef149a0c546b6494b92ee29b45b28cd71226298c5208a9d15022a3c10e894b170129b676d8cd712261b844bb8931156a0c9c5f48a4114c62c6c5f58edb19ae244c76f8a1514da137c1fc8c2715063b645098e1e94db25dc4988ab5064e2fa45208a6316362fac76d8cd712263b7c5d58c0d1a6a285454e8c3b151e270c4e08a6d12ee2ad45318a4112622eac6068d3519ae244c76d8edf1a06348c1de8ca316c60c9c5f48b1b17d6285454e8a81151e0b444ca8585170231ac5258b6b1972095c77484c294db2df452c8ba314da399c5c08ddd001217bc5de8d6b1a56284c74d8ee6963725dc5208a6315022adc27a8c1b151e221c61d8b1b16fa2a5c638897719ae244c76d8a4114c630ec58d8b7d0dc23b7c50a899517023c5c1d78d31180a34bc7378977153a29045318a81151e221c64d8e17135939be6b989cd1e26236c3088e6f12212c6e4bb8a63148224c45d58c0d1a6a285454e8edb15022adc27a8c1b151e221c55a8327140e282c52c8b8116362edc6328bb512963a6c5268b651ee632d258dc9771482298c52c8b8112622eac6068d35142a2a7476d8a81156e13d460d8a8f156a0c9c5038a0b149a2c6c4bb8a4114c62a0457c8a9d156e13d460d8a8f110e255c55f8f591bd6) (ReplayFast.packedGroup 6 0x397c69d8bff1a1e31c46984f3f92ee29045318b81156a0c9c79f8bc89a1f298c5478c9b175a3ae46ba4bff962234141408bff1a1e102c6854f3f97562c2479f4a33926a244c5408ab709ea298c60d8a8f156a0c9c64d8bc918e22eac6988c0d1a6a2c2465a80f71cbe35d47ab8eb980b63ae2584c9351226162c66b8009156a0c9c5f48a63151e25d45848e9b1cd638f45ba8beb1cea287c5f6493592ee335c2fa84df00122a045318a41151e1d144ba89c3147e27047708935166228cc6ed8951141e287c73a8d85131a2e046a1870514ea29ec69d8d091cbe1a4c5b183e91bea399c54a8ad316b61c2467d8b6b179e16d45318a8f040e2ad41938c2318ce30dc601493592ee2a045318a411dc236144bb89351256275c5408a6314823b8466b8a3f1702350c7a38dcb16c6180c1f48c29181a3a745e64dcb92ee2a0466b8a6314823b8449a8a3f1a860f6c26f8d089e8f0f6c26f8f469d3b326c5c48a6317562f544c48a8f122a384c74e8f7a9853298c5478207156a0c9c5f48c9b1a6a2f9c65a8805186e2c246148acb1b95361659e8a4f075e37f249ac9771502298c5208ee119ae270c4e08d3b139e1a4c6fa8a95126a293c6fe493592ee25d44e189c114c634ec49a8d8513e625dc55a8327139e335c3498df5162634d465a8ad31502298c5208ee109be2a3c1038be914961b846818b8093e739d455a8327139e335c3498df5162634d465a8a41151e2fa45c08e9b1c4e2fac5e44d85926a30346c24d039a062d8c1f48c3717cd33d65318a8f110e25947138936926b25dc4e189c114c634ec5408a411dc22a3c4438975147e24d45958cf513e627dc6a18a4b1cea256c5a78b5712ee2a0449a8b2b138627045318d3b19ea27cc5a78a41187627dc5be89751dc228fc6a18a4b1cea0c844ad8a0903d228344e98b4d04722dc44948a8f110e2ad464d8ca31fc2389c6f18cc515ee23aa7f0c977156a24d45408a0903d2283459589c31382298c69d8cf513a62d3411c8ca3064e397c65a897514823b8451f89f313ee350c5258e75167a08746fe895316e23f84547853d17d2326c5c48ab717d62f346298bd515822ec46e28933127235d423f8d730e1e2d8473f83e917ce3adc20789da9cff25dc5408a6314823b8466b85f509be2a3c3a28ab5064e33e46818b6b1cfd2d5e69a8bcd1efa389c57b8de299eb2a045958b39148228345038a3f04c62c3c67a8d3f167a350a49acfe11386270469d8ab5064e2fa464d8b89156e24d45408ab709ea326c5c48b37166a2d5c7ee8ed11b892d5e5408b35156e314c71b4935926a270c4e08a631a76335c3808a81151e221c55b84f512ea255c5ab83b3185e25dc5ab83b314c62a3c4438ca51386270469d8a8114823b8451f8a4b1a8637cc4b08d72985f39d47138c65126e2edc6178af517aa098c6e78d311c6234bc3788d72926b2fac5e68c5317aa34d45608dc51cbe32d449a8a6317962b04547859f03562ad41938be908fe2b645788e371ae63bcc2d38c5b0d462f9a779ca091de524d67bd893519ae1c0454082631c621bc471b49359ae6256464d8b8917aa371449a8a631796270c4e08d3b1502335c3808a8f02122ad41938be908fe2ddc7bd8dcf04c638c44478cc717cd397e59c8a81141a281c72f4a4b967a08745254df392ee270c4e08a631a762a045208ee119ae17d4380851f156e13d44de8d2f1aee34c41318b0f1a0a37cc768877902ea317a5abc977138627045318d3b12522a045208ee119ae17d4380851f151e221c64d8b89156e13d44ba8a3f137a37146e1891b17aa2edc6328ed11c4e39d40ba8b571ae613e46ba8263161e341462f8c0f1be61de46a14e2792ee29045318c3b02e61c4c7134b5792ee28644e58b391502298c5208ee119ae25d45038a0914162d5c2fb8d6d1e2e29345c081731ce93f765318ab709ea2a3c4438c9b194a35d47688d309fc32a047f08ae916562cd47ee4fe19386270469d8b391502290466b8701141a281c51f8fe104c62c3c7188d3f167a350c67a8ab5064e2fa455b84f5153a298c547861919362e245ea8d311b8a34bc7ef86f116d235ca7f0ca63151e167c0d58c9b17122adc7f08bd51a6237146ba8c9918a627bc64d8b891fc22f546e28d311aea32645e68d35138627045318d3b167207a45408a8f03562ad41938a41141a281c51f8a0913e627dc6a18b3d1a7e2c4c65a89d3169a08e4651870f0e7232024f7cbcb15e2115c56c8d209fbb298c547888719362e2455b84f51c6e3b446298dc512ae3f7267ac9771502298c5208ee119ae137c0f48e3f14f634227efca63151e221c55b8e371b9e3f7c62949d392ee2a045208a63147e27cc4fb8d43167a3b842fa851f137a00a44e986fb155127ce0f4851f1502283450489bd13e53f860f4851f15022ad41938be9156e13d45068a09137a2fac7f08957176e27cc4bb89c31382298c69d8a8114823b845478887187625d451f8b4f1bd227dc5be8d430e262cf410e8a4b1ce927ce63f8cab0472274a525ca4b1bf927de4bb8a8114c629047708cd709be07a428f8a0d141226f40688a7b169a342437d89d299af25dc26f81e90a3e2a0455b84f514c6290460d8ab5064e2fa45478975141a270c5038a3f138228244de8b4919ae2f546388bab181a34d44fb89131dc227cc4fb89131386270467a49f397d6)))) (q (q (ReplayFast.packedGroup 6 0x29ac5408b7314c62a3c3a28b0894d72df450b8bcf0c0e308c384878f14d6341c6c6832e95d739d450f8cbb0bde39446b54f7192ee35cc5208a8114c63bc459889751ee22eac6068d3515d6275c7ab8d6917da39844bb8a4114c630ec6b98aeb15022cc47788f711756303469a89d71eae35a46ed870516fa26545c08919122e2dcc55a832717d2259c62a8d3d17ce0c845c1899c92cf25dc4b38a411502298c7788b31156e13d460d8a8f02123b4c6ed8c450a1a2edc577897e9cc3287c73a4c6d9226277e2898f2a942f2fd46038a81156e13d460d8a0916d600945f78a17137131364bb895914822a045318ef116622dcc61d8ab709ea25d47758e75026e3cac48988ff1da6376c626850d16fa277c4a34f2b92ee26345318a8f0e8a290461d8f2b16fa29645c082e918da25f466d4eeb92ee29045408a631de2288c5fa8bbd180e2adc27a8a07147e282c50f8a4d137e32ec6d985ef11ae0c5408f8ca71dd632e46b88b6b1cc2251a6b4c97714822a045318ef116622a3c55a83270bde235c6b48b91157a23fc483891291ff2e543d385ef1502290451f88fe95d725dc5318a4112122a047788b3119362e244ba8c051b8a39445f68a1f1cea04dc4a889349ca325dc4e78b0f15022cc45118a63151e25d45208a0d140e39442f74f7192ee29045408a631de22cc45118a8f12ea28345038bc91ee217bc5ca87a715d62a045208a3f13ae3d5c69e88ff12252bae6028b0f139e39427b8c97712b224245208a8114c63bc45988b73151e1d1461d8c9b171225d45f68ddb143e39d44c68137126a37144c4870516fa34f45844e519ca23dc46b78e051702287c5758b650d2639d471e891291ff098c68483db11fd2c2663e89df96d6267249aca63151e18645d94bf592ee2a045318a4100122fd459b89351de2277c5848bd51a622f4c6d6493592ee2a045fa8b37126a244c66b81e914c62a3c4ba8a41141a281c51f8a0b1fe22f546988d2f17a635cc69d8b39161e272c7ef8d3f1bea2bac59e8b65005e2e046a184fb1c7a38fc73a8a6f14f228847d24d3b92ee3fc45ea8d311a5e2f4c6b98bf519ae07a45208a631876270c51f89c11a7638dc6168e6114022df46a189cd1e7e28842cd8f13131d3cfe79f89351226298c547874512ea28dc4788e749c6f2adc49a89131fe22f547ab88691482298c4cd8f3f12f2314c7828e36931f236c68e48f1931e23c278fc97714c62a3c4438a411dfa071478f4fdf9e0a3fc45ea8f3f126a244c64d8b89156e24a44c48e371fbe08846294f059fe22f546988d2f17a635cc5048bf518c217dc50c86f115022cdc66b87011386281c4e08a0b139a3c1462b8c631a761f0c4fd8aa31ad9241e4838cb5167e03dc5ff4bd39e7e24d44898a63151e186464d8b890fbe24245e98f3f126a24c27f8c9771e7e24d448981e9156e13d45318a4118362a3c4438ab5064e2fa464d8b8917d63fc477e893b176e267c0e28415123626246b98b3b12ee290449a891314c63bf479f895703d22a04547888718762bd46a88de316fa2d3c71f4b3b97de2fd43788a81166e335c0f489c3138228244e68f0518c634ec5008c2c97eb3cfc49a891303d22ad41938be919362fd45848beb177224ea5fac977126a244c66b80091502298c5478619193629045ea8d311a5e35d45fa8b311de22fb44a88a1d1ae61f046cd4bf599362f546988d7517ea2adc59d8bcd18a634d464c8af11796326c6988d75126a244c0f48a8114c62a3c0d58ab5064e2e245068a091cbe24d44898a631d722a3a72fcf571312397c6e38cb5017e2d346404c9996762f5464c89351226298c75c8a8e99333cfc49a891303d22a045318a8f03562ad41938c9b17122adc5068a091eae262472f80b319322f346298d35196a02fc5658cef168a115c39c8ca317952c264bb8a6314822eac6068d351e7e24d44898cd700122a04547874518762ad41938975138627045988ef117da376c50f8e750a2626347958b7d14b21c145c08d3b1612397c65a4a4f95022ad45068a09169b2d1439c8ca297eb25dc79f89351226298c547888714823bf45fa4ca3994608e45a64b3b9e7e2a045318a8f166a3ea46e74f3f926a244c5408f3f15d22cc459b8b35179225dc55b84f514c6290460d8a8f110e2ad41938be919362fac77e8bb91bd625746224f3f92ee24d44898a8114c62a3c4438ab5064e2fa45208c3b193625d45068a071e7e2cec52c8b3d149e34fc5be8dd112520d145878dfd16ea3bc47478e7516222f545f58965136a047411088ea962325dc49a891312ea29045318a811e7e2cf45278dd1068a37f47478e750a263bc45ba8a07141a2cec69f8b0f1252083c58889d5187629645be8787151e20544438ab5064e326c5c48d31131235d42a780b3190a396c5348ba1179937465888a07141a2a0479f8b3d167634fc5698a63126a244c0048ab5064e2fa45478dd11d162adc27a8c1b18e13a2e6988f571a5e3a2c0e2862b1ae62f7c4bb8a8114c6290477889de97bf2fac5e44b1192ee29045318c3b1e7e29645be8a07141a2a0459e8b3b1a7e293c49a8913151e221c55a832717d225d472f8553162237f46878b751de23a3c6988e7517aa2fac4b289b5023a07145ef4f3f926a244c66b8787041e1c045408ab709ea306c4e189c11e7e25dc5208a6314662e0279fcf3f167e) (q (ReplayFast.packedGroup 6 0x28246978ac11a6230345f78b35137237645b58a6717cd336e6b9813719b631145b589b892bb2fd46038a81156e13d460d89bf188a29345208a63150225dc5e4894d17ea2ef4547810912ba2d6c65c8b6b1c7525765e4895d12562adc27a8a6318362a3c30c8c9b18e234c46978d731212385c6694bc99c0a2ad41938be917d62f224a6ce05156a0c9c5f4894d156e13d460d8c71160225444958ab709ea298c60d8a8f110e186464d89751a6234bc6b989091c2e286c56e8aed15ea272473a898d026e389c56d8903199a26d46f48e09128237ba50dcc9b125634c46978d731c2e24245808951156e13d45318a4118362a3c44381090c3230ec4ba8deb195e389c5be8e7514b2286c5c08c45132225144818d5f1c1234346f28d1919a61c6c47d80cf120125365f58bc89257381455b84f514c6306c5478109156a0c9c5f4897517922fac4958a21129a39d40128e3a925724ac5408ab5064e298c5208bc91756303469a89cd18022e045478e0517d22fac4ba8e8f1cea389c74d8cb5167e2adc27a8c1b18e234c45fa8c9b171228345038a0b167224a44148b131b6626242d58cf515c22ba457b8e6b16be35d413189129257381455a832717d229045318bc917d625d47478e7512ca389c4e68c011702264455b84f5183631c45fa8c07151e221c0848a09180a3d5c495852d1ac62b846f58e1318c225fc6224e8f9482298c55b84f51836381455a832717d22f245f58bf5177a301c5408a8f021225dc4df859b149a311465c8b6b1c7525de4bb8e8e9dfb25dc77e4ee192ee3b825c0c977170130ee4bb8c3a98032fd45038a0b1801381655b84f5183638144eb8fab01de30146388a6313ae38147d580ef199234d44e189c11ad60ddc6028c9b03e23a340a4891316922a045988bf5180e2adc27a8c1b151e04240d589751a1e277c6e18e75137e2fbc7d18afb13e23b445648a4f1a413eae4eb8e051692298c54786191f5629845c38fab1c0a2d245fa8ab709ea298c60d8a8f0d9e13144898e151cee3ea45f74a6194c23f044ac87f51b36244a7d5cab709ea306c6388b8793ae38146988b87180a343c367891293af38145fa89d70b12022c70a8fab1c0a022c2c4866112262d2473b8e05169224a42c4808b17ea38547bd8c0d1a6a198448989eb15022cc45118ab709ea298c60d8a8f021206ac55a8327141a281c48f8e05169216240458bf51c2a2894330891314c62a3c30c8d9a923f35cc697891b1a62247448f8bef1f462bec7688a8519422b2465a8d21167e293c61f8d409ef7298c54781090c32326c5c48ac117563dec7218d7317aa3e8c4c48ecd13b538164bb8e051386298c5208a811de22cc47b88a1d17da17bc4e08fc51ad6272c5058a0714462fd46d9802f172a1e9c13989c3138235ac4e58bf515423c8469189c3138235ac5fa8da9148228fc4de8f171ae21e3c4e34e0592ee270c5318a4115023bc45988f71143a2fb42f789c11f8a35ac4e58a0b140e288c5fa8db3005e38145898b0f15a6254c547881503562ad41938c9b171225d44898e3d12ee270c5318a4115023bc45988f71143a2fb42f789c11f8a35ac4e58a0b140e288c5fa8a4d1b6538f673a85131e2e2e042c582e91c7a3a645708cb51a6a30347be8bab1b8e2f546908cd5127e37127e2c97714822a045318ef116623dc450e8bed0bde25d47e28f131ee225dc5208a8114c63bc45988a1d17da2e543d38a2317ea2a845038a0b139a09cc4888db3140600bc6914f139226277c73a8a4d143a288c5fa8a07141627346d949df92b6277a7e2c9771256275c50e8a411502298c7788b3114462fd455b84f518362a3c55a832719362e244ba8a0d140e28fc5058c71139a34c44c48fc51e2636cc6068b811e32254c0178a4d0f8634d42968ba31cea244c1748ecb1a1e3a647834f19943a3c627b8cbf5156e13d45318c1b151e042464d8b891ee238547e0892b1bb6257c64d8b89194e34c44c48d2f1aea246475d8d7292bf2f246388c45176e34c44c48d2f1aea245c48c8d7312be3ef4485860c994f2adc27a8ed09bb725dc4eb8a411502298c7788b31144628345038a39147e28242868ddb0bde235c1628ca71c7e32ac63f8d71096a294c6b789990aa6374a7e0cbf51c2a3eac5fa8e15156e13d460d8fc117de3c8c6e18bd5175630345128c1712ee29045408a631de22fd45de8ab5064e2fa44ba8909126a2d6c09b81df1cea2f9c50f8a4d1e9232e260bcd73182e35da791ca63151e042464d8d2f1aea3c8c6b94fc194c62a3c30c8c9b171234c46e28d2f1aea35cc4848fc09f572adc27a8a6318362a3c084861919362e246388c451a6237146978d751ae62bec484895f08fe3eac6f28d1911f6276a7b8c97714822a045318ef1156e13d460d89751ee234bc6988c71142e25dc6978d3114822a045318ef1143e3bac65d8e511c91285e73a8a1712b631344bb8a17131a29045408a631de22cc4547874518762adc27a89cf1ca23b4c6ed89470fae2df44ca8c7d17022d6c28983451df6244a626ce49189a23fc6364c4d92ee29045408a631de22cc455b84f51da6376c28689469ee325dc5208a8114c63bc455b84f5183625d44e189c11ae63dc46388c4d15d625dc6268a6314822f545d58c0d1a6a25645408ef116622a3c3a28c3b156a0c9c4e189c1131a04dc795891304c6) (ReplayFast.packedGroup 6 0x98c7554c65941225545d689511b9e2adc27a8a6318362fbc6298bc915022a3c4438c65176e2cac6f58ae115ee37a26f5ca0912ea26e473a8955156e13d45318a4118362eb44a88bef1a6234bc6298bc9151e221c61d8c9b1bd62a4470b8b7d1ae6166c69349b994122eb46298e27199d25466298a0917ea301c5408975137e39d47138cce98a728244aa8e0517ea301c5408ab5064e2fa44ba8beb1b9e26fc6298e74941325545e48e0517ea301c5408ab5064e2fa4504895112ae26e44764bad92aa38145fa8c0715022ad41938be912ea2eb46008ae912aa2fd46038a8116e62adc27a8a631482306c61d8c9b12ea2bdc5ea8e271dfa39d448989bf0dc22fbc6938d3116fa26746ba4bd598022bdc5748ae112aa2fd46038a81156e13d45318c1b151e186455a832717d2326c4ba8a091bd22f545f78bab137e375c50c8c0d1cea222c5f3888f1aee35cc7438909026e334c1a488ea975b2fac6298dcf137e39d2743cbc914c62a3c44383b31d0d3b865408a6314823b8464d8d75175a098c77b4de997922a045318a8f0c32290461d8c9b171234c46978d751bd22df452c8b811322358c7358b650a5a017c0b6891313123d5c7708bc7139e3bec1398d729bd32f245408b7314c62a3c4438c9b171203244ce8de9133e07144c44c0197ea301c5408a4114c630ec4ba8c0112aa38145fa8c0715022adc27a8a631482306c55a832717d230ec5478975132a2df47238a4114c630ec4ca8b7d13222f245478745110e277c4898c531c4e33d46f58c6512fa337409b8c89025e28646b9895517ea301c5408ab709ea306c55a832717d228246978ac1123634c4606882d17de2f9c6bb8b35111e375a723ce75137e349c5f78dcf0dc2166c6988beb122634bc7238d7298032e0452c8b7d18022f245318a8f110e2fe46294c019cea26fc6578a21139a3002657c9551c0a2adc27a8a6318362a3c4438ab5064e2fa464d8bef1b9e34c45f58d2f195e385c6b94c8992aa2a0455b84f51836326c5c48bef1b9e37147098c89176d28665fa8c071502282450c89b898a725545e48e0517ea301c5408a63151e186455a832717d2326c5c48ab714122fac5e68c5317aa373c4dd8ac1122e2cd44dc8dd7143235cc48481371766262475d8c5517fa3a9a693c955179238145fa8bbd180e2a0455b84f514c6290460d8a8f0c322ad41938be9193625dc4df8a4d1a4e2fbc6e78e43197219c46988beb181a28846978d351ae6308c70b8ee492ab2f245fa8bbd1502298c5478887148230ec55a832712ea25545b78e7512ee2f0449a8df115ea2a446f58b7d169229645c08e9b12ea2dbc73a8a4d12ea2dbc73a891d178237c45318a8f110e2f244aa8af51bd610546b98a21126e326c5c48f1f13122ee45a48a41126a2a044bb8bf5177a2a8455b84f5183632e45b58a2715713a6e4898a4d1d36339c5b584b31a4e39745388c5f14ed339e5318df1151e2f2457a89550212339a62fcdb518bd37c649a8a4114c62a044ba8b6f1cea25dc5e48e0517ea2ef45478619156a0c9c5f48c9b17122adc5f58c531be22f545608b6b149a32e45108d73121234f455a83271c0a2f3469a8a4114c62adc6298ac112ea2dbc73a8935150225dc5fa8bbd1be22dac2598a4d197228846b98a8f0c322f247a58c2317d22f9c1f48b3c9a7b244c69e8c69131124d64ba8b6f1cea24d43708912926b2f045e4895514c62a3c443891d126a25d45b7859b1ce924d66b9893515ea38ca49ac97516de39d45e48e0514c62a3c30c8ab5064e2fa45e68df11a6a12cc5f380451e96308a48ecbc1179225547028a63151e221c55b8ac118a6267c78f891a978325d45b78e75179238145318a8f0c322ad41938be914822adc6f884b3178234d45f3891d11020e6c022891318463bf47a58c53158235ca48ec91d1be22dac5208a63150225d45b78e7512ee2f244aa8e0517ea2ef455a832717d2326c5c48ab71972288449a8bc912ea2dbc73a8bf5177a29045318a8112ee37c45b58d27123a32e45108ab5064e2fa42598bc117ce34d45a58db1151e186455b84f514720fa459e8a45184629e470c8f4b187e35cc71f8d2f1da234c249ac9131dfa2fac6298bd5158235cc3ef8d3d121224d44c44b3d97ea2ef45208a63150225dc6938c3b147219c45be899517022cf41d78e0317e226646c587a708c6349467c8c5f061e30925e0ca63151e04245e48e0517822f3248ec97516de293473a4df194c62f2454781091be1245e64d8b89122e24744c44b6f9792298c5208c3b16de00945ad8fd316b6298c5478bc9004a25543a2898b114a2f3a7e9cb8114b23f4c5be4bf99c4e2a425adcb5b14c62a3c0848bc9004a2fe44aa8b4b1c0a2a043a28ab5064e2fa45208c3b156e277c322877712263b846678e270e622fac5e68c53150e2f5469a8be71796308c1f4897315022cac5588a6314823b84068878f1a0e0fe40d18d8f189238fc55488ad152a27346028693173125ce5be899512e62e02667c98d1792298c5478745114a333a5e4ca63151e1d1408489751792257473a898d1c4e25944a6802515ea333c4c08c82929b2f244ba895d1cea2594713898d129a24ac5fa8c0715022adc27a8a6318362a3c3a28a0919b62f244ba895d1cea2594713898d129a2fd46038a81156e13d45318c1b151e1d1455a832717d2))) (q (ReplayFast.packedGroup 3 0x390c6988c0d1a5e2f9c48b8b47194a3adc58589891b8a246475d89e107c22ae2667cccf1cea25dc4df8bef1d7e245c489899f131221a44bc4ebf9792298c5478887168e32947098ebe922f2ad41938be91b622a04177895519362fd460389bf1c8630345f38ab709ea306c5f78d311a5e245c3708a4d179236bc5508b89140e28e45058a371aea3b8459b8abb122a246462a8dc51ae61e544e68a211a3a36cc4fd8a03163e34145ec8d089b6325545fa8db1177a2a0455b84f514c6290460d8c3b193625d451c8a09175a314c4a88bef1a6226e473a8977149a319477e891314aa1b846938cb916fa29145108b3d195e) (q (ReplayFast.packedGroup 2 0x39d44ad8bcd1b621dbc5f38b6b151e1d144c68645114a2f3a4abcbc912ae36c45b5895517ea301c5408ab709ea298c5208c1b151e221c4cd8c9b171225d46678bc91b6225545fa8da7180e2a845408ab709ea298c5208c1b151e221c55a832717d2326c5c48975137a2dd47138efd1cea244c4df82ef17de) (ReplayFast.packedGroup 0 0x5e4897515022fd460389551c0a2ad41938be914c6255c5f58dcf137e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040080000000000000080000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040080000000000000080000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  exact peel_all [8,34,58,66,77,103,163,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b81,b87,b93,b102]) rfl
