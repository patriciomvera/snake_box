import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440451)) (.fork (leaf 100617059360903) (leaf 464584073995))) (.fork (.fork (leaf 99513654485029) (leaf 42280214599)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 56335047)) (leaf 141302345474257)) (.fork (.fork (leaf 457201197817) (leaf 72019286745091)) (leaf 4301323)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 134702322573365)) (.fork (leaf 871577492225609516479488393248) (leaf 112705378295877))) (.fork (.fork (leaf 88521357598865) (leaf 55237185)) (leaf 4596271))) (.fork (.fork (.fork (leaf 56679153) (leaf 4538781)) (leaf 4522397)) (.fork (.fork (leaf 53823291506) (leaf 1247920940039705221737177874552)) (leaf 52228882915351))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 138004481728683)) (.fork (leaf 55073325) (leaf 4260113))) (.fork (.fork (leaf 4407791) (leaf 1030033819615609698665949691936)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 54139323) (leaf 1168690358751333830316596068440)) (leaf 52229017165851)) (.fork (.fork (leaf 117111747322053) (leaf 105015105904783)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 139104127590573)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4489645)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 42951385169)) (leaf 140202833862815)) (.fork (.fork (leaf 130303739076653) (leaf 69823216607263)) (leaf 698225385127853240133640929290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 1158778375661147563935220793428)) (.fork (leaf 112711552868493) (leaf 633))) (.fork (.fork (leaf 4571561) (leaf 4456951)) (leaf 4473241))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4473271)) (leaf 645)) (.fork (.fork (leaf 140203907735727) (leaf 469148033815)) (leaf 110510650499207)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4522489)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1163730740281207899548793618518)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 55450203) (leaf 54155709)) (leaf 70926621139049)) (.fork (.fork (leaf 4522497) (leaf 112707257475149)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 131403384971311)) (.fork (leaf 4325725) (leaf 136904835899561))) (.fork (.fork (leaf 4424109) (leaf 133605898084451)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 140204578791547)) (leaf 140204578857083)) (.fork (.fork (leaf 141304358969569) (leaf 40134926082057)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 41743278143)) (leaf 139103053652125)) (.fork (.fork (leaf 106115691372719) (leaf 123705863954585)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 56695539)) (leaf 4440557)) (.fork (.fork (leaf 57416523) (leaf 66524279119897)) (leaf 43432789794823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 133606032564323)) (.fork (leaf 85214097530891) (leaf 58384705))) (.fork (.fork (leaf 48453926946) (leaf 1025081454921766890906921844766)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 476665144109)) (leaf 141304358985975)) (.fork (.fork (leaf 106113677861009) (leaf 625)) (leaf 4268551)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 466194883345)) (.fork (leaf 139105067245805) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 911196409186092210183895384112)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 62129722662957)) (leaf 67627146567723)) (.fork (.fork (leaf 439213826761) (leaf 134705544192197)) (leaf 127008828055651))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 131405532487823)) (.fork (leaf 4587985) (leaf 4555255))) (.fork (.fork (leaf 136901614280873) (leaf 51132727140421)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 54893079)) (leaf 54876693)) (.fork (.fork (leaf 139103322218653) (leaf 649)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4243757)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1084509830141125496230477217846)) (leaf 5218380))) (.fork (.fork (.fork (leaf 54352341) (leaf 132504104607917)) (leaf 106114751766673)) (.fork (.fork (leaf 95117218521101) (leaf 4555261)) (leaf 4210983))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 53401953)) (.fork (leaf 4210975) (leaf 99517815234611))) (.fork (.fork (leaf 4506083) (leaf 16084238292916330507)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 139104933028021)) (leaf 57645927)) (.fork (.fork (leaf 137997233119323) (leaf 673482905652448238364382052364)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 13745036271623)) (leaf 123709622493385)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 123710025179345)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 122610110881991)) (leaf 69827243532351)) (.fork (.fork (leaf 4325697) (leaf 128107668906183)) (leaf 121510062301381))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 871577492225609515379708264480)) (.fork (leaf 4432411) (leaf 30239724199943))) (.fork (.fork (leaf 17043571204103) (leaf 841863304062557166928214507588)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 69825498701903)) (leaf 53332690001951)) (.fork (.fork (leaf 136905775308983) (leaf 1109271653573455062323789299776)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 822053845287203942044074016780)) (leaf 39033266823171)) (.fork (.fork (leaf 100617059377319) (leaf 1218209169838954549289179250796)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4407775) (leaf 141303956283609)) (leaf 4588001)) (.fork (.fork (leaf 56482521) (leaf 53332555702301)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 56711925)) (.fork (leaf 53332287348809) (leaf 54843921))) (.fork (.fork (leaf 140203773452463) (leaf 121509793800333)) (leaf 110512261111943))) (.fork (.fork (.fork (leaf 154) (leaf 54319569)) (leaf 53331750395977)) (.fork (.fork (leaf 55528894341157) (leaf 43435608825863)) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 91818415939715)) (.fork (leaf 4555253) (leaf 4407779))) (.fork (.fork (leaf 67626206978075) (leaf 139103322218709)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4563499) (leaf 26941189365801)) (leaf 4588031)) (.fork (.fork (leaf 25840603750407) (leaf 97318390292525)) (leaf 56859399))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 124802288148579)) (.fork (leaf 130) (leaf 4407695))) (.fork (.fork (leaf 70926889525313) (leaf 4473305)) (leaf 653))) (.fork (.fork (.fork (leaf 4522401) (leaf 4407707)) (leaf 464718308107)) (.fork (.fork (leaf 99516339658901) (leaf 70927023808609)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 792339658304644129070137147424)) (leaf 141303956300021)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 66528037642341)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4588009) (leaf 1138976170883411369896697168012)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 70927023825015) (leaf 53331750412305)) (leaf 1010224360840251973481186525208))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 128108608643239)) (.fork (leaf 99517816021045) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 47832447049751) (leaf 140204578824415)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 467537224469) (leaf 29140078338053)) (leaf 4506061)) (.fork (.fork (leaf 48051224604) (leaf 128107668906181)) (leaf 822053845287149898848545570828)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70925010083873)) (leaf 4538783)) (.fork (.fork (leaf 123709085573265) (leaf 56154801)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 475188568873)) (leaf 58006419)) (.fork (.fork (leaf 4456905) (leaf 53332287234073)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4407751)) (.fork (leaf 1223161534459014884902752075886) (leaf 657))) (.fork (.fork (leaf 4587973) (leaf 4473337)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 128108474425541)) (leaf 44535388905541)) (.fork (.fork (leaf 56187573) (leaf 34636696870927)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 53188935)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 113811198697607) (leaf 1267728283084220674327277469824)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 54712833)) (leaf 4407743)) (.fork (.fork (leaf 123709622509721) (leaf 138005287166179)) (leaf 140202699579551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 141303956185305)) (.fork (leaf 119307280507029) (leaf 4473285))) (.fork (.fork (leaf 4424185) (leaf 140200686117023)) (leaf 4456879))) (.fork (.fork (.fork (leaf 601) (leaf 66527500509225)) (leaf 54494462076)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 130306155323469)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4424081)) (leaf 135801968320663)) (.fork (.fork (leaf 120407060602907) (leaf 131403384938543)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 679)) (leaf 45501833335)) (.fork (.fork (leaf 57613155) (leaf 121510330736797)) (leaf 172))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 62128917192721)) (.fork (leaf 4506001) (leaf 53332287348761))) (.fork (.fork (leaf 141302345490653) (leaf 47830836387863)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1247918824308831417896466317432)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4571549) (leaf 69826975031351)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440469)) (leaf 24740152582149)) (.fork (.fork (leaf 128107132035269) (leaf 140202833862863)) (leaf 4260129))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4342045)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 121509793800269) (leaf 119311441272983)) (leaf 105015240155183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4555183)) (.fork (leaf 4424129) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4342109) (leaf 43891023967)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4440499)) (leaf 569)) (.fork (.fork (leaf 44) (leaf 1242968575382764907675556167798)) (leaf 114912455598217)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 89619526868995)) (leaf 132507057627309)) (.fork (.fork (leaf 4473317) (leaf 62127843434573)) (leaf 4505997))) (.fork (.fork (.fork (leaf 57285435) (leaf 1005271996146404661023355322390)) (leaf 43432789811215)) (.fork (.fork (leaf 137997098901619) (leaf 26940249612297)) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 442032743119)) (.fork (leaf 136905372803273) (leaf 103916265447477))) (.fork (.fork (leaf 140202833862871) (leaf 124807791796355)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 432904823479)) (leaf 52822711)) (.fork (.fork (leaf 96214716899371) (leaf 990414902064898750246649167888)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 26941055115281)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 96214716899367) (leaf 4227369)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 826977195171021643198180671502) (leaf 4555259)) (leaf 130304007577645)) (.fork (.fork (leaf 132505178595533) (leaf 18144022454287)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4473289)) (.fork (leaf 11545476112387) (leaf 47380054034))) (.fork (.fork (leaf 52228882915343) (leaf 92919001391241)) (leaf 629))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 124801751228515)) (leaf 54303183)) (.fork (.fork (leaf 647) (leaf 4358445)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 39192829977)) (.fork (leaf 35738356211759) (leaf 4489665))) (.fork (.fork (leaf 22541129293831) (leaf 53332690001999)) (leaf 4571537))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 131404458745903)) (leaf 105015105675311)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 58384737)) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 56498907)) (.fork (leaf 4424105) (leaf 1105924))) (.fork (.fork (leaf 57056031) (leaf 39058595863)) (leaf 55958169))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1134023806189564056888371396682)) (leaf 132507192058031)) (.fork (.fork (leaf 51132995575877) (leaf 140204578889967)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4342033)) (leaf 54532587)) (.fork (.fork (leaf 53205321) (leaf 4522453)) (leaf 4440493))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 119310501748873)) (leaf 439079592649)) (.fork (.fork (leaf 96210556149775) (leaf 113810124972175)) (leaf 15935667331822084195))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4440517)) (.fork (leaf 1030033819615609698666218127392) (leaf 437468783299))) (.fork (.fork (leaf 95111044505613) (leaf 478275953455)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 4506095) (leaf 1183547452611514839356069363806)) (leaf 53778831)) (.fork (.fork (leaf 99515801968661) (leaf 141304224686305)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 58384765)) (leaf 4342093)) (.fork (.fork (leaf 54663675) (leaf 67627415068771)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 42145980485) (leaf 62127843434569)) (leaf 136905775440087)) (.fork (.fork (leaf 136904298930329) (leaf 12644987756547)) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 135804653068439)) (.fork (leaf 4276533) (leaf 106115288703129))) (.fork (.fork (leaf 96210421899303) (leaf 451026428647)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 124808731320451)) (leaf 4440531)) (.fork (.fork (leaf 4407767) (leaf 99509359386645)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1178595087880760525202285363292)) (leaf 35736342732817)) (.fork (.fork (leaf 42686259806) (leaf 97318390276241)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4456895)) (leaf 464315605771)) (.fork (.fork (leaf 4227417) (leaf 53762445)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 132505178579089)) (.fork (leaf 16079734143533146123) (leaf 141304224768237))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 138004750229731)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 452503003883) (leaf 141304358985967)) (leaf 127008023044231)) (.fork (.fork (leaf 575) (leaf 92919001325703)) (leaf 4506085)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4456897)) (.fork (leaf 100615985488007) (leaf 4473257))) (.fork (.fork (leaf 16480603444543774819) (leaf 4440477)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 119307817394313)) (leaf 119307280490633)) (.fork (.fork (leaf 4588017) (leaf 4440501)) (leaf 55024167))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 114912858316945)) (.fork (leaf 55530505150469) (leaf 7129))) (.fork (.fork (leaf 44964896879) (leaf 88521223397525)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 137997233119339)) (leaf 137997233119347)) (.fork (.fork (leaf 53330676293663) (leaf 30239724216359)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 51272843340)) (leaf 4424165)) (.fork (.fork (leaf 62125695672361) (leaf 5218508)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 123709622395033)) (leaf 99509896388659)) (.fork (.fork (leaf 110511187435657) (leaf 118211393151111)) (leaf 124805778268291))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 66528306044981)) (.fork (leaf 56908557) (leaf 89619258433539))) (.fork (.fork (leaf 55220799) (leaf 55974555)) (leaf 4407799))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 472235418401)) (leaf 4407731)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 445120127705)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 1267728283084220669928156954752)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 51407077454) (leaf 727958917284696616160911966214)) (leaf 671))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 66527500738633)) (leaf 62129454227497)) (.fork (.fork (leaf 114908697059465) (leaf 1010224360840251973481320742936)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 35738221977645)) (.fork (leaf 85214231748619) (leaf 473711993635))) (.fork (.fork (leaf 42682916941) (leaf 95110776004621)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 123709890863261)) (leaf 139103322218701)) (.fork (.fork (leaf 58022805) (leaf 46734412161093)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1064700371882249584611865968686)) (leaf 141304358772929)) (.fork (.fork (leaf 4334095) (leaf 46574649350)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 53926305) (leaf 72019286777859)) (leaf 141303956283625)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 99509896421429)) (leaf 471966950177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 47245819920)) (.fork (leaf 122609976533143) (leaf 137997098901595))) (.fork (.fork (leaf 17044108140551) (leaf 53332555735117)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 4407763) (leaf 1242968575345848894931856703606)) (leaf 58186665)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 454113813233)) (leaf 4309293)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 44535388872717)) (.fork (leaf 473846227747) (leaf 4506065))) (.fork (.fork (leaf 123709622493337) (leaf 52642485)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 4260137) (leaf 70926084087873)) (leaf 70926620958785)) (.fork (.fork (leaf 31339638497305) (leaf 97318389293101)) (leaf 57731139264581))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 70922862583841)) (.fork (leaf 140204713140347) (leaf 123709085573321))) (.fork (.fork (leaf 56122029) (leaf 708149458509379421723259224078)) (leaf 53942691))) (.fork (.fork (.fork (leaf 4424189) (leaf 133606166782051)) (leaf 129208120270947)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136904835915945)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58384657)) (leaf 103915460059181)) (.fork (.fork (leaf 469013799703) (leaf 118209782145159)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 56367819) (leaf 123708011454623)) (leaf 123705863954577)) (.fork (.fork (leaf 128108608643271) (leaf 124806046703747)) (leaf 123709890961617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 42414448713)) (.fork (leaf 101716972740661) (leaf 57432909))) (.fork (.fork (leaf 49796268086) (leaf 85214097530899)) (leaf 57727112241161))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 66528440148023)) (leaf 138005018599603)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4424089)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 64328208916533)) (leaf 106114751783085)) (.fork (.fork (leaf 58384665) (leaf 45099130993)) (leaf 56138415))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4465183)) (leaf 4440573)) (.fork (.fork (leaf 464449839883) (leaf 62125695688749)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 55990941)) (.fork (leaf 57039645) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 135805190037703) (leaf 58384753)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 452637237995)) (leaf 98416693764227)) (.fork (.fork (leaf 443643552467) (leaf 4522395)) (leaf 90713266429989)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 130306960662733)) (leaf 122606352326811)) (.fork (.fork (leaf 44535388905489) (leaf 107212249784323)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 132506252353741)) (leaf 46843117578)) (.fork (.fork (leaf 138004481728715) (leaf 57629541)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 82] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 103915459813421)) (.fork (leaf 136901614297269) (leaf 118207768879239))) (.fork (.fork (leaf 58384741) (leaf 123709085573325)) (leaf 4358529))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 132506789404873)) (leaf 4407703)) (.fork (.fork (leaf 34636696870935) (leaf 141303419347177)) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 95110776053773)) (leaf 35737953558581)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4522495)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141302345490641)) (leaf 443509318355)) (.fork (.fork (leaf 132503030833297) (leaf 53025075)) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 478410187567)) (.fork (leaf 57729259741193) (leaf 70926889590881))) (.fork (.fork (leaf 44535523156041) (leaf 881482221023039860632889884708)) (leaf 4571547))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 226)) (leaf 58384717)) (.fork (.fork (leaf 131403384741935) (leaf 139104664461493)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 24740957921293)) (leaf 615)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1138976170440675999679115264076)) (leaf 4456945))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 16476112489837125755)) (leaf 136904835801289)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 136905775063223)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 80823165411331)) (.fork (leaf 46734143692805) (leaf 87421711769627))) (.fork (.fork (leaf 138003407790235) (leaf 441898509007)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 673) (leaf 38521659407)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4522451) (leaf 58219437)) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1129071441200555326253214793800)) (leaf 56531679)) (.fork (.fork (leaf 42334217707533) (leaf 57990033)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 43433863553039)) (leaf 639)) (.fork (.fork (leaf 136905641238745) (leaf 4366867)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1030033819615609698666218192928)) (.fork (leaf 458812007165) (leaf 138003542139035))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4588003)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 130305886871629)) (leaf 121509793849421)) (.fork (.fork (leaf 127007083520135) (leaf 1148880900271092483464258256976)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 119311039013061)) (leaf 139100905971885)) (.fork (.fork (leaf 132506789404841) (leaf 141303956299993)) (leaf 54680061))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 135805324288227)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 62127843385361) (leaf 140203907735783)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 18144022454295)) (.fork (leaf 58399683) (leaf 29139004465157))) (.fork (.fork (leaf 4571523) (leaf 4440541)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 44533509529617)) (leaf 96217938911367)) (.fork (.fork (leaf 70925010313297) (leaf 4440571)) (leaf 831958574674898568059919368264)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4227421)) (.fork (leaf 665) (leaf 86322065875085))) (.fork (.fork (leaf 57465681) (leaf 134702859460661)) (leaf 4555235))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 467671458581)) (leaf 57088803)) (.fork (.fork (leaf 4473319) (leaf 1049843277800703140339202981928)) (leaf 114912858317003))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4571545)) (.fork (leaf 4497955) (leaf 140200551833759))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 57809787)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4505987)) (leaf 4587977)) (.fork (.fork (leaf 50601672770) (leaf 53332287348821)) (leaf 141302345441489)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 463107498759)) (leaf 4424161)) (.fork (.fork (leaf 92918464454791) (leaf 1257824460501553204927940493436)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 66524816023605)) (leaf 114912455172233)) (.fork (.fork (leaf 4588027) (leaf 141302345474265)) (leaf 62129722466349))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 70927023825007)) (.fork (leaf 53959077) (leaf 110512261243017))) (.fork (.fork (leaf 139105067229307) (leaf 127004935774343)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 43354087511)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4440475) (leaf 21442020302851)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4456873)) (leaf 68727329169461)) (.fork (.fork (leaf 4489697) (leaf 70926621089889)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1143923699357457876775989264462)) (leaf 53331750412361)) (.fork (.fork (leaf 99509359501333) (leaf 88521357615247)) (leaf 452771472107))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140204578693311)) (.fork (leaf 593) (leaf 458677773053))) (.fork (.fork (leaf 139105067245789) (leaf 990405230067978467210733617168)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4473299)) (leaf 95111849811981)) (.fork (.fork (leaf 35737416622125) (leaf 577)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 767577834835439091427274178582)) (leaf 434515632827)) (.fork (.fork (leaf 124802288099427) (leaf 22541666164743)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 29139004497941)) (leaf 120407194820635)) (.fork (.fork (leaf 4506031) (leaf 140202699514015)) (leaf 70925010329681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 114909770817679)) (.fork (leaf 70926621089897) (leaf 130304812884013))) (.fork (.fork (leaf 55530505183301) (leaf 128107668971721)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 96218744414351)) (leaf 135804250415255)) (.fork (.fork (leaf 4473267) (leaf 1178586625400023222798062420060)) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 47830433718279)) (.fork (leaf 52883652708) (leaf 4555257))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 112705378295821)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 58384681) (leaf 1208304440340565946931072008296)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 123709890896077) (leaf 117110136348821)) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54483429)) (.fork (leaf 4555201) (leaf 127005338427527))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 140203773255855)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 132506252353681)) (leaf 132505178546321)) (.fork (.fork (leaf 53008689) (leaf 85221748859011)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1119166712108022117865006071876)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 141304224751841) (leaf 70925010329693)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4587983) (leaf 99509359501349)) (leaf 53332555767885)) (.fork (.fork (leaf 631) (leaf 135804250415303)) (leaf 62128917192783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 130305886822477)) (.fork (leaf 88521223397517) (leaf 119311441666201))) (.fork (.fork (leaf 4538769) (leaf 132506789388489)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 123708011454621)) (leaf 40134925950981)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 2163392811492445440261135065858036871672676356)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 97318524526737)) (leaf 80823433846787)) (.fork (.fork (leaf 4292909) (leaf 443375084243)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 118210990497927)) (leaf 127008023060679)) (.fork (.fork (leaf 129207986053219) (leaf 1208304440598833875863278780520)) (leaf 88521357615255))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 44025258081)) (.fork (leaf 70926889525345) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 139105067032699)) (leaf 4456953))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4972590)) (leaf 40669405231)) (.fork (.fork (leaf 124805644050563) (leaf 64328745918563)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 57252663)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 58203051) (leaf 87421577420827)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 58384687)) (leaf 114912724066449)) (.fork (.fork (leaf 105015642808479) (leaf 4588033)) (leaf 106113677893785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 46732801155093)) (.fork (leaf 140204578824383) (leaf 132506252353737))) (.fork (.fork (leaf 4538779) (leaf 67627683438643)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 62127843418185)) (leaf 99517413531813)) (.fork (.fork (leaf 4587981) (leaf 4555237)) (leaf 4407803)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4587979)) (.fork (leaf 141302345244833) (leaf 4456849))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 109411541508227)) (leaf 599))) (.fork (.fork (.fork (leaf 54696447) (leaf 136905775325399)) (leaf 123710025179351)) (.fork (.fork (leaf 641) (leaf 138005018534011)) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 133)) (.fork (leaf 4555177) (leaf 54499815))) (.fork (.fork (leaf 136905372803241) (leaf 78624276406403)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 4506029) (leaf 47782756376)) (leaf 46732801122309)) (.fork (.fork (leaf 14844279480323) (leaf 15971647750865510403)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4456929)) (leaf 72019286728707)) (.fork (.fork (leaf 105014032031895) (leaf 127008828350631)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4456857) (leaf 4555249)) (leaf 4530727)) (.fork (.fork (leaf 52212482138) (leaf 140204310323383)) (leaf 681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 100615582834823)) (.fork (leaf 583) (leaf 4489631))) (.fork (.fork (leaf 4571585) (leaf 70927023743041)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4538829)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 127008828317795) (leaf 16084304263614980227)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1138976170883411369896294056012)) (leaf 57449295)) (.fork (.fork (leaf 136905775554777) (leaf 44531361898505)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4571565)) (leaf 4555181)) (.fork (.fork (leaf 120406926319643) (leaf 141304358904033)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 136904835899593)) (.fork (leaf 121506572230797) (leaf 33538661785629))) (.fork (.fork (leaf 53017886822) (leaf 1049828770395719859609753681960)) (leaf 55056939))) (.fork (.fork (.fork (leaf 4506097) (leaf 116008879808643)) (leaf 134705812644067)) (.fork (.fork (leaf 45636067449) (leaf 4407755)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53328528777233)) (leaf 132507192074449)) (.fork (.fork (leaf 444985893593) (leaf 119311307448473)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 55941783) (leaf 4309289)) (leaf 133605897429091)) (.fork (.fork (leaf 76425118900227) (leaf 123705863938201)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 58384695)) (.fork (leaf 458543538941) (leaf 135805726941411))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1188499817268455151218130681952)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 54628696190)) (leaf 136905372803303)) (.fork (.fork (leaf 4530727) (leaf 67627817787491)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 451160662759)) (leaf 635)) (.fork (.fork (leaf 56548065) (leaf 66526963769429)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 34638307647519)) (leaf 87420906365063)) (.fork (.fork (leaf 22541129293829) (leaf 4505991)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 127005875364007)) (.fork (leaf 55204413) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4489613) (leaf 1109252612881106658073752371264)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 58384719)) (leaf 128104447402121)) (.fork (.fork (leaf 57105189) (leaf 827006209981051255601953849414)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 55417431)) (leaf 4522421)) (.fork (.fork (leaf 4473321) (leaf 438945358537)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4424137)) (leaf 4325661)) (.fork (.fork (leaf 68727597867061) (leaf 43433863536647)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 141303956119745)) (.fork (leaf 48856629288) (leaf 132507057823917))) (.fork (.fork (leaf 40132468775) (leaf 95118293082253)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 460020114175) (leaf 51132995575837)) (leaf 99509627953173)) (.fork (.fork (leaf 140204578660475) (leaf 127005338443943)) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 51129237069837)) (leaf 86322065793051)) (.fork (.fork (leaf 453979579121) (leaf 140204444672215)) (leaf 54122937))) (.fork (.fork (.fork (leaf 4407727) (leaf 455858856691)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4309329) (leaf 106115557138605)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440565)) (.fork (leaf 101715094462601) (leaf 585))) (.fork (.fork (leaf 53565813) (leaf 50064736314)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 4292893) (leaf 53328528793617)) (leaf 35736342749201)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 55040553)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 950815326183454880137596502112)) (leaf 68726792233005)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 123709085556937)) (leaf 4522465))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 96211495690287)) (leaf 4522491)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 4506057)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4588013)) (.fork (leaf 96218744217647) (leaf 125909316690019))) (.fork (.fork (leaf 4440523) (leaf 53385567)) (leaf 4210999))) (.fork (.fork (.fork (leaf 58384713) (leaf 5014111)) (leaf 4407759)) (.fork (.fork (leaf 53795217) (leaf 114912724066501)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 134702322065461)) (.fork (leaf 4440461) (leaf 55531042086981))) (.fork (.fork (leaf 132503030849709) (leaf 40266702889)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4227393) (leaf 141304358969585)) (leaf 66526426865737)) (.fork (.fork (leaf 55761537) (leaf 72018481422339)) (leaf 4489627))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 140200551833775)) (.fork (leaf 58384761) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 762606125262424593148619816980)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 140203907735759)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 134706081079523) (leaf 96211495673871)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 734096635537178628)) (leaf 114912858284177)) (.fork (.fork (leaf 53330676293661) (leaf 127007486189767)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 53614971)) (leaf 4342049)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 443777786579)) (leaf 1208304440598833875863278518376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 47834057990151)) (.fork (leaf 473577759523) (leaf 66528305913909))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 7147429601283)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 4489629) (leaf 440556167885)) (leaf 29140078370853)) (.fork (.fork (leaf 64328477483107) (leaf 62126769446957)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 437737251523)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 136904835670185)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 136905775440055)) (leaf 4538785)) (.fork (.fork (leaf 4432411) (leaf 1064700371882249584611597336622)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 70926889590897)) (.fork (leaf 138003407855771) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4440533) (leaf 1148880900271092483464258715728)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 53598585) (leaf 50467438656)) (leaf 124808194449539)) (.fork (.fork (leaf 15940171481205268579) (leaf 4563499)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 84122371432583)) (leaf 114912724033613)) (.fork (.fork (leaf 70927023349823) (leaf 67626072694811)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 127008962797667)) (leaf 45631544647683)) (.fork (.fork (leaf 141303956250817) (leaf 4440525)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 137997098901611)) (.fork (leaf 132506789388457) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 450892194535) (leaf 4522393)) (leaf 39035280089091))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1124119076801887445271303995462)) (leaf 62129453998121)) (.fork (.fork (leaf 99509896388629) (leaf 53221707)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1193447346517305449837751713954)) (leaf 455456154355)) (.fork (.fork (leaf 130307497500845) (leaf 57072417)) (leaf 4424093))) (.fork (.fork (.fork (leaf 4489723) (leaf 460154348287)) (leaf 56171187)) (.fork (.fork (leaf 88521223381137) (leaf 5021876)) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 931005867666333557036501631032)) (.fork (leaf 4473315) (leaf 105015105872015))) (.fork (.fork (leaf 35738356211743) (leaf 466060649233)) (leaf 4596271))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4211027)) (leaf 48934106603603)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 131405666967751)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4440549)) (leaf 55401045)) (.fork (.fork (leaf 4210971) (leaf 66524279136309)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4407683)) (leaf 136904298930377)) (.fork (.fork (leaf 437334549187) (leaf 66528037642313)) (leaf 475322802985))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1228113899115955196763739390064)) (.fork (leaf 30238247673863) (leaf 51129505521691))) (.fork (.fork (leaf 134702591025205) (leaf 101717107974297)) (leaf 58383297))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 22541666230281)) (leaf 68725718556749)) (.fork (.fork (leaf 58384725) (leaf 53331750395921)) (leaf 4243739)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 136904298930389)) (leaf 69826572574767)) (.fork (.fork (leaf 47834058006599) (leaf 1143928535577249675704961974350)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 53689057392)) (leaf 4407783)) (.fork (.fork (leaf 123709085556881) (leaf 56302275)) (leaf 8246941245443))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 112711552966797)) (.fork (leaf 4506055) (leaf 44535120011273))) (.fork (.fork (leaf 31339772813353) (leaf 119311441764563)) (leaf 250))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4407687)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4489725) (leaf 133606435217507)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141304224751857)) (leaf 35737416605737)) (.fork (.fork (leaf 141304358985951) (leaf 4538849)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 95118829920301)) (leaf 58384685)) (.fork (.fork (leaf 114912857825423) (leaf 4465183)) (leaf 40133315338245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4358465)) (.fork (leaf 70927023611969) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 141303419314385)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 125906229502117)) (leaf 105015105904807)) (.fork (.fork (leaf 136905641205941) (leaf 42334217674757)) (leaf 119311307415701)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 121506840682651)) (.fork (leaf 1059748007188411278803332268172) (leaf 140204577906811))) (.fork (.fork (leaf 107211712913411) (leaf 35736342749209)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 119311039013063)) (leaf 128106595147973)) (.fork (.fork (leaf 128106594902153) (leaf 125908377215173)) (leaf 48185458718))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1188499817268455153417690808416)) (.fork (leaf 95111849844781) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 18143082831881) (leaf 4506059)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 114909770817673)) (leaf 114909770817677)) (.fork (.fork (leaf 53332689936415) (leaf 4538775)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 95119232573485)) (leaf 138004481663099)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 43431850270727)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 13745036271621)) (leaf 40134925950983)) (.fork (.fork (leaf 118208171548823) (leaf 4268551)) (leaf 96217938927759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 110512261177481)) (.fork (leaf 4522457) (leaf 141303419248833))) (.fork (.fork (leaf 55531042021381) (leaf 119311441666247)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 827006209981051255601953849358)) (leaf 123705863938193)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 461630923525)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1228113899115955198964373520496)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 130303739125805) (leaf 35738356146207)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 96210421899279)) (leaf 4587989)) (.fork (.fork (leaf 29138736029701) (leaf 86322064891931)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 106115288703145)) (.fork (leaf 105015105871919) (leaf 53975463))) (.fork (.fork (leaf 55614063) (leaf 26)) (leaf 1148876064014398190837610709072))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 134702322327605)) (leaf 55253571)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 56875785)) (leaf 122609573945543)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4334095)) (leaf 468879565591)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4243741)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 43756789853) (leaf 137997233135739)) (leaf 4260161)) (.fork (.fork (leaf 4538777) (leaf 22541666164741)) (leaf 69827109511255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 141304224768245)) (.fork (leaf 655) (leaf 455321920243))) (.fork (.fork (leaf 122) (leaf 53331750363153)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 52828443) (leaf 55810695)) (leaf 457066963705)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 105014032031887)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 139105066262651)) (leaf 437603017411)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4260143)) (leaf 4489727))) (.fork (.fork (.fork (leaf 4588005) (leaf 96216999387271)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53332555767837) (leaf 35736342732825)) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 37933755179011)) (.fork (leaf 101716973494325) (leaf 85218258296859))) (.fork (.fork (leaf 4588021) (leaf 55531042054213)) (leaf 56892171))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4243797)) (leaf 98)) (.fork (.fork (leaf 66526426865689) (leaf 123708011454617)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4555189)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 461496689413) (leaf 4489713)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4489709)) (leaf 16480616639220310139)) (.fork (.fork (leaf 4407711) (leaf 643)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 17 7 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 18143888236557)) (.fork (leaf 133605897822307) (leaf 56515293))) (.fork (.fork (leaf 112706183635021) (leaf 1238016210762704572061983604852)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 99513654517813)) (leaf 4497955)) (.fork (.fork (leaf 70926889607261) (leaf 4366867)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 62129856700463)) (leaf 80814775779332)) (.fork (.fork (leaf 623) (leaf 76424849481731)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1084492905179650891422031331382)) (leaf 35737953542169)) (.fork (.fork (leaf 58384693) (leaf 46173003905)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57826173)) (.fork (leaf 101716973658265) (leaf 109410601984131))) (.fork (.fork (leaf 4424177) (leaf 85222151577731)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 4424173) (leaf 911196409186092210184164016176)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 66527500738601) (leaf 137996964618331)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1010224359954776731096469012504)) (leaf 5014110)) (.fork (.fork (leaf 4473239) (leaf 58384671)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 100615985504407)) (leaf 51944013910)) (.fork (.fork (leaf 4473335) (leaf 120406926254107)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38bc1354ecf8f1e3b146de8c250bda0b1404c4ecd858e01c2765cb971d8d3b263d38ec7920e13fa762cec51996334c1948db518093b163c78db31b760ca46668c049d873a147458ec18a32356c48d4d5d9aba358c75fc5191d06246a75ecebd1d0a357c28c4ebd9a6a0e0275dcb3d1d7331542014eb790961bda75ac8630ced3ace20586769d6328a433b4eaf8c7a19da756c1df0ced3aae5a286769d531d5433b4ea785ee19da752c9150ced3a8e28886769d431b1c33b4e9f84c619da74ec4910ced3a6e02486769d33305433b4e97903e19da74ac2b10ced3a4e33b84cf043d3a4633b8b8b043d3a3e33b833b043d3a3633b8961043d3a2e33b8561043d3a2633b8a73043d3a1e33b867b043d3a1633b8223043d3a0e33b844d043d3a0633b852d12b939fe33b80e312b939f633b8be912b939ee33b87f112b939e637887989cef0a5c3cc4e7591821e62739c4b90f3139c603387989cdf30ec3cc4e6d92ba210433b4e6b92ba0fb433b4e6992ba285433b4e6792ba187c33b4e6595962572731c26d12b93986027895c9cbf306c4ae4e5d9052257272dc3cd12b939664fe895c9caf18044ae4e5597222572729c79f12b939461a3895c9c9f25a44ae4e4d8ad62572725c11112b9392644b895c9c8f257421f855e9c8b2574530855e9c872574333855e9c8325745bb855e9c7f25743c8855e9c7b2574195855e9c7725744a6855e9c7325742a6855e9c6f257407d855e9c6b2574603855e9c672574408855e9c6325741d9855e9c5f25744f3855e9c5b19dc11e81089c5719dc23381089c5319dc00c81089c4f19dc63e81089c4b25744b284489c4725742b384489c43257408784489c3f257453c84489c3b2eec3cc4e1b873a1e6270cc9d10f31385e2e887989c2b05c43cc4e1395ca1e62708c6e30f31383e14387989c1b22cc3cc4e0b895a1e62704c05d0f31381e24787989c0b1e6402383389c071e6460983389c031e6440e83389bff1e641e083389bfb1e644fb83389bf71e642fc83389bf31e640ca83389bef1e6438483389beb1e6415783389be71e6446783389be31e6426683389bdf1e6403e83389bdb1e645c483389bd71124060895c9bd311245e6895c9bcf11243ea895c9bcb11241b9895c9bc7184c0844de1836e04226efcb1f0211377639581089bb70b2c0844dd989da04226ebc09f021137565d181089ba71ecc0844dd188d604226e7c0230211373664181089b97223c0844dc9886604226e3ca55021137162a381089b8704245ff8a6e9b8304241d58a6e9b7f04242f18a6e9b7b04245798a6e9b7704243798a6e9b73042414c8a6e9b6f042425d8a6e9b6b04240348a6e9b67042461e8a6e9b6304244b584489b5f04242b684489b5b042408984489b57042453f84489b5321dc3cc4da788421e626d2ca3b0f31368e224864b0211368622481f30211367e2248b530211367622487690211366e08e84489b332a2c2244d978d1e11226cac01b0891364e63f84489b2322242244d8f949611226c6c44902f200026c5c44915da00026c4c4490dd200026c3c449051e00026c2c449117200026c1c449096600026c0c44900c600026bfc449186a00026bec449107a00026bdc44907d600026bcc5b1043d35de411821e9aeb0f2410f4d738106087a6b8c33f043d35be10f8c8f0ced35b610f889f0ced35ae10f86710ced35a610f8b7f0ced359e10f83310ced359610f89550ced358e10f85550ced358610f8c0d0ced357e10f88170ced357610f83b90ced356e10f89ef0ced356610f8a0b0abd355e10f860f0abd355610f81b30abd354e10f8b1b0abd354627d83389a9f02b419c4d4d8f860ce26a5c991067135262af8591043d351e2af8135043d35162af8aa5043d350e2af86a7043d35065b9855e9a7f1e342af4d3d864e157a69dc55f0bd6257269cc55f030a257269bc55f0dea257269ac55f10922572699c55f05c62572698c55f120a2572697c21f02e629ba696c21f15ce29ba695c21f0dca29ba694c21f051229ba693cc6b067134960df83389a472c9c19c4d218e660ce268fc2d50671347647c83389a3713dc19c4d19975a0ce268bc7bf067134561b183389a27262419c4d11867201fc3cc4d0f86722e343cc4d0d8f360ce2685c3390ac61e62684c33914ea1e62683c3390cfa1e62682c339044a1e62681c339089e1e62680c33900121e6267fc339113a1e6267ec3390cda1e6267dc33902021e6267cc527067133de32c8a6e99eb08145374cf396d229ba678c78114dd33be18e8a6e99db15045374ceb81e629ba674cbf914dd339e4018a6e99cb22ec5374ce3986e29ba670c83f14dd337e53780ab021133765378baf0211336e3e08a6e99b329bc098810899af29bc352810899ab29bc23a810899a729bc016810899a329bc62f8108999f29bc2088108999b29bc5168108999729bc3208108999329bc2f38000998f0ce41e88798998b068c19c4cc3961e0ce2660c719067132fe15e8338997b237419c4cbb89b20ce265cc001069629ba65bc617000132d65918000996713c40004cb181460002657cba5000132b63db80009957217c0004ca9880a0002653ca27000132960008abf0891328e00086c30891328600089f50891327e0008b010891327600087070891326e00084cb08913266000807b0891325e0008b870891) (q (ReplayFast.packedGroup 6 0x40e63c5903788b2172c0055035866a1e2c819cc9508863212818ca8f1ece0dea781cd8b1b0e30146508cd31dd217b478184e31d8a2c5c43c902b106140be81484d7205b014446d8497068636046c38d8d1dea08441628f0f0b3a242462586fd01fe2dec08a8a7a9e0f332c666878f180a21e4783502b97ca1b5a814d0250a0a214c1528c090f2a1a1c53d50278282108c77389270c9a21e436b859d0f1e08446698d7f180a3bd4776cc250589409635d9025156607d477650259e1e084416290239afe361477a4edd9dba408c4ae82950abd408e81186770bbe087a811c55f0f8a087a76ecedd2046157c1b3821ea04719dc4ee821e9dbb2574376855ea02f405c76e8ebd0a620a0c80b901d2022408276ecd351ad63b72810c26f01a628d45548901187e27845b78d311abe35ac1e58e890a321d442d48c7517da12ac76d865f101212f439f859710da247c0ac83431c6a38f480fc49304d62c84094501d9aca35ac48d8e8f07953af643f85a91a6a359478e8375091a3af41c087511d16406280dc51907023ae41ba848ca033404448d501784de034c51a8aa9120230fc600865f1a623b4c21a8549097a1cfc2cb886d123e05641a18e351c7a3c3280ac5a90ea21462809cccd199636fc6e08dc30f1e301477a8a7b058a309436b8be510f205041b689090422312c6c686fd068603fc3658b7b11b60452808cc5510b93ae675c81da9d773aec061500f947a3bb2773c0dd1dcd3bae56d8eeaa01b212c5994ec785ca3b1a805c0b9177d40263e5836aa00f26642cc5005827a2ab2801c6b504a94006241803c9fff31a44394ffd883e28e27fdc64903dd3fe65a887649fef0c144914ff58a4203627f9cbdf0fc93fc61c589c09fdf16f40af4fed8936014a7f5cc2110593fa61e98a009fcf18140d24fe596221c6a7f1c2bf11c13f8626e80929fbf04645434fdd8d1608ea7edc463002d3f6663d88849faf10ac5224fd596c61de27e9c31512793f4629c80ec9f9f19447654fcd83f63b2a7e5cb5d1d953f263b88eca9f8f0c3c7654fc592623b2a7e1c84b0e253f0642588d29f7f212c2694fbd9d9613f43cc4fbb9d9602dc3cc4e1d9c3a3b2a7dcc6b11d953ede1288eca9f6b11fc7654fb380723b2a7d8cc651d953ebe4378eca9f5b10747654fab946e3b2a7d4c6471d953e9e0f68eca9f4b0d347654fa39d9625bc7644fa19d96045c7644f9f9d962a0c7644f9d9d961a247644f9b9d9608dc7644f999d96117c7644f979d9600547644f959d9631e47644f939d9622047644f919d9610a47644f8f9d96194c7644f8d9d96243c3cc4f8b9d96142c3cc4f899096022a7c3cb931d953e163d08eca9f070d247654f81909631b27bfc84b0bb211227bec8ad1d913dee2518ec89ef3309c7644f77906a3b227bac3db1d913dce764803f0671349e6938ec89ee33b2443a83389edf2f847644f6d8fce3b227b5c38d1d913da64e18ec89ecf16fc7644f6582c23b227b1cad71d913d863698ec89ebf09dc7644f5d893a3b227adcecb110e3b227accecb085a3b227abca471d913d5676486551d953d4e76482011d953d467648b651d953d3e764877b1d953d3676483171d953d2e764893f1d953d26765853b1d913d1e76480ef1d953d167648bf51d953d0e76487fd1d953d0676483a31d953cfe76489d31d953cf676485d51d953cee7648c311d953ce6764876d06713cde764830906713cd67648929067133e667c8ec89e673b241928eca9e63152c7644f2f81f23b22796cc031d913cae4058ec89e530ebc7644f2793c63b22792c7df0c8a1ab448082df1552067451a8aeb0a3e021a791cedf02cd3c8624f81670a4a108c1b682109e3f37946f48e069e3b3ae462a82f310ba076c6af8d651d7d3c6e7658a0508fe298c3e48f1980223c5e22186209e2b26347648d271a463b32781c4231b16361c6c08efd124e301436b8ca11dd220c478185ec9e272c447658ec91a4e35246a18e1d0e36083c5b8886f1a1e385c21d880d19f232f46864f1198d219241c588731a8e350c4278a1b03de27041c988d5198a0b22787ceed1dce193451e8be501ba1b5c6128ec49e1b124c771826a9e132a5c590826a9e173b9c66c8cd719a23c2c66b8cd11dfa0ca46d98db71e121e3a785cc051b6a36ec194878f10f20372784cef510f20b14783cbe51e0b1b5c6124f03962e138a780ccb1054d3bfe76486a908f210ec0668d1303ee1f9c1534efd9dce108c06e892710f21b5c3c78c251b7a3bee1628ef49df325fc4db4ef796c61de41964ef5973a3bd464b8c9915ea17b404c85789deb3adc546811f12f2026457a8c9d0bd93bce7768ee71de219345f286d7147a03747628c25058a026477985ed199636dc1944ef38fd619345f286d701ba28f47674ef19dce3bb451e864d01ba333c66a8eef865236cc3c74eed8fd63b9e13d8eeb940e0b145ce8ee91dd6326464e8ee69dd73bac1a988e9140e0f5c1628c050132360c2f64eeb823e15e45468eb7192e2bd46bd8d7d0bda30143d683d711d13ba664d8c9f1dcf311475b8af51dcb25e45464ee38c2a260a770c2a112cd3b7e29284230282242462586fd01fe2dec08a8a7a9db314946df8db91db13b761c08e9107953b6e54b872d1642260c7684ed998de010c3b58ed78f1e332c1944ed589c617b2769c1b90b061ed430a8ed18926) (ReplayFast.packedGroup 6 0x350c56a88d511e21ca476385d31fe225cc0268d150a5e259c77b8faf207143964e7880ca1a30ad486f90d1009a0aa40b1879320f2268a871ce7921c23ef481787df0c8a1ab416f8901155228d428f8d5f1a92351c6a18a0507aa10ec0438cf90a1234343088d1b1a3e2dd44b390a7136e067444a81bd1f9a1ea45fb85ad158543866a48d431a1e384c6868cf90875437e14085cd1296437686b804ca1b72d9c11950d99b4e0edc8639067a0ce2de286bcf27198a349c66e8bf101360a4286acd471a8623c42b482c8a1a735246a18cf91a263432868c7cf198a349c66e8d471a862fc41648ff10d7e1d2c15a89b70f0a167c28383a711321e4c7ed828105223c9c4a54ddf8b9a0edc86390670659433e6d38d2719ba3ef481787df0c8a1ab416f89010276351c6a290cf17ee322c44a8ddf05223c9c4a5828114c63bdc5e28ff1217d377e7ed82c70136298c4b3894b1bbe3ec452d50cf9b4e349c66e8fbd04ce43348658290a19b3ccc797819d1f9a1ea42fe50cb8f9e3f6c163809b14c6252c119906b214d432602682c70136429c4a550c79b4e39e42ba83b7139143167898966a1833d1c7a88ffb19c62fc449d804d033a3f3486050c38f9e38346628d471a861ca416483451ff6338c5f8819d009a3f342e690830f26322c5fb82672183305c7fc828d06f6252a85fc30d056942f65618657018942ee6d38ffb17e201342e683b7065a419c4e450b9866a1aa404350b7995a2cc285ac163134542be2218c94a167349c6678ccd14da17dc7de8d491a861b4446a8ec71cf225cc85986d11d8e25cc73c8e231c3e29b47de90af0da23b1c4b98e791a4e33746678ccd1c46388470f85f70e0a23346a48d43197a345c6868cf91e6a3ce47a88f4708760a7c70486cd213e428484e8bf717ce17247fd8575052223ac02650af901a0a046d38e0d0f9e42bc3688ec71c1a369c4b98d451a8622540058bf706362f9c22c8add14c63fc42f98815140a428a857d0a71a2a42ac85750b3929642cc65e8d171a1a3cd4458829ea1671b447638973101a1f3c8598d151a32259c4db816d102a42c2859c80d0f9e38346d38e231c3e42cc0b6896721562b745f38bf719163f4410a50b38da23b1c40687cf1c1a369c4b98d451a8642c47f883b70be62054855804d010e26dc4b381230afe073c8058aa32002145c78980cd087622546428fb31f162fdc29f86c5192a381c3a98674a16338346d38e231c3e42be5bc906715b942b64d68be6a15735146a18ff1076e205402689b72153263409150a792ce3ec4852c1cf14b5428e04389b70876346428b857ea14332f47ea8d2719ba304438288cd1fb61b7c57082911662259c026830300e1427e65e8fd51fe22cc437088eb010e2bec026509d9f6a32f47ea88a3112a0ea484d8b311fe23f4463b8335010e1aa414989b713aa2164026509b9f7a139447589670f16186c0265093a126415a84cc2b50b72425e1a7892ea12b3ef46af8d451a8626dc692812320162a8c56190939f8a0332848cfd51a8e35144f68a1d136e0ad469285b9125e33b4598508f9f063ef47f88b3705da07540268087136e2fac4ea8b25211542360b585cb0df5422e1218a9517ee232c313508995aa3b1c4b9815b1a2e3354669855d13e623346a48d471a8a350c3948b31195633ac14f8cb1048d421e0ce8fcd0bf9420e81787df0c8a04ec5548a350a3e351c6a281030552420a842ce0d205e1f7c322813b155228d428f8d471a8a0cb45bc83d50176420e04382b521032c24186507d9c1a3fc41968b7907aa02ec043825d056941fe66a8cd31c46388470f902f0fbe191409d8aa9083628d428f8d471a863fec1a8809509c2372c6e8804d033a2b5446a8ec712e641d414f907f197e20347068d09036a3fc428486bf0e96021c15a89b707aa41f283fcaa9205e1f7c20d88d50c8a04ec51a851f1a8e350c47882c916ea3fc459b86bf0e96021c40682b5136e0f54706907c9a133424682902f0fbe191409d8aa9146a147c6a28d4316ea223404383d520963bdc008853f100a22f48008eff0afe26da83ec0bb0f0a3bdc83dc59f20f3226483bc4710a0d41d66a38d4320e7003466188f0a0e32abc37c506f9c1a3f9407282431f323e84836ca5b0c72381a81cc61b207141ae5b38452a0d3388c70f8e790be6418c4e4506797ce41964d68c8aa0c70c2c77b90618cae1a1282fcfd51f7a10f400680870da2235482d85f31d8e39e45f38529125625cc5fb831b16ce322c2c085ab16f2090c2038fa11c0d41764e7880ca0b7388c70f88d51cf209f282ccd151a4625cc4db8ec71ce22b5440a89c8a0af3ef4805898d158639c44db50559a92350c6638da91b4a343456a880d1a2e414e4b98ec6a0a30ea4827c9ad04cd41367128e1f1f7a06747c380951042090c3648443024d412e7f884c7056a0d3c824cd471a8a3fbc3f0892ea08f385c6d28fbd1a8e351402683510c364104313884f1fe2040c1548ffd010e0ad45848b5aa08b3fc41549043925e0ad2820c8cb15ee2fdc5b38a9508a6090c7cc878aa07f0a4c196903d900a40ee2218010a06b252c1068fbd1ff240c44b390351fb60484348804d101a186c6d28e171fa205bc57180870876040c7d79039065940d67fc8fbd06f63d647b78f6b1fa222c40b780cd0876203404385dd0e623e2c70880e52069))) (q (ReplayFast.packedGroup 6 0x240481787df1552106c51a851f01a635246a18f0f0b3a242459a8c4b0dfa03fc5bd811511b62c3436583431b02361c6c58e1f1c46389477a8f03093e30940d686d70b8a2f94493887921ca33346678d271e0e42cc66290c3199e33347de8901205e2aa451a851f1e72343c68e8d251a4210ec4db89671f1606f40e78faf0cc6321429f8c9521423e2c7e886e12171428614f8fd10fee42e279ccfd5198a349c6678ccd1c46388470f8d870aba17dc4668d491a8e350c6868cf91e6a10ec14f8f391cf239c456a89b71d8e07544b982c90d9a338c5984f399a4e33146a185f71a9234347a38f511e7233e438288cd120240bc3ef864502762aa451a851f21423f546628d2719ba357c84e8e091f7a3f6c3d784e511d6252c4b390a7009a3ed421c8895190a114c2ba861b074e2fdc29f8b670a0e16b43108af715863e8c85e8fd3159e0ad450e90b4a17b427c1fa8fd11bba0b7284ec291047e42da850cad51d8e38244b986cd1faa33146938cdd18221c144668fbd12022aa451a851f1fa222c4370894b21423ed484e8bf7090e1b147c08e070ea629ac64a853f190a0a8c84d90a705222cc47f280711ff62fc449d8ff1201601347928626a18720348618fd3217a349c66290e121be33747de902f0fbe191435682df1b4e43640268bf121ae252c8718a6319162fdc13390cd21960a4285ecad51d8e25cc1e28d0d1e6a32b414f50c38bee24045548a35205e147c3ef841b21661c14536895b0aba27cc156880d198a333c6668e251c46388470f902f0fbe191435682df12023f448618fd1198a349c7de8d5f1a92351c6a18f351e5a32ac6868d0f217a33146938cdd1f7a351c6a18e791b4e42ec14886111fb63fc41968c8b08b22fdc18d8be70016272474d8575009a0b1c04d896712963ec43c550bd95aa23c43948ec71ff62fc449d8ff112e601340ce8d151a321f3c2e68fcd12ce26dc3c9861b1ce242f434250c3853e32c46578cb3218639e46d38e0d2176433c6ef804ca18720346628d2719ba40bc3ef864502762aa451a851f1a9235146a18ad51d8e25cc3e790c3101a1f3c70689731a8e351468a8d1912ce26dc0b681cf037a3c4c005831b08b21e4c7f886ff217d430e68682471ea23d1c86190c11fb617341488bf1009943067f88d27198a350c6a48d0d19f210ec7f18f51101a383466e8d471a8a1e4c645801108b22fdc29f831b04ce201400590c1052223c42b48087117a40043548ef92016213486250e594da256c2ae8c110bee064c4668fbd205e1f7c32286ad05be240409d8aa9083628d428f8d5f065236cc3c790e51f0641fc8468da920b639e46d48f8319aa334c7118e1f1f7a351c6a28d43209a36a47c18cd519a63ef46a48d431faa32fc847907d1cf2388c70f8d471a8a16044c0831b16ce14a45e889c92122013484a83f9213141f61218fdb0fe6259c7b88d211a1a2cc479a8271053d413640683970486160418d852913923fc41db85f310aa013404382b5069e2d6c82482b7053e17fc66186650c22174c0ce81c12099416e368905b1d8e14a44b9831b0b021f6c1218fdb0fe60e5c5f58967101a01347b88d21155e1be42608f6921254236480902f0fbe191435682df032615744ad8a6d20fe04ec554841b146a147c46a908d15aa3b1c4b98aa9205e1f7c20d88d520fe3e0c66a8cd31c4a388470f8fbd0c8a04ec51a851f198e330c65f829f101a0e241cb8243152a049c5fb853f19161b2483e9085210601348438ad51d8e38346638973155240bc3ef841b11aa351c6a185d31a1206d2846d08d12022aa481787df083623547c18e251c3e3ef432286ad05be04ec51a851f1a8e350c7ea8da5072e090c54a812717ee14fc64586c920fa1ca41648345210d423640690891fe22cdc17681d5028a013404389b7056a27547388e0f164a1e145f58c29211a189a872ccd519a6256c2ae8c110bee0ab46a38d43129643944a58e251c3e3ef48398f331e9a3d24795819d012a3f342fe86c90a7e049c06f837720623d447a69054a063090c7118e1f1abe3f6c81880e50a5e259c026905720b201c2818c8b1101941ce4a5820d206a41cc8188fd1002622c45718087101a10ec6d28e131a1638947108e1f1b8e372c297804d0256412c0ce829320a22082685d04d1a16388470f8fd102de021c081903e9a1704ac026507392ce41cc07288b1101941ce8398e211c3e3f546d28e17208e05bc043904b1fa240fa839c8b11019439614f90e51ff60254270819d20e62352872cf350aba30442fb8fbd21ca389470f8ff51f0e3f342fe86c90a7e049c6858f7112ce417c6d289cf1019417e7de824301ca273c4064d0b9fea3e1c7128e1f1f9a17f4364853f01be049c79a8fbd1a92350c82a824320b6330c6868e231c3e342c072905912cd342e4e7880ca1cb0674872855d1f7a351c6a18d0b1ee2259c82f8da5139e203282fd05d01ca385c82f8fd117de03a421d80871f5e418c83488f10e52174c7f8804d20723bda831c8d520b617cc83150e5a0aa43946828cc319761b4446a905b101a3b1c73c8be70a5224ac4b98bf706362d9c44a85810b5641bc4b38a8f1ece41c2872cf3520aa35246a18d0d21ca343c7118e211c3e3f445f78cab01d210ec04390e71cf217cc83489c901ca2f9c4b38bf71a460ea44db86a91179439e6878fbd1a8e) (q (ReplayFast.packedGroup 6 0x3cd47de8d491a86349c6608d0d21a6346488b511d8652369488c911b0f16402c0de8ddf1df226dc21d900102460b0c19a8ff10896436c196511b9f5e3ec421d8bef129544667f28fbd1a32344c88bc43b136e3ebc0de878aa22b05b40728ed6a147369c70b8d7d1af635146a182330416442c5bc8a631fe217cc40a82c32145444e7de90a70f1e3714665909ca2233e340748bef010e10ec3ce80330111443e7c68fe70cca02240438033146610ec68f89b6a21b369c70b8d7d1af608cc105910b1fa2298a885c16d01ca3712884cad50436441e6d38815220b112c86d8214a207259c7b88ef3023e2a3475b8f350c9a3b9c8078c110bee3ef46af8d491a8634346608cc306521b4446a8db309c23b1c3c78973155e440c2d687db17a22fdc18d8b67191622540a589812199440e561900b09820a841aa8f69009a0b4c06651019a42343287fcbf7112a1e2a87ed0af15bd43ee7c68fd107361fdc21d80871c223ebc019879d066a022445189ad11ad42de6908fd5199e139485b88c6a1f332fc68b8fd50aba17dc4668d491a8e350c164872921f21e3c6d98329199e349c671903ea1f3345c7ea89f3119a35246a28cd502b62cc46758cab21ea091a87bcf1f0d8a052c5fb831b112a1f6c87450f59962231a879c0d721e311c422250ef8c36073c4e68f1307ea43b6229818915ed43ae54a89ad112943a62ba8e791f7a3f9430d893321cf1e2c834cf9b1585418e8028b250f0a30a282fcec712e6345c6bf8d851dea0b146c481671d8a2c5c76a8c05184a1b5c5f288790846249c2e28c1113e617dc4668fbd2096235473c905f1fe22f2442c8a1f056a26dc0438e0f0f0a418c6f38de50bee349c65e90d308761aa402d8adf0a7e3f4464a821aa0c70ca46d48f1f0d8a2fdc36e8c2900b606f43548967197210ea82fc9731a2e3f546a48d4320be25cc68b8fd51bce37946d98da90f1e33540ad897b16623f4465388c711620a144a5843b1c123ed48288f1ea0bf0ca46678d27197a23ac81fcd0d16623cd465688c6a0a329ac36289ad1145412e76389731a2e3f542ae88cd1a8e350c13a8b37197e0b245f883291b661e3c0ad8d0b92f62cc282ccf83072e4282818cfb514d541ce6f38de51eb23da433a824b019934264b38d151dd1421e4b38b9f1295421681787df0c8a1ab4059806b187e240409d8d471a8a3ff436a81630bfe0ad44138bdb01c141f62e687cf1c1a3ef47418b791132322c22c83a717ee0c6c0dd82410d8a1bec78f8ea11d3239c41fa8de91bce351469c8de302c611a43975083a05e1f7c322813b1fe20aa48418bdb056941367de8e791b4e0edc78f8b7920ca1b1282dcddf087542366a38d431cf239c446a89b7198a2fc43a582c8a0ff15746a38d431986003439490459fe23f4477b4ee994f62aa451a80d31b1a0d0c36588db022a2dec07f86fd189624240a084231afe361477a82c51b123b7c0b38ec5162e3b546028c250dae249c1949029057640bc3ef841b12ce32e46d28db3204a29ec5548a3501a636341a186cb11b604545bd80ff0dfa312c175843b20520aec4b38f711212050476f8fbd205e1f7c322813b0836357c6a38d450dae17145f288790f1e2abc7748e791d423a6473888d5136e4304026852f208a14bc66a8cd31b4a3dc46a48d431e8e3da47b38d0d019a252c66183a51f06231c84583891fe2420a822c2a10df204bc6748a8f19da03344a583a51f0641148454ee99b4a3dc46f38de51f7a3c7c362814b17ee0c6c45185810fb63ba46d28f711f7a14bc1a882431f463e0c561894b20163d9c54788c89dd301341aa86f909823d647b4898d0cea033412589b69dab328476a8ee8a1833dc41aa898d098132e67b881671d8a2c5c2118d7f1b0a3bd41628d891f7a35246a28f6521a632e466385ed09c63ba46028c250dae17145f2892710f20ca46d9878f155e0a8437c8fdb19d222a45478247009a252c0fb83511f06231c1218cc30b02235418d8e7902963c7a762c4231062127c36b8be5124e21e47624ddf9a8a350c80581bd0e623be44db80cb0199433e7f28e0d214b05b485250bb9c1a25cc53d8a3501a636341a186cb11b604545bd80ff0dfa312c4848141204a0bac81482bb1b1236147de8d151a32344c4b389b7087606f47d7906f2176379c6f28c850a7e32547e88a6aa1771e2c0b6907181ca409c194506fa05228d40698d8d06861b2c15d89671f5e35fc6c28ef5058a379c6f28d891e0e05b43c58c850a7e32547e88a6aa1971d3c53550cd9cf23bcc2bc811f151a3adc64b8af50c9a3b9c5368fbd065236a427090cd201e193477383291b661e3c779811f151a3adc79a8be51dd630442fb8d491a86432c7ed906f072e259c4a58f711ece345483850cb901a32ec68b8d0d1ee23ce43f98966a19b42847c190cd1faa3ce2866c80d1c1a267c8378b7912ce345485550d9902a085285acda5205e24045548a350a3e42f47e880e917de021c21d85f31c263bda85eccc31a8e350c706899f16f2298c7f885c321661ca284ecda51f7a3e0c1cb90a104863fec04a9075033942e656a8ec6a12b186c0de804d166e4252850cfbd1b5213841214f399de6047c5468eb70c9a2f94775905da0ba252a861cd811b0e3bd2859c665010d439638b8a7b12da19ac2a8818b00e61d1c1b684230a4a059c2ae85f70e0a) (ReplayFast.packedGroup 6 0xb146c4816714f604545bd80ff0dfa312c48481411d8a2c5c76a8c05184a171481282eb20520aec6f38de514da256c2ae8c110bee1c1481787df0c8a1ab416f841b0a3e35246a189731c1a42ec7748ccf1a4e3c1c3e790871b1235fc6c28ef5058a29ec51a80d31b1a0d0c36588db022a2dec07f86fd189624240a08f070f9e383476f81671d8a2c5c76a8c05184a171481282eb0a0a214c1528c09042e40a415d8deb1bce3ef481787df083642348378da71e3e098436283a717ee035c64588951bbe3f940b681cf219e2dc47d7905a9bbf369c6938967058e42ac5bc8dd31bae0a044a58f670df201c4242858d045a09cc0668bdd137d41be81787df0836349c66e8a7b146a034c6c683430d96236c08a8b7b01fe1bf4625890902824094175902905763ef46a48d471a8623546628bf11a1a434c1648f5108761d2c14889b7058e41bc0de8966a10f01342e6904d11aa331468690d31e6a3d447a3843b118e420c83e8e05210a421c7fd8ce31bbe402c30d807112cd377e4808aa9205e1f7c20d88d5198a3ef432286ad05be28d428f8d5f07ea232c37d8bf7063616b422c8ac30f263f34417819d010e24ec86a5087998a349c66e855d0e0a43541488087105e1e4c008853f192a29ac7d78fb5210d3ba655482ad217638344b98a7b146a034c6c683430d96236c08a8b7b01fe1bf46258909028235fc6c28ef5058a362476f81671d8a2c5c76a8c05184a1b5c5f288790846249c2e2902505d6141442982a51812085c81482bb14da256c60889f30bee064c7de902f0fbe191409d841b0a3e35146a183291b6636943c78cd51dd2377c44a8c8500162fdc29f831b152a1b1453484591e3e39e446a90a51fca33546d2895b055a3ef47ff852f06a2090c7998f871f06067483f88c7206a411a852c0e51d423a647388e9d009a090c4db874b1e663e647c38f83024615fc0ce8aa3200241fc0668105206a231a6efcd891b0a3ef46ef8fe51c1a36246c28fbd1f5e42947d78fdf1fca379c6f28fbd1a8a350c6d280e50f16402c74c81bd1df23c7c8008ac1215e19d2852c329214a409a6efc43b1bbe41c47d98fa7019a08b45aa8f5919f238346c48d851f7a0a9c80080cb12323f444db80871ce2154c1ee827f0dba272c1d38bf716ce252436282331e3e36946e287cf02da1e4a838cfe51c1a433c838878aa19b084487290cd1c6a0d0c36588db057604545bd80ff0dfa312c48482eb0b3a19347788ef3201e2f94773811f0af23bac5468eb7192e2bd46bd85ed0f5a1c8c84e8ef3023e2a3475b8f350bee35246a18cbb21ba3bcc08f8a8d1d6e32ec7ea8f350c9a3b9c8078fcb1cea17dc7de8d5f1a92350c7f290ff1de6047c5468eb71f9639d469890faa1ff2b5446a8ec7209625cc0268d171c16186c6868d2706520d444998ac31e7216b47d890fea1bb259c7b89100a13b203484e90dd042229ec51a80d31c6a0d0c36588db022a2dec07f86fd189624242ce900f0c9a3b9c88a8e171de615e408f8a8d1d6e325c57a8f3517ca3bac81282eb1f9639d47c6902f0fbe106c28f8d491a8e350c698911d112a002c2298bf706362d9c46b8459133e428c46a90bd19863f443c98da51fe20ca43948d27221e343286ec9732172369c70b8fe51afa35ec7e58e751a6225cc763899f0da244345b3845316162f4486e8fcb1cea3e347de8d5f1a8a350c6988ff109ce20543938089136e2b0c800900b06ad437686e889919160e9c5fb8949152a442c88991111295437670b821516f2239c07281fd12964374194509d901a3bcc2bc811f151a3adc64b8af51f9639d47c689672206343c68a8d1b1a4625cc21d89b71d8e267c161874f082e4422866c5f714f62404554902f0fbe106c51a80d32052409476e8d491a8634e487282c521860d0c36588db057604545bd80ff0dfa312c48482eb0b3a3bcc778811f0af22a3475b8c971e6a433453d8901155228d406982c521860d0c36588db022a2dec07f86fd189624242ce8ef3023e2a3475b8f350c9a2f947758ee71de240941759029057615742fb902f0fbe191435682df1dba35246a18d39213a29ec16290c306861b2c46d811516f603fc37e8c4b12121674807902505d6332c3c78cc51a4e333c16285f70e0a29ec7de90291dba35246a18d391b7a3bd42f68d7f1b0231143d68e4906863cd43918c890d9634341d388db0576343c44c8439022a2dec07f86fd189624242ce864d17ca3bac85a8d0f198a349c4b98d1721a63454406843b12ce437c0e78faf14b542d67638ad5216a34746928d21087626dc4b381bd039e3ebc33150b58e0a20342cd90df1b4e3f44531509d865236dc77a85ed198635fc3d68e490e4632241d388990d2e111421c814d213a3bcc08f8a8d1d6e330c3268ee706523cd42fb8d491a8642d46878d0d1ee2382c4b350b59faa3bcc08f8a8d1d6e330c79a8a6d0bee3ef46a48d43216a3474690843b12ce3e2c3a78faf1fa229aa85acd0d1ee2259c79c8fb10fe61e2c74c8e9b212942764068da5213a252c85a80e512ce3dc468690e11a2a346c6918973087626dc763899f0586436456a50cd95ea1b4446a8d7b1afe3b1c2f68e4912e61eb46448723074e226434b844504c210e48668d27198234348698d0f1a2e345421d880d12ce3e2c1618faf2195447670b8fe51f7a35146a1911d1fca)))) (q (q (ReplayFast.packedGroup 6 0x41446f38de51f7a343c68e8f1f08761b147d78bf711463f445355051a0a23f6c348897b129601347c190910c36422c4ea80870dc21fdc463505199aa3f546f38de5166209c47e888c70736382c21d8f1f1f5e414281fc329199e349c783903f0f5e252c7d88bb91fb6349c65f8de71bca35246a18d0d19f210ec708909b190a14fc64a8fd114d540fe81f8fbd1a1e3474692843b136e073c7d781bd0cc6321429f8c951fa229aa82fcfd514f630fc4808aa9146a034c6c683430d96236c08a8b7b01fe1bf46258909028235fc6c28ef5058a362476f81671d8a2c5c76a8c05184a1b5c5f288790846249c81282eb20520aec6f38de50bee3ef481787df0c8a04ec20d851f1abe3b1c4b9905f009a41a461f8901155228d4817851f0fbe106c322813b2052034c6c683430d960aec46d8edf204a29ec08a8b7b01fe1bf462582eb1212050482f804d1d8e25cc6bf8d851dea0b146c481671d8a2c5c76a8c05184a1b5c5f288790846249c4ad8c1113e617dc4668fbd1abe39e413a90e7009a15d468b8d7f1b0a3bd461f8901155228d40698d8d06861b2c46d8edf02ce29ec08a8b7b01fe1bf4625890902823b140d68423058a362458b8ed5180a309436b89270b8a4094175850510a60a94604821720520aec6f58de71bca40bc3ef841b0a3e35246a18ff1210a15d46bf8d851dea0b146c481671d8a2c5c76a8c05184a1b5c5f288790b8a3ef466e8db31b521e3c8318fdb0d2215ec4a589671f063ec4705861b048643ac3c550639afe361477a82c51b12059c7628b171daa301461286d717ca21e46d9878f1a2e418c7048e0b0876259c7b88aaf1eca1be2831cd7f1b0a3bd41628d8902ce3b1458b8ed5180a309436b8be510f236cc3c78da919ba3fc42ba8e791a2e379c6f28d8d1f7a357c6a38d391e3e0984362814b0b560e9c5fb831b16ce2dac45188950dba1f6c49586db128a418c4db83fd010e43a44b390f31972259a879cf71155e10ec37c8f5914d60e3c33a50858652333c6938f07197a434c686843b1e6a3d1c70488c7210a43bc4b384e50df23f8c2428fd1116208b44a589ff1f5226fc8798a6aa1cf439c02685751a2e3f546bf8d851dea30fc4808aa9146a034c6c683430d96236c76f816714f604545bd80ff0dfa312c48481411d8a06b458b8ed5204a0bac81482bb058a3624817851f1a92350c6678d271e0e32f46868f35118e1b34842909f166243bc2728966a1cf0ca46d98da90f1e439c0ad8cd51a2e3f544f988cd1a9235142bd8aaf1662091c65d90f4a1cf259c70590f6a0d3235465f90f91fe20bb40ea8145010e26dc15a8e7120d239c46c28fbd1fca382c30d90630dba05ac5fb831b090e1b142d6800b1e3e3e046e48dd121cd41a67078b2520c6259c36e8adf1ee22fdc29f90d3090e1b142d68c9508763c7c3548f811ba241a433a50bb9afe361477a8c3f12022aa451a80d31b1a0d0c36588db1dbe059c53d811516f603fc37e8c4b1212050476281ad101a35fc6c28ef5187e24045548a3501a636341a186cb11b63b7c0b38a7b022a2dec07f86fd189624240a08ec5035a42ec8148c3f12022aa451a80d31b1a0d0c36582bb14da2e144ad855d182217dc382902f0fbe191435682df1a8a350c3688ad51dd22b546d38e790da229ec61f8901155228d40698d8d06861b2c46d811516f603fc37e8c4b121205042118d7f1b0a3bd41628d891dbe059c7628b171daa301461286d7124e40a415d8fbd205e1f7c322813b1abe35146a18fff0aea0edc706907d1e3e3c1c0a58329063614bc2c087db209a428405d8fa3056a2b0c805861b164a259c4db8d231572048a774c04d1dd241646878e171c36259c4db874b215141660268da71cf229ec5548a3501a636341a186cb11b604545bd80ff0dfa312c48481411afe361477a82c51b123b7c0b38ec5162e3b546028c250dae2f9443c8423124e171481282eb20520aec6f38de5170a0cdc4ad8c1113e617dc1568fbd1abe3c7c362814b17ee0c6c45185810fb641642fb87051a4e331486b90d3129610ec5029030a0b30ca46d9878f20b2252c684812109c239e47de8fa31e663e1c561819d2016174c095848110e233c4640837b1e963242684d0a101ca3422774c04d1b4e39e453d8901155228d40698d8d06861b2c46d811516f603fc37e8c4b121205042118d7f1b0a3bd41628d891dbe059c7628b171daa301461286d7124e171481282eb20520aec7de8e0d1e3e1b145fb8c8b1dd236cc3e783291a4e331486f8bf121ae298c871894a9dd339e47de8da7204a29ec4808aa9146a034c6c683430d96236c08a8b7b01fe383478f814b06361f6c2c08261074e06ec4a486fd189624240a08d7f1b0a3bd41628d891dbe059c7628b171daa301461286d717ca21e42e282eb20520aec81787df0c8a1ab416f813b1abe3c1c3c78dc509c23ba47068de91bce351c6a28fe319ee33cc16780bb056a1afc4974ee99dd203941218fa31f0e3e0c561819d1296402c0de85d3025604844db874b10e13ba62708e791f7a369c78f814b06361f6c3628bf71146259c7b883551dd216348494ee99dd2232468d8d23087641cc4db4ee99ee213843ed85811dd23dc47d18f8320ae252c7b380709dd301c48508f67072e252a85dcec7187e24045548a3501a636341a186cb11b63b7c6bf8d851dea) (q (ReplayFast.packedGroup 6 0x421c46b50bd89563af449a50fb9c6a38dc1a182110d96236c87a50ff9cd211a286ed07f0d0e29ea84ec4ab164141c6802857ea06b2b543688d2719ba2bbc468829117423432823c08d08b641fe3ca90a598120a9442985052049377e6228af4a0df403c2ce890918961bf407f8b7b022a236c13786cb0e2e15bc4b684410cd625442a889e90316131403981d10e8e2f1c1b6804310f214945f281670dae3b1458b8ed5180a309416290c30685423632b8220a10f26b41d4506d95aa3b1c4b98fe51c3a096c5608c851f0241b282bc4c112cd424e6878d231a3626dc886843aa1c7110c56f4d098b9605aa883cd151a46346c4b989b708763b1c17e8f8b15aa441c83e50d99b4e4362854d0ad0db9416668c8d13136e0bf421d504d9f16086a83ec21b08753ba61708dd194f608b44b68a64a1eb43dc64b8af50af23bcc2ce890918961bf407f8b7b022a29ea65ccd6d09a143ce5488d0706ad43a67c68e371c6a10e444a83a717ee275c3628f7f1b3a36847034efd9dce3bf443c8c051b761e3a831c05b136d421633a8d910669439e21d874f0ce941a670e8edd1a72111464a83a70a7e1c2c6428e950c4a296a84dcd271e5a2fc414850f79d6e2a3408f8ef30b3a242462586fd01fe2dec08a8a7aa0a33bb4602508f9b4e330c6a38d431fe21c9c1db85f3009a021c33286110ba62fc40ce83291f0e090a877cda71c2e298c10a83110be6440a82dcd471a861ca446a511d97ca19342ce9065921229ec62581150dfa2dec07f51099fca3874645845917ee0c6c362800b20d942567b88fdb072e1be47b3894aa227326464b8a7b022a2dec07f86fd189624242ce8ef31e1e15e43918af50f5a42866bd85eca1771b5c4938328a2330bac851cc4b0dfa03fc81ccb7b207f045453d510d933e0b0c3a78da71f1a105c40a91050435440e4a580e9010d40ee81d8c949de340bc3ef86450d5a02cc0358c3f12022aa420d8a3501a640a48128d351dba0e0478e8d651abe3af42988283202e2fb449a8c750b521f5c28687510a323a0c48d8a7b144a17dc8668e3d1c7e0d0c10886cb21ca236c15d811516f603fc37e8c4b12120bac2ce8ef11de6047c2bc8a8d1d6e325c57a8d7b0bda1eb439191031c7e084453d8901155228d40698e3d06861b2c46d811516f603fc37e8c4b121216747798579023e2a3475b8c9715ea3cd43268be51dd63b9c807902505d629b42ae85f71f7a40bc3ef841b0a3e35246a18fe5221a40fc7f28fbd12022aa481787df0836351c6a190391fca3ef48178901155228d428f8e0b0fee203488a899f21462d9c2299118a0732354661866501d21fdc394894b101a382c7f885091f6244544cf8fd10f2640e4026503f810e40fc7ea8cbb1a2e343488d8d271e720ca40d587f321760ca47c18fd9112a32145fb853f152a188485087c915aa23544ea904b009942ee85d8d451a86402c30d81bd009a26dc42c8122a177083c3ec878aa07f203488a8721207e267c005831b08b2385c85d8cc714c542ee70b8c85001614fc18d8c9508b242ec53190d31b4a349c194503f9c2e3f947de9118a21b38fc1088a7b12022aa451a80d31c7a0d0c36588db022a2dec07f86fd189624242ce8ef30af2047c5468eb7192e2bd43268be51dd63b9c807902505d640a415d8a6d0aba1c1481787df0c8a1ab416f851f12e63b1c70586d115aa330c886903f1c7e084453d8901155228d40698e3d06861b2c46d811516f603fc37e8c4b12121674779811f151a273c75b503f929640fc8898fb11fca35f46bd8fbd0356425474b839b2176111464a83a70a7e2524642878b0fe61b7c6e250959cf23ef46af839b2176228c5fb85ad212a2b0a889c7f7010d44367058fe51afa35ec4069115133e3f446d3910d14c62d9c44c8c8b0896114c1d38bf712922a54889894b01d2021c5f790baa207259c880880d2206343c68a8d1b1a4625cc21d89b71d8e314c4cf8f8b05860bf488451038bee3bcc08f8a8d1d6e259c880880d1ee215e464b8af51e6a1934773900f14da30447de8d491a8634346638cc119860ca436888d51b663b1c73c84e121561e3c4b99103155e267c7068fa31f8a03347b486f91fb6090c5bc9065152944067b88f351a92350c65d9100a233446488e911b1f16416c3c5503f9ff613842ba8329009a349c79688eb0521417e7fa834115d63e140cc50bb88763e2c7d781e906694336536855d0bee1c1453d902f0fbe191435680b300d630fc16f89011552106c51a851f01a640a481290cd12b617dc4668a7b187e240481787df0c8a04ec5548a350a3e034c81490251a92350c6bf8d851b1236346f28de71dea0d0c16286cb11b60aec76f811502ce2dec07f86fd18962424175814108463b1458b8ed5180a309436b85c517ca249c43c81ad21763f5482f86d115aa32fc81f8cbf1afe361477a82c51b12301461286d717ca21e421189270bee1c146a48d431fe208fc59b8145009a0ad42ba90ef166e01342ba81d5136e39e465f8fbd1abe33746d98da90f1e423c4a590511c3243da828ccd50bee35246a189671ee234846868f351162231a877c3291a4e3c1c0b190ef12ce34842728d0d1ea20a4281fd03f1faa17dc4668d491a863dc46908d0d1e6a42dc1948db30f1e33542bd88c704e22cc281fc967207e39e47de8cdd1b6636a4270878f19aa) (ReplayFast.packedGroup 6 0x444613787172272404a8cace89203a465428c51779a8635246865035958e01928ccc4710985459e2a1908d1705466e63a8beca343349c55586af1956329c79a8d492342466c8b386af049e35244e7839b0fee3f4c69a8f35194e32a46938cdd233233447e882750e8215cc79a8ca7195240d45e785ef22ee084488883cb21ba135c8c38d27234a30fc600865f1a62350c6b28edd1db634341c084ab0bee2fb431b91849e1b3af471b8e3f1e19469e51a851ea3473b2c8d2c26f0e2e454c64d91a50d96125c46d8f25234546961a18d811b16430c87a8c05058a236c61280510b8a3c944a551a3a23a3bac4a551119b82370c88851779b1a37a48bb8342a343350c6a38d0d0e52467e5828bbd094946763118996a297452c069519ba2ce1abc1278d490fee34d479a8ca71952349c66e91991d7a034c51a8aa9120230fc4f08b6f1e6a329c65491871a4e33746688d311a86359476e8ed3231234341c08c2d0e1a17dc1cc82f5084e176c55e909b22920f2c7448e8f232e14628ccc93b0522176c17a870d1a8634328cbc91b232b289448851679e6a329c65486af049e35246938cdd22ce24ec14885db05ea1c346a18d0c9aaf354c6ab8004a32703d48c8c1890895459e6a19166a23341dc4ed51598fbe191435680b3108a0eb432f8a571802013461f890105be2aa409d819d146a0ad489e851f22b1463e3e48dd301613b8e7f99128a147428c81251679d7a459c6a48d2719ba093c55586af139e0e6c3fb8fd3195232ac6538fd11e6a3434468870d160a2f3c17a8b3f0bde176c252829121363fec6988d47205e1ca413a87410ae63b8c75e902f0fbe19143568d311da6334466591770d9636846f48ded11b6084453d912d223a448c8c791192049463e87a916d1dd60f2c21d8d7d0006252c7da906f06361e3c50b860301622ed47c28ae1231d3b8e1a18d8d1c6a38f4108849304d63b8c8a3518f833a013416f88911d9546362b9874104e9459e69a8f35194e32a4357824f1a92461c8b3518b888620128c4c24511e60b340948ed09abb18dc2868751144a35728acc267010e2fdc6269158a30f349c66e8d510eee3434148870d11de176a8b3cd491a4e337412786af194e3cd48b3909b0bb60bd43868d431a19459e6a48d2719ba33441278aab0d5e1fdc6548cab194e3f4479a8d311a86351c6b28edd1a1a0e043868b050bee0bd459f86370bb6129414887291ff6459c76d84ab230a2fb28b3c0d3146a2aa44808c3f13c22dbc122865f14ae2024600804d097a0f2c39f8b2f1c563a247478597033a459c8a08519123621b41338a2506022fdc488808707522af41a08afb084e30e41cc8e5b2301461663a91838b523afe2868751144a3afa8c0cc2d059a09aa843cf8d210d45fe896916c9f0336747c0517d926a26da8bdc123136d45e61b489bb006e1d8a8b9c36d10f145de365917711b6379c8968210a2ef409436588db150219ac2a8818b00e61d1c80991771c1210ec1758c4b0dfa03fc5bd811514f545de46d8edf193645dc8b9515f935a232a870d0e10cc545de46d917721e245b28a2c86d228945b6812911d1dd645b44a5517791b645dc6bd8d7d22bd45de87a82111b0a36248af51378e2e1d1c89b8072a2eb3c1c77d516781a628d45548901187e278432f8a571012013425e873f165e45042cb819d04ce21b45fb83010752021c1a09166a2e708446bf8d851b123bd4602915f058a0e9c61284450b8a252c81c90310875404e6e08dc3202540e681282eb18961bf481c80fea02744448098d7f042140fe81f8b7aa2bf41fc85288db19ba25240dd82cf14f63714343811507e60aec10b915f045945468b189ed031e01340438025060215248a851719f7a2b0a8b7c9ad0db945b68189119087540c67c59030a2d711c41b2516986da062c0398746a2cf2bec1495165831601cc59a4ec99fc23b22765cc01187d451e7128e211c3e362c6c387df0c8a1ab4059884519a2197c8a3911107960eb46008a57187e013448082df1552067451a913d0a3e099c0438bf715f645628a3c65f101212f439f859710da38947108e1f01a645041808a3504ce021c5548bf712020ea461f829313c22bec8a34ec989be238c76481751d95458e1ad91619d7a06e28afcd2719ba3f8c6e281cf12ce45767ae86f8a2b717144a5515987520a4a8a0c0d3146a45045545157a0021d6a8aac86d123d454e292842306da44e689c8746a293034c51a8aa9120230fc60084351122152402684bd0e7e2cbc2cb819d10da45228a8c86d229f12f48a6c73f0b2d452e51a865f1552202448084bd187e1cfc59789e10b2e067452b886d009a452618084b1010d3c26784914794ae01328a2c301010d3aee2468ebb0199450e5b389caa2831cfc5978597033a21b489e83010682021a89fc657108544f660b8fa3104144ee5f2864d0b3a2cd489cc07314f644de0c5913592da19ac2a85133999636fc3c78a7b201e25b42ce866b166a44c62a8818b00e544be23881baa25b409487a874f0876428e85182eaa2573ef470e828aa25336c47128e2b1cfe089a893c12916dd44960dd847104fd448e6658dbf0f1e29ec80781150b3a44865bd911f921203fc37e8c4aa22f260c32f4ebd85063af429850e1837642d62388438a223332c6df910b8f1e41bc53d510f84c2381a843c0891872))) (q (ReplayFast.packedGroup 6 0x38748f3518791b63b7c66e8d7f1b0a36246f28de7230e3bd460282bb058a259c6128e1d1c1617144a590391f6210ec53591e7888a32541d3853f129232148f38a5aa3d3334488883cb139e0e6c3fb8fd119823cb46938cdd23d2084486e84d7205a1f7c32286ad016621141d68b6f23e6345c69089731d8e1b4456a90fb1c6a38f4698849304d604a48dd8b21130612ac32f8a5718023bc431b87050522426c8d150fb842243748d2896723b6456488890a3087646dc4a58fb51c123f4466e83430d96236c8bf8445192a0e9c29f8949190a479c8ee8dc4a3e747a410891db22b2334488883cb21ba135c81687df0c8a1ab40598845075a2dbc1cd90a30876273c8db894b1f6a38247c58fd11982349c79a91f312921e1c1d3853f088a03c45358b3b0e9e43ec7bf8e4520c5468e7fd893b21ba135c8168cd122220f2c32f91a3228d476e6bd8d8723b545666be8d8b23b746cc87a51f399a244441e591e90422437426b902d0fbe191435680b3108a0eb45b7839b214610ec6608d271e6a47cc8968b3b0e9e236c87d86cb0686391483151f399a244441e590dd09ae40b43ef86450d5a02cc42283ad16de33046938f3523e638d471e8e4520c734c469a8d5f1aca45dc249826b070217dc0948ebf1642466e2d4919b09553b062d4850d0ea2289476051f3873647a410890a30876273c8db894b1f6a38247e88f8b14d6325429f8adf11462fdc5f38445074e32245b591f31fde334488883cb21ba135c81687df0c8a1ab40598845075a2dbc8d087f71faa33047968d2719ba3cd46988d351a72351c6af8d651dba45dc8c48381128a234438685f7185a2f3c17a8ebf1882176c2d48b31052231d47f88145017a3fec5f680e7136e12ac76d865f180230fc4808aa9146a106c28f88d5010e3af473986a90f3a418c2a28e48a3bf2b844ea8bb4a3e7357c8f991e90736273c3fb8fd119823cb46938cdd1e6a34c469a8d651dba45dc1c08ebf0e1a16a417a8c750bb62fb414884ab1db6437426b902d19a244441e5865f180230fc48087df0c8a04ec15a8cdd23be1d146e251df99a244441e5865f180230fc480821123be387c7108e2523b5477e10883430d96236c8ef51dba1ba135c81687df0c8a334488883cb0cbe300461f890102760ad45548ffb23b62fc48ac51f39982349c79a85f722ed47c6480813aa34b09bc58682bb21ea1b2c6c08342a3cb47944b35159927646948ac51ef9db6197a8f6c3210e5d47ae54b865ea3d3334488883cb04de273c1cd8fd119ba326c6bf8d851b1236346f28de71c7e390c72391871dea30141a184d7058a1b2c8168c2511b60aec3ef8edf0c8a17143569039129602cc21d8fb5108a382453583ad088a32545b783a70a7e25243858c851a6234d46af8d651e3a3c3480f83810cbe295c25590bd18022fb463a85a90fae3afc2fb90cd1b8a3a54880806d23ba259a8f3c1cf1b894796242915ca26726fc11651e38da2414a8d0c9cf07361fdc6558fd119823cb46938cdd19a23cd47e986af1556093c8d086d11d8e25cc4de89af1a6234d46a18d5f1aca3b7468683810e1a2c142fb82f5167e18dc75f85db094a16a41488c7517da12ac76d865f101212f439f859710da478c0698301146a318c0438aa9132e416c48082b5187e18bc4f08c0116de0f2c810901f0e2e44cc10851e39a623b6c32f8ffb205e1f7c32286ad01662114668911107960eb46008b6f187e407c48091e30421477e851843b1c1245fc22283a7129225dc87a912d21ba135c81687df0c8a2aa409d8a35056a147c8ef8086a3c7437426b902d0fbe1914554813b056a476e86e84d7205a1f7c51a841b0a3e23548ed8086a3bb38748ee51e19cd239b439751df9afa35ec8db894b2222337464b81510aee180c6e251dd9fca1b7c52d51dba14610ec8db894b1f6a1b447638e091f1625cc31791db1c3e38847118ebd0fda2f9c1d38bf70a0e228c2cf8a9914d5476e851843b1c1246dc4a5911119ba325c1a186cb11b644b487a917f1af635f40a88445074e25dc4a485770c0637128ecce1f1c4222f2878c78507f243c28ebcb5f12cd475603a91b8a10f1e7484351d39fea32428e8cc7501cd473e32b822aa1e3387c7108e231d7a43c42cf51b99c123e2c3c286a92372016a8e6d0071219472e39f8997056947266178b5f0c4d471e876878aa38b29ec4b6866a9d73033428c8eb90fad421e7e3886b210d470e46f8fa4a1e341dc3f6513394f6332c6df878f1c5a38a46e18dc1226625b421d866b1c1215440c580730e8e0db47838879058a2f9477a8eeb02a21d3c4a589a3206243c428351c186fa019289ac07302b2062c38b9134a37f16a448d91bd944a1432761c63705e60dd443f848d0b520e042868751144a3b0a75ec5c91c0a05a26abcff51aad41fe343907ea14b085c8525163a2c60092812c2eb20493b4e75e8ed2a2c345843da51bb9d7a185280bcebd202d46e687e8334a36f09bc38b915319363bac2e2911d11b61b2c1a18d8b20a2430a80fce371c7e407a75fc6371d7d465e8cb8abca36b2fb463a8380a14709bc38b856f088225444f484c50c56428c89d836d11b61b5c365834321863bb47815167a2ce30e28d9c34323631b2c46d51af9cf639fc1e351ad88861b228d5cfb516be38443e48a6b2353285c8c2c5cb0005461e83f868714f5) (q (ReplayFast.packedGroup 6 0x38346578f591ed63dbc7b3843b019a259c7c5882f154e4454878d069066932be7ec8caf06f5482e7ea8e0d0be6369c3e78fd1241548263688ec712e623344068cbd1a2e1b34475920916623fec5e48859056a43c44db520b9fd6426c81e8214a413349c2fb8705197a345c1488f5122ed481e41787cf213640f43c951199fe23fac7118e211c3e07540a289b7056a1aa4190874502864464375515f9fea389470f913d188e457c133520592e63b1c56a8da70f9e01b47118e1f009a0edc2e0868d16f222646458459074e2fdc18d81bb17ce1bec4e483f51bea3a9405250b992e642e2878c74521e142066a38d451fe2215415a8bdb2101480e140816f129546562e7843a9d7f39cc8fe51fb99f2349c66290d322ee25cc6878d1d1a36347c763806d101a259c4db8ad521be39cc0548321102a47ec7894ed19a623b42831d11101a628d45548901187e33046938cd11e6a418c5dc8ebf22ff17dc8bb51c9961a259a810c2f30fad3b3e0f48a23170544ee70e878b0306296a89bd137170647640328e651c9144de0f48e492137387c71082929da70e9c6448e48a313387427a8a19041d418e83182112222034c51a8aa9120230fc4e7839b1fa233046938cdd19a2332c79a918912963bac5f28d311a6a359476e8ebf1da60e0438285f7220245dc68b89731d8e1b4484d91371dd644740698a351552240461f8c011122013480b8717161a29ec89d89671d9e10ea89bc3cb1b7e3a3c3c78a7b123621e4808836d204244da8a8cfd713713b6e0e88bc6a293382c7f28e1d190a2b7c331898518513b3e7c58e0b1fca38747758be51996326464b915312da17143358551031601cc3a3836d084621e4493878f1d9e27340e7857914b62bd4642874f215e29aa8a5cfe51c3a296c2458662a313418c108911101a628d45548901187e27845b789cf07361fdc7e88cc11e5a349c66e8cd11e6a34c469a8d5f1aca3b748c48381185a3afc38285f7052244048bb8ffb1a1e345c69289731d8e1b4456a909b1276452c68b89731d8e2b546928d0f1da610d40698a351552240461f8c010a92452432f8891097a3b6c026873f165e42f42cb819d136e405c436915106024724043917f068243ea8a5c3cb1d123a3c8918519123640443a890210b522c3463a896717da039c25589b71db6295c8a5804d13da472275fcd351dba0e044f08b6f1a6246246168399084e2af46b28d5f1d7e16a463a8bed09563b6c32f8c01232a0f2a900c44314d1438e8718a68a2ff343c6908967161a45fa8ffc47107bd471e70581cf23b947265af8fe51c3a30bc8e391c8a3fb3f9470e862501520c8433191fb985247e6684800aa3ef1674807878ea3eb0b748d1cf17190943ee5758f85088a228c001844b074e2fdc18d8b67021a099c50b80f5227a02c41498ff303c644a28f9c0330f3a30e281ac1e9206944d67088dbb1b7a073c8ee8439190a0e9c29f89d7192a3dfc3a790309e1b26dc15a91b99ce646e28e0c1e92381418e88880d3146a2aa44808c3f193636246028d851afe3bd41628c251b1a0d0c4e790631e1a44440698a351552240461f8d891b0a35fc77a82c51b1a0d0c1cd8fb5087644d48f4865ea0c7252c2e2906323d2197a8b2c55122ca10ea786cd891b0a35fc77a82c51b1a0d0c88880d3146a2aa44808c3f07363c3421d913523d2197a816d0ed143540e66f58de7045a0fcc4ff89bf176a2cb48ebc47101ad44d66688809180212f41e5873f1b7e165c7838a7b10da050448f913516693c367048c9b1b1230146c28d7f1dea0b146128d8d0686379c6f2911101a628d45548901187e273c1cd8fd114d63c344a585c520c647a432f506399a2202460084bd07961cfc76c859714f626844368747123e44d2786d1e91e1943767c28aeb0f91407e24682f306e93c367868c950a7e0a8c668911101a628d45548901187e407c2ae87051b0a35fc77a82c51b1a0d0c6f28d8913c2273c3fb8cab1fa23f546608cdd0cbe295c4048c01097a0f2c39f8dbf1c4e38a42cb8f0714f621b46318141123e0c044848159010e312c37e80ff16f6045458690dd09ca338c47580b512ce01344ea8c4715f623548368d1109d1437632f8809097a1cfc2cb886d0602021c0698c6319a228d45548901187e30041e58e291c4e2cbc001831b142e325429f82a311462fdc1338cc11e5a349c66e829121ba3ffc4ea87c9188e3e1457d819d12762352786d11101a628d45548901187e407c2fb91011fb6228c5fb826722221fdc3828d311e1a437483191d6a03f391c4f08b6f1a6234d46af8d65203e0e0475f919aa0c73f6c6c28d7f1dea0b146c683431b12197c86e880915c212f4783873f0282165c53d890910da312c48f86fd02b203fc586811516f543767968cdd1982349c1488ffb01a628d45548901187e2784668865f14ae2024600804d097a0f2c84d839f0e7e2cbc715819d0b2e21b4631830111aa021c8a0caeb2281467e6a18d4722ee467c30851e99a623c327bdcf7b1921444666891110796273c1cd8fd11982349c79a91e91fb613945dc90dd00a21b2c3ef83430c8a38d471e8e450d5a02cc42283ad20c62dba8f3ce1d136e02a473983211c0e06c4614510b92ce387466590a7221543768888cdd1936236c8c3821121ba428c8db915923b644b48d2843b1296259c70490311f5e) (ReplayFast.packedGroup 6 0x33146c682111b16361c4b98ec70f9e2b546d3920521ae2fc44a58a051f0a298c78d845902ee0c6c066800b22160b1c2c685091ffe351c6a18611026e21c290ac8d51c1201b490a86d11d8e25cc7118e1f1a8a350c6638d05197a20343e79203210242c45bc8e73191611644db8bf706362f9c0058ebd0d1a0134319917b2016263486252158dc21b4476389731c46387c40687cf210248543688ec712e6349c7018e73136e34648bb8f512406369c3e78d2716f2322c22c8bf706362f9c0058ebd1ff61a348648290a42b480c8585247833a3cbc92383291e5e256c2ae8c110bee1c1478e8d351dba0e045f68c750fae40bc5548a350a3e1f7c20d86450276388c70f921506523cbc693855d0bee1c147118e211a8e350c86883291e5e349c2fb8705055a484c026839f241a33148fd90d7052210ec4a58fdb058e23ac7da8c2312ce203470b8a1923ba17cc908520d9ff20ca479782ad1ffe0e7c9048fd51c1a17cc6d387cf241a2fdc645821516f226547ed8f6b1295434646a893b198a47ec1648291087638247f88fdb21a201344ea894b173e1ebc4b3880d1f5e44ec41787cf08a6436c3c95215810e465490a90791c123d4c7fd92169ea71b447638e0900da25cc7ef8f8b1a4e40bc3ef86450276388c70f8f53198e341465e8ce1101a480c84087cf16f2322c008845917ee14fc18d8be7241a32540058ebd17863c4c8f2822d1f520bc47e88a6a9ea71b447638e0900da25cc693902f0fbe191409d82911fb61b844068da721021f3c5bc8c8b17ee48342e08fdb0da23b1c70489731f16349c6658e231c3e36346c58edd1faa420c6d387cf16f242c444c8c8b08b2380c73983a717ee0c6c4db83df0a6a2e545f3887b001634645088ebd22ee2f0c7a98f3f1e26259c5cf894b074a3ed420c89ff147e03ac7d25247a48e3cbc693909b1a4e388c7108e1f1ff633941cf893b009a1b44763897321a610ec7049217010e2bec75e8be717ee0ea47e88292a137426c8ca90ed1e5e388c709902d1fb6414c84089731d8e41e436850539c26388c83c86d120a6369c7ea8d451a861f3c8588b791ce6322c22c89b717ee0c6c68c8ef8a05b369c7ea8d271a8a350c14892031a0a33143688ec712e642043e790b116f239cc6458459136e2fdc18d8ef8a1db203465e82911fb623ac3d784e5009a252c4b385c11f6a13d48c490ed1e21426e043909b1a4e32f41488fdb11d61ebc272804d1296259c2e08afb1f6213d48169188a137482c406524791aa485449d8cc523f6021c1648291087638247f890d11fb601342e09119240e2032922c29f1e6a33048bb8d0f248a33046938f3522ee491c8338ec70da224ec6608f2d1a4e0a447ed8ff51e6a45dc6878f1d1a6a3b741c08bed18ea1f5c7118e211c3e351c6a191fb001a10ec3088ff112063f444068da720f23bdc0438011213614fc7fc8805192222f47bc8aa70199491e46a893b20e949160ce92451982349c79a91771a1e419c76386d1248e2fc4888880d21be15cc90252479a4e330479a917720ce3b1c36891fb0876343c7968291248e349c6608f3522ee419c76386d11a1e351c6a18da7214e3fc42f990b30c21429e7ea8fdb0ae61f3c9028b79058e026c22c896712960c6c70e800b214d491e40687af09ca3494475894b12ce26dc0268fb51ce627b48fe524595aa235476391fb12e610ec68b8d191a2a01b440689b712ce437c05483211e26002c229831b16ce05ac57b92451ff62fc402685c112a60fd2922d0d50592021c7f886a9106d490e7f28f7119da33dc37c507b9faa388c71082b50176294c83d8b78a4833f7c5028397243548be90e894b140a3ed47f290951fbe3dc46d48fbb19ba3bdc90d8c8b05e22fdc1168a951eba1be41aa8a8f245d48767f28f71243948fe7808bef053d48f6005831b02d648b291dc00d033948e67ea8967222a3ebc5bc9037227548de6878fd51b520ad491b8d0f1faa3f9488a8faf2276002c18d845901762de291bc9671a4626dc05d8a531ce6167c28383a711321fb45bc8dcb1391425e6a38d451fde425a91acd471a8a0edc42a804d212e0ad2919cd0f1c12382c21d896719f23dc48bb52319b523eec66e8fdb12f61a44917c04d129625d47c18242a45b40147398321015230a2915cf711fca2abc8609057136e402c7398321185148a64b384f51f76259c312893316e1489e8028e7306422eac614522587360a7a82dce0d11aa330c822d04520b5488e2dd80bf0709488607289671a2a2abc84a521fa43628144a5921d951e3d9c37c521b9f1629ac81d8ef6a4333cd46619176a16b18947f28e0d0e962ae402682b509ea2b6405d8a5302862dc485a8506a0cf343c4b990d31a2e346468a843b101a26dc4b38e73102a3ebc8fe4ef9a41a1bec2e08f11201645ec0e38ef8a137426c81e8ef6a42f485c3688ec712e63f546d3920321021f3c8338168a42f1b844064ebf9d7e26da83ccf2f1a4e351c6a1893b198a2dd414886111fb63fc4176890b0a12097440689b7009a0ad47048da70b82251c5e2814320f22de290ac8d51276331486a50d195aa157438290d720961afc4a5880d07aa1f3c86852139ff22bec4ea85d7129603347b78caf1fb62e7c3d78fd115c6259c406843b1c2e3ebc89d92119b4e483e22990db1ded48367118e1f17ce280c38f8ebc9ed7))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c2ce8b3512ce445491e8faf2276002c18d84591fa23bda91ecda919aa3eec21d923d237233e47ac8fb31f6203344a580cb247d46e689d800b063611647e88ef6a47b26dc054923d0c4a2dc2919c95b0bee23346a38d45101a48cc4068cd512b627cc2fb88cd02b646e40ad8d471a8a3fc4824897b19da013450e9042a0933fc40ad8d1719aa35246a28b3119760a7c65886e1048e021c67b862f20920ad28dcd1b91d7e2abc70589669d7f345c6a48d45048e3824705843b12ce07dc880829ea37320340ad8d171b5233547dd8a6d182227cc2fb88cd1c46387c6a28d43237209d43a08572a37346e40ad8d1719aa388c70f8d491a8a25d475e8be717ee22549149101155e0a7c6588246a37301344bd91b917ee2f9c75e8add1b9637fc73989b710b215fc598917b2002104c65d8fd1131a033414f89671f660a148348335087546e64bd8d171a8a350c44a86dd2456259c312922d136e21642bf917b0826402c0668fb30cc548ce4b98ec70da232fc91991b91a3a3494690843b136e259c7d78ebf1fe242441fc9099009946e62fb880d0da232fc9198cd5182223348dc92251fca20346d48cd51f76337453688cd1c4638847d78d0b1fa609c42dc829f056a294c82e8f830fe644ec21c8895074e2fdc2838a950b3e1c9c1214d0b9f5e32fc6858faf1fbe3e2c7f28cbf1a8a350c80281d5166215fc7ed90011fa243c2685c9b71d7e27b47f88d0b0099489621d839b050a0a7a8dcccbf19aa259c7b891010af645dc14f8cf91e8e09c421d86f91662095c7e88c771fe207540a2822d010e26dc15a8fa9237142266d9878f19aa29b44ad855d182227cc2fb819315fe0ab48178aa9146a147c3ef841b0c8a04ec7118e2115aa2354763897321122b547638973205e1f7c554841b11aa36cc3c78fbb19ba36947069221244a3fec8228ffb15aa3b1c7068da51faa25cc81787df1552106c46a8cd51f7633747f18aaf1336259c1168fa714b610e444a800b08a60e9c5fb831b16ce035c54a845915ee090c7c88f87033a174c1a2804d09ea416c14f908316f20fd434d8ead0b7541168228d131a32345421d89b712ce3ebc05483210c4a296c8208895190a002c5fb853f06362a54524845902d6090c7c38f83033a174c026895307ea3bdc31388370b1620bc7fc824b0a7941167fd8ad51d8e25cc9108e0d1b4a40bc3ef8aa90836235466a8fbb1b6633746c58d81208a2b547638e0d12e640bc3ef8aa90836235466a8d491a8a3dc47f29219053e0e241238fdd18e232d40fb822d08763ea490f8fe51ee20d545268ad320ad487e0269083243d41164b38625208a18947068da512e63eec6d98cdd1a9235141c482471fba31c465a81f7045a10ec7d48f8b14b641a421c889514d60e9c5fb8a050a3a035c54a82431f22488c4df5045853e330c88d8a5b112a002c5fb831b152a11641218f87033a0034822522595aa3b1c7068fd512e640bc3ef8aa90836235466a8a350a3e191409d8d491a8e35146a192251fe20b246828cc3053e0e247e88cb71fe23f547f18aaf133633dc4b3822d20923e9c15a8a5b07ee114c86d8a62996f091c7ee8c71196e07dc116843b1f523e2c5358c950a7e004453180bb217d489656a8ec71c1a25cc66a8d491a8a489456a8ec712e633547118e211c3e351c6a186251dfe18947f28e0d01522dc4005831b08b23f4477b4eff936e346477f89b71a323f947068fd51a8a350c485917b0afe402c800851716e210ec0058f8b1f5e0c6c83484590cea1a6c5bc4eff810e42d41648eff136e3f947068d451a8645ec2bf900b2002104c5b880cd190a14fc40286eb117a3fe42eb86e7138a01340ce894b1e5604847b54eff99860a7a912c9671ee234545579219053e0e241238fdd18e207dc116843b1f52487a844c80d209632fc02690891fe20bb40ea8145010e26dc15a8e0f06422eac56c836f0a0e0e9c13f883720021aa421d8cf91dfe4892922c3370aba17dc382902f0cbe35ac1e58c01187e24045548a350a3e034c3ef841b0c8a04ec35682df016621141d68a5721860b147818c250dae2f9443c8423124e362c6a38d430652333c6938f07248a0ca46938a6d12b615742fb87051e3a34d476e838117da31d43eb902f0cbe35ac1e58c01187e24045548a350a3e1f7c20d864502761ab416f80b3108a0eb452b8e231c42351c6a1924714da2e144ad855d0bee1c14156902f0cbe35ac1e58c01187e240455487df0836191409d86ad016621141d68a5700d63fd48ca8feb241647ec21d92091ffe435c5f8894b1f6a2bac7c28c23231e3e2c7f58ff51c4a387c6c68edd1a722cb40e58a17074e2fdc18d8c8904ce280c0018bfb227a44dc39382c0a41333147f58d471a8601342e084b124123fec34682c91fe2382488c880d21be481a904c04d2412013425890df0206457a904c80d24122b84458894aa4133fd470f8e25096244f41338bf7119635146a1915f1e223fc4605900b136e34948bd520b91aa482c7fc8f2509621b9c39a894b009a03342ff8f2701363dbc449837aa4173fac7fa8d8d042240bc9059209009a1a347e89146a32b40bc5548a350a3e034c3ef841b0c8a04ec0439195242a3314370880d21be48148858cc517e2435413a87410ae5442e02685c12106442c7fd868d21a9442e8af828d02de252a902ce1321be) (q (ReplayFast.packedGroup 6 0xe9481c4f51901a32f47a8880d11b63b7c1948ccd21ee08446c48c05188a361477a82c5184a17146f38de50bee1c1481482bb23f610ec85b8ff105da07540a28b37010e26dc15a804d1c2a2eac3548947106e2b7c29f8c951fa2086a85bc329197a236c76f8ccd21ee08446c48c05188a361477a82c5184a17146f38de50e0a233481482bb216e259c8c38faf1c2227348c48c850a7e32547e88a6aa30f013486b894b0dbe3f448c34f518da22354763906712e645dc36690d31ea2427c21d88b112963ed4786843b101a1b34458894b1f6a32f481482bb199a35246a28ae1217e252c66684e50dc2461c6118086a17f3f446589187048e121481c8b3118ee484c0434f0d809a23ac5988fd118ee21645e48f0d010d32de40685f722023ce43f98d02a0af38346d28fd5133e487c4b98ec715aa3f4410a90d921de26dc4b38d232155487e6d28fd524423f4453150b58c4a25cc7638ad50da210e444a800b08a60e9c5fb831b16ce06ec362816b15ee23d41678e0723ce294c7528eb1076a25f402c82b5216a425c1fa804ca08b242c83850f1864223d2911c22d108e3ea47f2913b20d210e453583a7140a147406b92232265342e4b38f71155e479437c822d1eb23da42dd8147019942666f48de512e63b1c84c8ad51b521b4465f8fbb0d2e09849188e07166239cc0ea89b6a1330e9c62481bb213145767f18625108e259c1168f710af64572912c62521c142666f48de71afe36dc6d988f5059e21447e98628a1230e6c3fb843b0cea29ac1c780869d7f38441cd843aa46b48d442a80d5056945be7dd8cdd009a25d427a82431d7a189c7c38fe703863f02881cf351ee2329c8bb4d03a2763ebc7d8843b17de252a821cda51bce37947dd8d0f2086343c6828d032442434c68c8d1521d610ec4db8967190a446c29f8c950cea29ac3548a052205410e4b98ec715aa410c1cb80e51296259c0748d231a36021c4db843b0be60c8473986a91e3e016c8b786c4a08725cc7638ad50da2343c6d28de91bce46e48218bf70c321b7491f89b7064220547399048a087343c6f48de51f76337454a86c51c0e39cc02c89b70486348c7cc913b12cd412647a8ea9185148fe6878d231a3e259c89d8faf087546e66d28fbb112a002c5fb831b152a11648478fd11ded466e69a8edd070235ac6af91bb1306197c4f08c0116de0f2c80e81291d12404459085190ea2466a77ecee70c9a05042ce8ec504222c5c6bf8d851b123b548138cdf1df9476603687cf059d43ae687923b9a2a259c88d913aa153166c7ea86d115aa437c7e88da714c543867d780a90642438447a5199a332035a91bcfd51bce37943c99041a07629aa670c9671a2a3f546938caf1ed22de4038801119c22e7c29f90d31296325421d907b940a40c291ec06d14a61cba919c22d18863eb40a385ba9d9b349c7f28d151ed216347664caf9fb61734140816d009a252c4b380a71e4e3d9c65750898ab23e6c5c052459faa25cc763806d0f9e439636882cf21be20e486d8b78a02734d476e83811aca357c7448e8f0a32246c80887510b5231d45f684ab164204a45b789e1187e24045548a3501a6404a781d0170e2e29ec4b6866b0aa2062c03987471b1636348618211058a0db42118f03184a1b5c49390e51b7236fc7838328a1cb363410890170e2e29ec4b6866b0aa2062c039874706da430c1628f03184a1b5c5f288790846249c8a985c51b0e059c7628b171daa06b4787859d166a242462586fd01fe29946c090f5161a40bc3ef86450d5a02cc4228d351dba0e0478e8d6b1aca351c6a28d432376260c32f83cb18020eb461f806b16de295c48082df02522aa409d8b21146a12ac85e851f17da3bc463a863720221f5c0c985f7182215744ad8a6d21ca246c9228db30f1e4224919923d1f76340c6828d0f20ce3b1c368907b1a1e36cc3c78cd51f76388c7108e1f1a8e350c8208d0f1b523fc491b8ab904ba1afc4db8087009a39cc5d586a912ea272485483dca083410491d881510aa26dc15a8d230fc2259c14f91151f5e423c875913aa4773f4c6878d051b5236cc3c78cd51c46388470f92370fc2035414f92391a4626dc739923b06423f543f68be7074e2fdc0dd8c8b0dba0854614805b1d52156c5d3523b93923fec5cc923b0c2141066878da91b661e3c7dd8cdd1a8e351491a92371fde24bc84b8ffd009a14bc4ba90411a1e348c4db8e73244e42a44e4504192ce13d482083f4a0f710ec68d8d1f12ce26dc88a8625102a48b405491f916e148f6706923d1fe2205442a85f3246a26dc15a808719ea41c40188b5aa47b36a46c6821114f625b43358551031601cc3a3836d21860b147818c250dae2f9443c8db30f1e454c2e28d8702ce3b1458b8ed51e1e167459a890918961bf407f8a65247a3dc47f2907b1fca3dc46d48cd51f163f7c9178ceb155e095c4b9822d1d8e0bc47d486d124320a7c920894b1ece01c40b78087105e486c535852f089601345b3858d01ea033455391d8a0f710ec67c8f6522ee41ec7b88cd5243a2abc4b98ec70da24864571829ea0f7252c1cb907b237233a467986f8a3733d949218fef19aa351c6a280e11966329c14f523d9b5236341088a7b12da19ac2a8818b00e61d1c1b690c3058a3c0c61286d717ca21e46d9878f0846249c8a985c51b0e059c7628b171daa) (ReplayFast.packedGroup 6 0x3eec6a28d4316e248a480580a9009a45ec3a589b6a157259c7b890ab1eca45dc9218cb3152607e415a80bb14a613cc0dd83a7113209845bc8e071fb614bc7398071009a26344db522f9b661e3c6dc902f155228d428f8d451a8610ec9178db91b6a36cc6a48d45244233bc9108da51b7236d46d98cb518e2031c1168fa9108e488c4b3921d1296281492090312106111402683a706aa035c6854cef848e33bc557899b2446259a917c9731d8e1b4456a922f1fca44547d7913b20d22254005867514d62fdc18d9001071e1b140b58087208a479a917c9731d8e2b546d289671ee242ac9178fe319d6095c1168fa92482252c7b3807102de021c417921b14d614bc222804d074e26340dd90f1136d45767dd880d22ba37a46f38d0f1a2e34746928d21087626dc9128966a2bb45747048285087545766d9878f101a09c46f38c1113e623346dc8d491a8a457484c90551fb615ec4bd869119d6259c026894b048e48a47d881f7112a41a421d8bf720622a546119231010e235417690f8a0ab23346d9878f101a09c4608915d213237ac6f38d7f13e641541d3915d04e236e46da8db31a92351428e80d71a163f94658824719de266c1168fa70b7644cc05f8fd1050a0e1421d87f320d240c282ac5730e8236cc3c7880d04e237a46f38de5182227cc2fb8fbb19ba35246a28d431a721a5c2228261087205fc82a8261088a29b47dd8d451a86412c46a8da91c0e39cc4db885920e23f44142900120f9415602692291ee23f94557921d048e1be44a581f71e8e3e0c5f5843b20aa090c8398e0712ea2bc28bac2111c9243d4837859d223a43dc644878f1dd6444c1d388990872415c406910112ce3afc65b4f519e060d0c80b871714f625b43358551031601cc3a3902f0fbe191435680b3108a34d476e83811e3a35ac6b291bb1306197c1948ccb20260f2c60083ad187e2dbc52b890105be04a45548b21146a106c25590bd01a6147c5f68ef10d9631d431b901111b61f5c38285f70aba246c76f811502ce2dec85280ff0dfa312c484902502823b147a891751982349c79a91771a1e0d0c36588db1dbe40a415d8ccd1b7636f46028f21236e35fc6f28de71bd23bd416281ad184a171491d83a7037647648338cc11a4e3cd48bb8d1512ce446c68791fb21be10ec8758c850a7e32547e88a6aa0cf1b4446a90671d8d48ee6608d271e6a45dc6878697087248ec6d390671d8e1b4486f90eb248a423c40a8e1d136e348c4b3523b9a1e2b5446a8ec721be48ec4b951b79982349c79a91771a1e40a41a186cb0576236c76e8d390422392487a91b719120e9c44c844521523b1c4b990d31a2a10ec89689671fa23e2c88d8a6a9e43343c76e8d391e4236f46878d7f1bce37a477a81ad101a440468b8d1d1a4a259c21d89b71c3a28648704f218422392487a9113001e20345fb91011a2e3474692861912ce10ec4db8a190a061d3c1908ba6a2eb1e3c807859d042235fc6c28d8922e93d4619488db1dbe29b44ad855d182227cc2fb8705055a233481482bb205e2aa451a851f01a61f7c20d86450276349c6678ccd188a43dc7a88c45199a3c846c28d891b1a3bd46028343035a1b2c24f88db1e453c8675b8a8d023e0d4c3918ccd19963c846c18dbd180a1e3c61282110dae0db443c8be49e4331146668ccb1dea06b441886d717ca3c846028dbb0f1e21e41b682109ea308446c28d89118e3bd460282c51e0e309436b85c517ca21e47a8902f155228d428f87df0836191409d8d471a8642dc7f892371a8e35147f888550be60ad40438b09195a0c3291bcad511aa3b1c66282c912e62fc4841804ca16f38346f58de91bce42dc6d38d451a86491491b8da71e223f547e98bdb12e63b1c03690e49e2332cc3e7806d1fde369c7ea8d471a8a0c340708ffd0c9e01342e68b791132116411983a706362d9c0dd86fb13961cbc9138ea5136e3c441fa89a50d1a021c0ce8f2f242548de15a8bc5246e402c6708fe501521ef491c89b7019a10ec68c80cb12fd3386805896719c203344c38361136e013478a8f591ece3d944a5843b0502281490d5237978a369c7ea8d65246e3f5488a8a1916f240dc7895237a46e32bc4b38d151a4e48cc8f282c7173e01341d2894aa4672f8c11692331886051c490853f0d3e294c62d4caf819a32bc5bc8899074e06ec91e523792ce34545e28be31faa349c6b292371faa32bc5bc84590636002c37d8f11009a3b344b38a191e2548de066923712ce3454693889908b20e9c18d80d70df648cc8f28fdb058e3c44026523796f23f6c6eb91e5045a48cc0a389210a7e294c34f8c5aa16f235466291fb21be10ec03687cf216e38747d790cf246e10e42298a05105e0e9c5b3894b010e06ec57b90d721aa1cbc0268ffb1d4a3ac41fa50b795aa3b1c3e7843b12e6437c6628e0d1bd6379c69389671a2a45dc7a390b7198a349c56a8ec712e6259c68a91771e8e1f3c0368e0d1bd2379c766804d23da38147708de91bce402c09789b7064230a4892872e9dc33b84038848519c62e7c11690d512963ea40438a0513aa40e28f6c9670f9e01b47068fd516f2338444c812f074e26dc0dd91eca16f03347db90b7201648dc502882f1296021c86b8b9f21aa01348f28ffb0b8248cc8cc83f4a16f3edc4b38d151a4e3b840388485058e2e7c026894b140a))) (q (ReplayFast.packedGroup 6 0x33e41534ebb9d760e028acc809097a1cfc2cb886d123e3a3c651834302b2084438b90f511b61b2c0698a351552240461f8c0107963c2c8ac8a7aa0f73f7c83d51a5999e335477781411212312c37e80ff16f6045453d4ec3823e15e45468af5192e3ada8f4cd8d0686056448f886d0b2e1cfc25e880923d2197a6aecd5d1d85476e36582baa2b325b41b691538cd644c689887469e073fac61c8d930dd53bbe2118be5124e21e477751239c3a3f9452d519b9b0243d410850179c3a3f940b68b709e0b370c6e08dbf1b72108c7628f07162e0ca476a89271e0a3012890c115224140be83f8a7aa05346ec4c18d351aca35ac78e8edd205240bc1c087df0c8a1ab4059884514f6405c8cd8717187e01ac4808aa9146a034c28f91231e0638d471b834304221b2c8a9915923b6469485188db02ce41bc08a90f5223a43dc5bd90a51dd63cd488980ff0dfa312c4848efd0b3a440480b871722463c0c71b821122a6059c53d919b187e24045548a3501a638d41a186cb11b604545bd80ff0dfa312c4848efd21ee444c79a911d1dd643d48ed915920de428c81491a51f1a25b43358551031601cc3a3902f0fbe191435680b3108a35ac6b291bb1306332c693901319821e3c1e58ef1075a18dc8088b6f14ae1c142fb891b025245dc5908d0f217a424c71b82111c6a0d0c36588db222243da849c80d212647ec68991e2a127424c88a8fe521ea10ec1618faf2276321429f8c95225a29aa849d09312cd44061948db907963bc41d6863720222dbc52b85f7182229b4223891b02522c8425590bd17da31d43eb91011b661e3c82b8ebf1fca385c88a8d029d7f3cd44b38f711d7e3f548494ebf994e45da880c80d197644044b38ebf196e321429f8621192a42748bb8f4f1e8a3ce47ec8f830fe63ec480e87f7010e06ac16e87c91b2e20ac60e89d50ffe45b411685ff009a03344968aa30196313a80ecebf136e0e6c7c6901d087542767c68d1d1a4a10ec4db8faf203b105c84250939a2a424c85c5123a33630fc4808aa9146a034c80b871714f638f471f83430422454c0b386cb11b604545bd80ff0dfa312c4848efd224638fc1088a7b1c7a0d0c8cd8c3f12022aa451a80d30d96236c08a8b7b01fe1bf462589090b3a405c38b915302ce3bf487b9113223a3bac87a91db22b241bc8519029234a40bc28f87df0c8a1ab405988451aca46ec4c1863720221c142fb8c1114da407448d83ad16de295c0948b21217a427471e83430d96236c71f821121ee444c79a911d1dd629ec87a91db22b241bc8519029234a332c6938cc10f1e45dc687911b1c7e084471e83430d96236c88890f6a237203488d8d151a3644b403682092151446e665878f12ce445450c8f351982349c8bb8d0f1d1e3a0c1048c532152446c869905920d210ec7c590e6a13b0ca484e8db30f1e415c7068db30f1e440c4cf8ec72442487c81b90ea9d8f267c62982091faa25cc7638ad51fa2441c4b3862521de3b7c5d35103a206259c88a8d02a13b203488089671d7e32dc642853f192a3ce47d8839b08763e2c5118b1514d5448e7788db922460ca2778d19b205e1f7c32286ad016621146b591bb13060f2c1d68b6f14ae04a4778909c9a07340c4b3505780160c6c22c90569dbf44bc44c50db8b961162854c59b12e62e9c763883921b642a2781ca7b205e1f7c32286ad0166211469a8edd070240a478e8d6b1aca34e48dd8983202e3c0c1a1919b187e240416f8aa9146a034c28f86cb11b60aec76f811502ce2dec07f86fd189624248128efd1ea236cc6da8db71b720f2c1d68b6f14ae04a459084ab217a2fb47788c750c6e40443eb85f7182229b4866891b22ea29b44ad8c1113e617dc6da8db706862aa451a80d30d96236c76f816714f604545bd80ff0dfa312c48481411d8a2c5c76a8c051b663bf481290a520520aec817851f0fbe106c322813b1afe37946f38de91bd63bd416281ad184a1b5c2e28be510f21e3c66a915d12b6157460885f720ba38346d9878f208636947dd916f1b4a48647b88967222a340c00591b906361164655905aa2df1b4446a8ec712e648848b788151ce63c7c3628bf70dba48b49138967009a0d54915516f936e440c4b3911b227610e444a800b08a60e9c5fb831b16ce2dac54a882517ce116457b916f1fe248d28b7cda51faa36e46db8d471a720cb45bc8fd301760ad44a2916f0fa6425a82ec80d2202259c40685f72202379c6f2905d0fe63ec475f8d03190a14fc64a9090a2bb231c8ae8e0d245e36946d9878f1bce37947dd8db9209248846898d150876259c7d790691fa229aa824cde91bce37948248d231a3e259c21d91150c4a3ebc91f906914d610e485a83a71fa606ec167504992e63b1c56a8de91bce26dc1908e73102a3c7c13086c5074e2fdc0dd86dd209148be6d9878f1c1a36947ea902f0fbe191409d922f1fa633cc3f08389056a25cc5298ec709e62b540dd8855074e22645bc80e5212a259a917cdb30f1e40bc3ef8645027635246a38d45245e42ac91081f7048e3f8c557899b19ee259c1168fa7227610e41d381bb01ae16ec755872f017632cc07082b4a15733e46d28fd51b661e3c7dd8d471a8a25cc76386d115aa42ac4b98ec715aa1b446d28db30f1e3eec88a9229112a002c85a8bf706361b1422c8e0716323bda914c6251fca) (q (ReplayFast.packedGroup 6 0x451e0a08422a2bf14940b350259896409288cc60b2231481e58b911989c63b928facfd513b620141d3853f1292004433485cd0a5e37128add00522b547567ef91d4a29340148a451099c16442288acfff222940d67f59034a3e73fac8f951df9fb2477a8e3cfd91f463e6c8e386df23e9421e7f58d371cee421a75fd0091d7d48b6707922ca1bb3f6486e4f7b9fea3dea89bcff50009463e7fc8940a4134014614520ba00a22ba8cad005106d491e80284a69ed73ffc1fa4fef9fde167a77fcfef134542fe7f78ab69e1b3fe418c509f9fb621f28c4d0010b25461e7ea8668a3333f545bc50399faa1e4a892cfd514c53b866888af0a3db3fc45be50d7a0021f1a91ecff10e0547967ed84a0a4673fe41684caf9fc20572789ccdf14213fde7fb8028a4733f845684ce19fc21b3a909d0090c6143967fa85fc9e233eec1215237a012256285bcff5033143867ff884ea11f3ffc50d52459fb202c286fcfff0c4d419e7ff8c46a3b33fdc550523b9fee1a828dbcff702593c867f584b4a0e73fac61c507d9fd60a4a825cfeb00c944ce7ec87c899633fac3754ca3994615da6f5cdeb01d543e67f081a6a463402c27c5055a0121e5a84cd009020948967ed8c72a1e33f6c52051e79fb61092822cff90ef9342e7ff8c66a1073f641bd52239ffe094a65acfff0d6533be7ff8480a2f740241fd5229a012215a855cf5b147d42567f7852aa16b4014091523fa00a1a4a824d00b095d48be805805ea123402c5745235a01622d2915cfff10e13c7e7ff803aa0b73fc419751b99fe219ba90ccfeb0e7545be802897ea08734dc52e505d9faa2cc28aeccdf149937967f88a66a2eb3fbc07050cd9fde0c327a8cfef125d43be7c68088a20f3fac45e50eba00a016a90fcfd5042948866b78c5aa2d33dc48b44ec79c4e3fec58951ff99be180c7d88503039e1b7c8e38a1123fe10e2896ce1d2259440e7148ffd124945b67f2916ca02f385c80b50119a4e4042837cfdf20dd47767d891dca2773f9489d512ba01644aa818cfdf206146be7fa91ae9e2b3f9478a513d9fea44f2844d009211132e67ec90129f1336ac7c44f739ee632e27aacff514e23d5433c50f3a00a43ca867ce1d219d41ee709907aa1cf3ec48e34cb7996e12fa834ce1d1f6244b282cd00507b9434e0ce8b2f1551454e2e58748a2d33f9403882e70df13bbe80089929b1b3b5436b8d8d1dde0db41084f059fc226fa76cce1b102a369c77b50c39fc216ea8bcce1b1faa13ac1ae8792a243448446d8a7b04de1b2c38b917921863b644b682c502ce19ac782855122d20842865cf8b1fbe0b0c8654ed994f63b644b69153134142a62218920a23711f4180521d955e345490e4ca58bfe2aa44618900a14322646efcf7f08e2275a64ecfef02853b0e3d683530af23b0c64e8c991bbd3b0e8508ec29db725444f484c51db53b461b481cd1daf0a6c07b8ed7086941fe83f8a7a9e1f10d42a4512194f6448477d519b87c202848cd86991e1e13bc76851b1908a3bce05990478d5a3c2e322902f8fbe362e6c584d7205d427684e81a09e1f11b48cdc7892336060442280b30d5a19143ef8f0f1afe362c26b823516f603fc37e8c4b12120504785519b8302211405986ad0c8a1f7c6c584d7046a2dec07f86fd1896242477d83cb0302211405986ad0c8a1f7c02888db2336411c1c381eb049a2edc2f283f0a08f307c8234f0f8422362c26b823516f603fc37e8c4b1212167478782c5218629ec83f849709ad362e02888db092e466a87ad0f511b61b2c6c583429d6f3adc6be8ef2a1eb3adc6be90f49d6f3624108519ba3360d0a6aec87f1aba16a2861d0c306853bb677691b11d6d3bb66c383429b0b36146bd8ef39d8616747794eb79b0a35ec87a4d859b0a0842772cee51d6d469680e91a50dad407680e8eed194a326479c501d994232dc6024f39988a3bd28bccd8d0685466e6c6919aa13b427476b843501ee0a6c0e691789e3b3c741ba848d1dba34d41c0509d9c7a0d0a65bccb7213a04245958448a13b42745378a31021142760008b4b089132de65b909d00021d74224509d94de10540844cb7821207142244d03a0120cca76ad0c3058a362c6c38831184a2c5c76a8c049b0336047618ef31b1a16741084ebf9ef20d7c3185057a0022eca896cfe50f1544564bd8b37007538d67f786bc9c7b38f471a9028a3f7267c849c74f20813b5e2c1916123763b42820cfdf1f163f548208a62a2b7386c7ea801115be1e4c1ae805a9e0f1e8c2205027a01623ea773cee706513b166cf8da10e5d403e7ec82dca2db3dc409f8d150541428e6c083430d96236c7ec8d7f0422428c8b68b1508753bf60a084230a4a059c77e900f084614940b38ec5162e35fc6c28d89204e36146bf8ef5058a36246668c05184a108c78385250dbe456a813cef51daa301419482c5184a1fcc8ad500f84221674326900f17ca1e3c7758ccb12961fcc1944efb8282108c29281671b863bec6bf82111b8637046df8db90b3a409c8078ed69df73c1477d50a5822a4292894cff314ee44a285ecda71ce6386c40a821507ba45de8a18232a02333741484ef19c4e38b44e4501391fe3e645da5101984a1c8a889cbcf11a23432806c06f097e31148064e379fc21c7271fce3f1c6e40a66988493205209aa87bc9e1187d44764808aa8a0df) (ReplayFast.packedGroup 6 0x41448115357a056335c668914726964b529aacfaf25e94d4e5ec9322a6a33ebc70482f105c24d3e97a90332245363666b8cd11b194d3696e934b9b6642ea9a4cd671ac218dc8c15347a68e336466b8cd125ba45cc6de8dbb1b663ce485d9050a68f3364668902b1dce43ee6db8db520a23ce27facfeb1fea43ea8b3cfeb1f16459a845ccdd1f76422a88cc06f0bda2bd4602880d060e271c4539118a3573f7c7c591aa9e37384c7ec8f1aa437384c7ef921aa68b40148ea51359fbe3ebc89a510d9faa3f7c886520780de17b457a8c05093e481a9a1c06f0bda2bd44068057223149067098fb524814d067b88fe5090a1be28fed0051c1e47f28e0c6091fd64702855ce7b031212248554f1199ba1a041ac8f10a2e33a0423885351bd535b66b689ad0b5a45c299fce7b135a21ec8554ee19cce26b42f08ee0a67b3a044d689391bd54cee66e89ad152a3c42821cf37043a410a99ccd6d018a45c299bcd6d0fb645c299ace7b04be42aa999ce7b008a42aa998ce6713be3b82997ce67100e3b82996ce810eea37aa995ccdd13023c42994ccdd024e3c42993ccdd0b023c42809c2811fb2239c30190129d7f3dbc75f522793da383c91351059c263f7c7db8da71f163f5441785f3154e441419a4ecf9f163f7c3048ecea64b36b47eb8384a2a336b48a853239b5a3f5c0ab53219cfa401c3a6531f9cfa401c17751cd9cfa473298ece7d200e075a98dcfe91c420bea98ccfe91c42079a98bcfe91c42245a780ccf91fbe3c02860cd231fca430298acffd1c52036a989cd291ff607fa988cffb1c4e1c7a987cf711fca2322986cf711fca01c2985cf711fca1302984cf711fca0a82983cf711fca1be2982ce7d200e2ce2981cfdd15693fce7f98e2b0cfd4c067108fe90eb14bfe7f28e1d0cc54bf67f28e1d16e14bee7f1829ca1ff400c87f52f99ffa38a43b352f79ffa38a429152f59f163f7c535504d9fbe4132842cfdf1f164212979cfdf1f160cd2978cfdf1f1619d286cce1b1faa4362977cffb1c4e06a2976ce271ff623927f6ce231fda38b44a252eb9c463fb4716831e99933fcc6648c0e9f03331c2e586b91f013e2603785ed15ea20c49034f339e6626b446c8f88a5d3331c4d684871f013f067f38e1f1f813f0e7f38e1f1f853efe7f38e1f1f7d3b966228af5173a3b92877cd3703122c2c87752e79a6e172c38a90eea5cb34dc22182b921dd4b8e69b89ad11ae43ba970cd3709aa43ba96fcd37033e43ba84eca7b045a42743d1889aa14b29ec852822c9e0f29ec84e8f06a04b10ec81280ff0df945ce10891730f1d47de8fb82109db73b6c10852dd84220db421152db8422167432652d98652252c3b585c49dd70ca44a589271dd54b5e194876b02cd47461c091d1136d466e1c089b72336109c3fa501fa03e0e0283fc381084e0e628b0c493009a260c52b4f0f89260f2c8b08f0ea3e3124c02691611121445e88b8492a24f449c2494ef3879617fc7798c0100d5458e1e5804d22c615228cec3cb0b063c3a765cecb079546c68d883ad07953b5e0ce82b51dae4672823d04705be0672785c2b523e23c2a8edc34312ce476c83f5155868645540ac52d58f1e050443c52d380861e3a8cbd1970a3146f6066891b237a26a2810d02101993b4646185fea23723540438ed122354b4646a80871b16318c28f52cf91aa318c069502fa05e106c46a51a7810e469c6c552cd964209aa8ddd1bb04d54b2e026858311214b260268a9714ad3436477870d1a194b1e47783baa58b23bc4f54f578e0211947ab52c38e0200ba74ac18913f23a52724c1890d0639228e1c1892385381e0c485ab1c0d4b060c487faa57f062464952bd8312314295dc5cb0462392295cc5cb0296381a651c5cb1736328a7bfc5cb12863dfa95bc5cb02494ad62e58c8ca567172c52752b18b9611da957c5cb07c54ab62e58528a557110c1c18154a553110c22b8e489f4b110c0478fa4a54f110c3d58ca2a54b110c0788f7ea547110c1ff52a188860b6a94fc44314914a762218962a537110c60c529988860bfa94bcbbd160a343294acbbd0c394a4e5de880ea5231a044d58e069b8b1a0432e8dc4a51f1a041018f7ea44311c40139220a51b11c43858e94a51711c42db81549e2711c41ef8f12a51311c44a48dc4a50f11c44bb8ca2a50b11c431a528388e20902940c47103e149fe238810ca4fb11c45b5527b88e221a293cc4710bd149de238851ca2bb1f74218915c99b71f7416b8cdaa4eb1f744ab52738fba181a938c7dd0fa149be388873719b540463888aef202149b6388895ea4d7252c1838390a4d3252c29285c4a4cf252c5f28eea9d873014406849f03594406602880d22023b0a932c9ad16063a52931c9ad001e3922930c9ad172a3e9292fc9ad0d8a381a92ec9ad0646371292dc9ad10023dfa92cc9ad1405495e4d68564a4ab26b41035253935a20927b9c8a51ee549461df8f56a49f0acc686524d8bee3432925caff22b949260bd9010a167276480850a78e0a404277cc5892441414e54e9220a05b065c74a50ed87863a52672c5fb1d29426e06781549e7f29f4724521789b63e927a9cac11c0d41e62548f12a42330ac789520d84163712868c7871b8943265b68dc4a18b025c65150b18efe3dfa840ca4317d9480e61688f2a21709145b75205946a034a90aca810cd5)))) (q (q (ReplayFast.packedGroup 6 0x26f482e4f73869e488a6a8c7f91aa231747ba8f72a7f338343e785c12332423c9fbd0610be14fd69fa901ea7af33149eb53f5964a2eac98d53f3a06e4bf29f8cf791a9a14dc4338f72a7df3e1c08d908aa7cb4f9480f53ed8aea43b29f5c1cf25f94fa68e78f111f3244b29f3ce0b22594f9627a861b26354f8e9df9132a7c34c1c7a3924ca7bf3ebc89653dd8be6487a9edc0a9037a0f9c77053d99a2a3d9c98653139ce64c4a9ebcf2f1276429a9eac5d323a54f4e6958d2924454f468e585a322893c9e7939304a79f0c8492353cda39e4bfa9e5d2ff2066409a9e4d2f3278f464c88353c5a32a43f48134f499822348465e8f4926194f0e05d921ea3ab308c8ea53c1a48a4efe7d19098a77b18fc2398aa326c54eee45f90b4a7731ddc9dbcf27198a429a9dacd511ee53d267a490a6a7674c3468d91c522c94c6e98d901aa76345cc66593989dc33ae4810931b9ab64062982ccc517e2429a6c2cd15155e4c2a74ed01920294d4e6a688bf20e14d0e7618c9b193e32849a15301a5ba47148984e1fa376445a712cd1702b641728b8cf3b22e14ae699d8c8b224949067c58fbb1b4e28141cb933b264e490464592b912264492813c2f125e14c0e73b808525cd3c6e6de8dbb24b54bb663890f8a62b1f3c892532f8c4a4bfa710cdb71b6a3dfa87dd26921f63baa722cb3b25e1361e6688cd722e63b9a711c485261139fe6b58d31237638bc78753739c0a37ec7da8a051dee004478b93671bf63ed45028e051dee004485792f31c9641842f892a1191649648fd921b05e24dcc86d889921722a642378b3b0d36379c7338e7f1c46361c7228e21265e392c7508e991ce2437c1d289d520ad4cbe9978b1d0d524c547ea92ed1f0a012c78d53159ed638a498a85c125114c56940907724f63adc98a4e219b0e37ec7da90af25e6392c94f8f17250a38847478e8325124cbc58e824b0d524c0c65c83cf204d388671190771c423fbc7228e251b0e387c6fd8fb5215e4bcc725920125424a7c8c58f17250a4a048b5927b24ee4c049a98e4b25424a047018dff1cce36fc9468e9d1ce237ac7d284191e264be40308c3320ad4d4e9a9900f1b0a4cbc12593051c4a388c12586a926354c0683b8fef1c964a14940916b24f649dc7da8e67197244cc83e8fa3260236fc1e7928d239a3a647388d0320ad4c0672592f726464c04982824b1b0a3b8273fcdfb1f6a42bc9798e4b0be24a7c78b9259250245ac83b927b24ee380c6ff8e6724b63b4c6d18dbd1cfe39ec73e8e851d163a047d2932f1f0a2c7412586a925da4c5498d8cb926464c0497b840d1fdd3ade6df928ca6074a149818f8508323adc8225303a01e2f64813cddd263e3be275bc7e91e2537ae79d8e8108860c4c6f54d859d124322980cc9d260246da98dcf850832411498d89b11fde4bda98dcc9d26023fda98ad0df1ed60fa498a931b1fdd36066c08d851d6e496a850d11f204a36046c28eb71f6a28148fd921b1dee379c850534ba132438c82c5271a28e49c46c1902b24d24b545cf934aa4e34b6c8fb92671b662e7c77353138f0a482293ac2c3162a49a48804cc9a34e44744048ecb097a4484919d14d228944de8e991372466155c1f29275199135c665d8d210af623348f1815b20ba3044557930b1eca3d747b48f711ae24c4c441823908c249c494a8d49258e478c4f98f35192e493400f923d204e05f49818246a467474c89b855724654ebe8b98ee6a75b1a3457d834120fa44f44d98ee29e4b4b6c8fb8db31dcd362e7928d8aa75739640c88bd326394ea641581d9162a3ed470493a507e64ea29ceceed236646948ed939d270e43d48288f391b064eac81f911ea7574b6c8f18cbb1e6a3dc48888ee71b6647dc2bd8aaf2616444c2f753a9a0623e4422293a7a3ae3c129d2ce090e9e3ed458a92f52352403a9abd2dd26ad4e7e9cf9030a32f465c83f53a3a23a3c2c0a891a699df1e9467751139a86352488953a1a146180c9cfd28708894e76815903f223e38fc96d539b9b524cea90ad02b242a44c49cc8db322e54e6696e90baa72f35349265395a29a4814967800d21a54e3696e938ca72738249c8cfb721094e3e8fb92db19963b9a9c6ceeb2706499a9c5ce0d1f6e432a9c4d15f18de4b4c66592d6a70f326c64f9385988a3e229c1cccb22e546c687b91b1223a481489053819592410a9bfcf7d20854df649d8cc509d14dee05d91989d8318dc7605379a3764b2a9bbd14726eb40fc88f4d839afe40746c18c9b193e3e229b9c0111e2e226493b93599f0636cc9b8d00f26a64dba840d0b900b2478a6b4cf5d268212140c3927321f13fce73f8ff2a3b326cc8ec5349a69235a46b38d61210246d47428e8b232d4d5e9338eeb1b6645ca66cccd919ae4d5c9b88cd11b663b9c6dd8cd925b64d5c9ac53719b0647da6c6c26f23661c5c89c8d8ca6df3e0c8994ed59daa360c931536da03e4d869b0901aa6bf3344773935f19b2335c96990bb1daa360c8aa91730e2e44e29b5d35f19ae4b4c933926922e63b549b4d13122aa4d729b3cdab1b5a403a9b2cd671ac24d8e8108eb926c33a0c80c4d839b124d629a6d34d22e544068808d83101a20c40d64d839afa360c77a535f9e0e268476d913123d347a49aec71723894d6e2cd8603224a3c6480752419f06384c6d490312482228c393933aa6b3) (q (ReplayFast.packedGroup 6 0x3bd49c38f831f76478c68a936f201e3fe43ff8fd71b2e20ac6cc90a51bd612145aa8d69207e447c8fb8ce9291e49e489791e32002441c3ce9333242e37bca36898525f63a347458eaf25163b52a47d27320dd521e1889487224952366658d0d207e360c88f92d52055522e6d383b70ee63bdaa44cda706225214a43d0db1f62002c89154858be63bdaa03d4070015520e2f987ff217e424473990eb16522b747358feca8ff398487f5481a25e3e5c92f8e771daa314c1be872f250e395ca3c547d9e2e462ca3e90dd29021ffc8568d971b32106439791070f3a4ccc76a92170cb637fca3f5481a01e3e8ca3d8ed518a60df4953547f9fda1b6aa3ed13319723e846cb8d9924be1cbc8258e771cae3b52a3bd47719713bce6b482291de551ee73b879d21dd51e635594779b32412aa36d1e316aa121468a8f710e5e400c8898a9f1a92091a6b4c4851a2a4c1c6b485ef1e8649b48e9527395f20634939926d21f23d0c8e95377a366519c6c1937724d1519ea339266a73b518c9ce8ccb1a1a360c8d9902b25aa40fc88f539da8c64e7471f91b328da40bc8d2912121ea3bb4a34937528963ce477a94710736390a91eccb91b3241f2686cccb2366391a995ce0726554b1e0a882e9194545764159146a8eb382c7d882e11056448ca39d1a3201d51c63f98da91f06382c7d88e1d1f161d3c9fc88a3215e4614a2e933b190a3a04270913b19c94e768af91b326ed51b6a3691b3234a476c8f18d1721ea3bb4817939d28e23f446bf8c450736390ca39857b1c8d51ce6bf9375188a32ec79a94691ee2478c68b903f223e47dc0ad94731f763e0c7c58fb51c121d3c9fc91851d0242342a18da9114651742228c4519365104664912121ea3fc4a3a8e771cf23b54876820906fa07a48e0928b0d822bac5e59333267a485aa3acff123c635fc776944119923e2c704874f27f2228c222903f223e47dc5578da91f063eec6228f351ee2448492f947519f6372c9d28fd7183a20ac77990a528c2061c1d8915d258e34343f18091247951d68f18aaf20ee5174856925524be1b6c20388611fda0544a3790bf1fae20ac7fe915d214a061ca3054739c4a444c62054719dea512c71f9468a67b3cec99e523d803e48f2740ce7b1d02485aa11ce73284550e66d48beb12ea2beca1c546f82a20ba49435375a6ea5152a36d1b3234a43d43fb86e1188a3e24903902b19a640fc88f92d4a8d74194a2a5469a056519e9ba92daa8cb38249f6cb150e9e40c29fccb152061391e83291f69c8740fc812545d9cda399c92f5463a8c651746d99455287e447a6f3cc2326a948b6916917c9bd3311490351839f0a0a3489950a19a624582a2ed1b3207e447c8d290f51dda444479c944b205638fc96d54619eba4d028a3c4011e0944d66bf8b152269504e58a8e090c061d3ca098cb8a8c7511c8d9944528c640fc88f914728c246cc81f911f1a4e40bc6d387cf1c1a51048d290f51dda478c140945d050246cc81f911f205e369c3e78e0d28820edc8cc90a11916004478b918305021f3c6d38e0d076e466483085f100223c5c44c912f191640fc8509121288246946f48de71c86391c9fc8d7f199a43d429985cf240d4fe666483d513aa32e49fc8ddd1bb6419c397857527d9460e6c08c45202627542998cc8a8bb38fc96d902b28963ce477a8f351982239ca279125204a08cc689906b21ce476ca2e9183222617ba8c1cf6523c6344c6608f351a4e46c498382c71a8635246988d5f1aca34d476e924d0c6e458425591832369518e6d99455287e447aa30d26724d2360c96d5161a5921cb49668e2f22c135766ae833710fe355c8e98f7b1ef23ae47428ebaa8bf0df4943545d9c1a0a043e788e7224a22648eb860323c63f8c24290a51f561004a16935aa8b74cfc93054599aa63564928545783ca40629f6cea524c94fe63e78da71c1a0edc8cc90610be24fe49f690dea8ab3b9c8a392db2176360aa0ecfb52839514e983945191524c22a27c8e71c1a3ed48fd544d9c1a3d647b290cb22c9512e9c39050a8930a0447390131e324492a23d1b31e45511687a8eed23664694a2194452056333481f8ec3223e3bd46bf92daa88b46cc8d294431b6642ec8a3943f223d510e9c39100a883419466c502f901212f48a6902f259e44748908ecb19b2447c8d9903ea87f46cc81f543d80aa3e8c7c28ec7267150ee270933aa8733ffc4ea8f83211550de8c292f2a86b26d4a19cd4f208550c61cf90a6a85f385c3e790e7206e4662a16cf911e0950ae7d890e723464372a14ca0525e54dfe6a7937ea27f44fc86e520f9c2e41a41ea920ea81b3e9ca065427940a41ec34d9124a84b4cec4515423831e1aa482c5421a3f241629fed3fd20d1507e7a38f45249950765029040a8373fe489e51799db245dc82c515ba52642ca9b9ca051c364dcc8ad917925e950667b39306a82f24ec7979010a82b40ec97a5021a03240828bcca990d3648248bb9038a2b7383c84690af072a00448ad91792411504e8d49030a7c342e47b888cd182241745a389af27c14d8680f840f0d464d828b4cd1b1eca45a2a08c9751b52422aa07cf99267550361709122a817407c3de8731263550264b89018a7a345349e89204a80f436c89254059e2e4dbaa01ce7128033f146b653ff950a3b42788cf110b5d4ff6835932aa7f7) (ReplayFast.packedGroup 6 0x52f44cf8da71c1a3f448aa8717238a3bec7498e911d1e3a247168e291c4e370c8f18311290e47ec89294b1130a459444c8c8b002208cc7af8b551a2614cc93e9077215a462c8359143258241bc8a2912d200217cc75e879d24c60df482589d5290552f68e48f711a2a52f48f18d151ee230440c9944b1dea267c6d38e0d194e3f4479a8c9b0a663d948a285f3243e226464580110466436c897927924fa42b475e86db0f3a34446fa8e0324c64934a2f8265029e20ac837930725f637ac8008fdb28f952f68b28f8b0e9e40c4a2794151146111485791851fb61dcc8568011142e518490f8dd11fe2215441591cb250e52f484b8fe912b6344473b924d24c626bc1bc851527fe425284bc27d212e20ac94391d71f0a021492292630382398c66b92390c723e3c7a95097a1a650c4773917301aa425aa62d463240a4474a5590f71a6a465aa61cf5f298552fe1cb828126bd52261ea8e0d1dd25222a08cf83282152f6a5790a121ed530e5aa906ea983518c902911d101212f48a694ab268e32a46558ca71fa2370c6e08db91b7e455438b918128963bd48e2913119363bec7498e911c5a389c9999491205e478c68b90630fee0e6c773914522ca45cc704874f2062056c451908d215a150ca6088cd18220cdca618e091b863704a258ef50e9e40c48c28a17215e32148468bf30a86478c68b8e8f1d1252f47f88afb031e2c1c82e8fdb297e44b2a61d1c929722abc6c28e25260e3fc47a58ebd23e60d047fc90d323a60c0c6b854c1a956518c902911d21ee34d48cb54bfa1221ffc5538cb91b323c82a5ece091b863704a258ef50e9e40c48578c85211a2fcc1ca8543088a4a1445190ad1d263a447478e2d1c4e478c75e91f30f3a2ca409989d518661ffc93194bd1d1e3a242c2835d25fe424473990eaa97b4a1c41580352642448c4c2928aa9770b1c1aa93aea97315ec27293aea96f39cc2a290eaa96b3e147ec828d235552ce7838edaa963382c77d911f1ba23ba4a069475190a3e44854915ca32f3a447478e891a62357c6b29197221552be7488e8f1d1212ac69a91b522c3357c6b28e9ca66738fca319205223a4d1c40484bd229a4ccca5591551b7236fc8b05325a4ee475c99254ad9cf2497a8b0c71722724e32699cd3322c152aea319205223a35ac7655451890a51449a054a9905651baa53cff9223a12f4204869d1da2434c60e94a59f0a4912a02cda912ea5012a51c74f25e9361e30190e7234632e2a02cf83280a4ca29a3c809097a45349a38ecb1b82370c79c944b2302455438b544ba89632848285347a68e44c48e291550e2d4ccea319205223a40bc40484bd229a326464d91550e2e3f4407489cf17de45148c094431c1a369c2f993331d9637046e18e271c5a3a447498efb2896471477a9165133e1d3c90f8c8b002242b4857918b1d7a413459491f2a6671c5c66c91c5226245949998d86a30340ac8c08cd11996471476591311b7e45caa50d1d719c20dc466bd27b23ae4a1c6708e6326314e763908da7159a4e72a36ce0d28d946068c08ecb19ae4714898934ca30336e489c9398a667267c9994d87a24e361c6de8dbb2301449e6db8db52303512c77a52038e9e5252885d10b240646047179126a3e718248f991c11da952367d78e0b1b7a36ec0e7944b22463bd4005874f230a52529a6d34d20555246a208ecb20ca3beaa3fc94f102a2154a3f90c4a8c7518ca488e3f291950566d385f3105e505490f549f94da41c2a4acfaf292952368d9903f223e52346688ccf21ea3bb481792db2056512c79c8ef50a06527ca218e0d1b4e3f440748bef199240942f9874f243e0044857904d03d200cc814548f82da523aa2fcc5328bd40f681e907ca93f3bb48888f38a93b3184842949ba11a4b7a7abcd531ab23d5aa48d1b31c7e5242976cf61086e4bb2a4cc9750a5e503aa4ad49526a9525e97a9495871e4bc2a49d0fd25e1503e77b921b281e322a992d0c31e0a03449925491a34a518c87a8eed28d2512c79c94911dda43d48d2946928963bd44cf8f3929263bb487a91a528d2512c5f78f38a927390c3a782c31c1a40bc9ba8da9288203a466485f3243e0044857904d03d200cc8145491939e510a9d6c4b1275951b61618faf23f54cce3a78f8b1b4e38342f98721243e322c0088233215e432c8268f9528ba33a60f480331dba3922a47cfaf208135a66d48f8717324cea849c99f1c1a3f445f78e431f5e424a9cec5f31366487c9538010a8c7518c9ce91b329194e76a319377273a38fc8d9902f1ad2382c7d891a5224243d477691e328824dd4a348f831b521fcca21944b1e723bd4473899f28e24ae48928e4312ea138444c8c8b002208cc93e9077250242b478b906b22864b048079133224641a489d8c1d1b32261488194830a6633226b4d1b3205e476c8f18d15234a448487a8eed28824dd4a348ecb1f0636a49c39443289638341cb8f391dea239c4cf944f257244947218ffb17322264645801121b63d948238f1723163cc42998cc90be6329c6558d691f5642942428b55291e3eac8528ce9207e447a674d1e316aa12148fb8ce91e6a478c68a8f7122262a7c6a48d45048d523e983818707624b1466d906f200251e465c8ff918663bca6b4d44119923bb487a91a528963ce48908ecb1732411c798918b1e2e3d942708ffb1e6a))) (q (q (ReplayFast.packedGroup 6 0x51a48d2903f26ea512ca21911f1f763e0c8938f391a2e47dca638e431f163ed458a874f1c12428c45190af230a321450b8e8129524e94899882b214a4cf493087f7199243743ff933f1d2e41a4a64d4c923b54cfe9328e31267d52a66b594af1d96447490294831a1a46cca638e431c124694a349375224e1d3c8518445162a40fc88f91f72172345ca318cbf182223347ec8fdb1dfa3894a6591db05da3c2ca308cc929524292a63cd6b295e3b2c88e920523663bb487a946928960e6c79c54bd9ad652bc765911d240a43d47769377236651a48d2944b2886273c79c54839ad652bc765911d240a43d47769463290652f48d991a5207e447c96d902b28963ce477a8f3519864904a638db328aa349ca3e94431b4e239c2cd82811c1a513c0369025290e476c68d917ea8fb35aca578ecb223a481488f8db328aa3bb4a3e8f38a98f35aca578ecb223a481477690f5236640fc88f92db2056512c77a91a5290634347738da9298e390ca668d6b295e3b2c88e9205297a46cca638e43207e447c96d8d0d1dce47dc9208c11119a518c77690f52056512c79c8cc31dea520ca67918d28c5533e704874f28e2428c8ed84450af6348489794cb1e160ba45298ba71fc6211c9838f5d21495336a218397289d532e0a285b920b953262bd9460a98f35aca578ecb223a4814a5e91b3207e447c96d8d0d1dce520c92094631dda43d4815944b1e72330c79a8ef5234a531c81f911f1ad652bc765911d240a3bb487a92db2056512c1cd8f38a98f510c4738cd723b63dc468d917e99af0e5c7c18e17212e4ffa84acfab1a1d4ffe7d8913aa12f36a4005889521b64cec3938ef6a483530474186371abe4052a5ed4831ad652bc765911d240a43d477691b3234a40fc88f92db2056512c79c8ef5297a49046d9945528fa510c6d38281212e35aca578ecb223a48148d9903f1c1a0a044738da70a064494119906b21ce476ca248ff9223e36cca2a8f2d205e0cdca318d1b29824ffc7c29047127600348e98f7b0a663de466487ff1aca4d8a9ffcff919160a044738da71e5a349c6618f35205e0cdc9ad8f951f2e3e6c7dc8d43249a33ec92f8833210239e48948ee1208e3de449d800d23a5425ea279024a48335aca578ecb223a48148d9903f1dda43d488f92db2056512c79c91a52482383470494430736390a920cd6b295e3b2c88e9205236640fc88f92db1a1a3b9c6d494831f063eeca318eed21ea40aca258f3919863cd477a91a5205e49046d48f831ad652bc765911d240a3bb487a944b1dea3ce481783370736510c473899f072e4ae48928ffb0e4e13845cc83d90022411c78b918b001a3cc429994c1199237ac91e52419c863e2c7da874f28e2428c8ed88a3215e46147b8945d1d02499473c84e11ea6490467d94431a42350c926547d9ad652bc765911d240a44426f5cff90ffe474c7bc8ee0a97b4634a31548f872e239c7c193272676436c0e591871c073654807522d9b2e403a687c82b201d4cce2bd8e24a05f12ac6b291bf205d520ea318d6b295e3b2c88e92051dda43d4a4191b3207e447c96d902b28963ce46618f351dea499c99991a51d1a53047458e830956350c6a48d5f1a6a405480d863701d23324a408db30a0601b4a2a8d27139e4934a218d0f1b4e1c842f9921f11320044119912f215e450c91690250e9e2e9c8268209006640a2916cd1b1a3e48b48ed5481855a44749028eed21ea4b6c815944b1e723ca477a91b3234a4e1c68691f71dce36a4a408e431c121d3c30489cf2886267c2f9921f282a322c0088f591f5e3ea48c591db214a47cc54786611ff2420aa41cd6b295e3b2c88e9205236640fc88f92db2056499ca418e031ad652bc765911d240a46cc88f8db328aa349c77690f528963bd428194631e72330c79a91a50956350c6a48d651a6a3b7480c91bf203e03a49268cc91a1e523c88e92051dda43d4a258bef1e71523e812874f0c12273ca218da70be6487ca47801123b642bc69194bc9c0735aca578ecb223a48148d9903f223e4b6c6868ee71b5247dc77690f52056512c77a8f39234a35948b091bf1cf2138460880e91992380c6b594af1d9644749028eed21ea40fc88f92db2056512c5f78f389c07390c704874f0c12273ca21899f0be6505490f940f1f363d647d78fa919163f6c8ed90a51ada095c805930ea90740bc25551299916413c44c927f21ca44a485b54bda09a1aa48be5481a23a481477690f528962fbc79c54c5a23a481477690f525b640aca258ef5236634347738fbb1b52531488e92051dda43d4a258bef1e7153167218f8b1c121d3c304925f114618644f2920325ea23d47d492faa98340bc25554ab9f5e4212817cd351dba46d2999d18d28c738fca319205223a4ccca48902f23c6202425e914d295636fc6e08dc31c4e38b47478e911d263bec88f93471932326c8aa871723024714a258ef529823e547da8fb11f5645948e48dd11a260e6ca218e0d1b4e239c4cf94c5182251842998fdb228a44942f988991916004493c90ad23164bec36d8df529015316902911d21ee34d48cb54c1a956370c6e09463240a44746dc8dbf101212f48a691550e2e4604a258ef5238a44c49a38f3519323bec88f8e931d223a3c7448e2d1c4e4ccca48902f23c63f446538ca92982510c7068da7133e53140c98c1112b6) (ReplayFast.packedGroup 6 0x322c00890db24a6496499d8f1723163fec84a90a5267a12148c692731f2e517496289d529ca046c1a88d99251a41f47198fbeaa073a7c66455019a9a1d2c85a4e9fa3664dd41cb8da5289e14cc7214ef3872e3694299946d1c854b1696291f7207e447a962d1b1258a0d5485052c596aa12147b28d131fd63b2c98383b1258a41bc800947919723fe46198ef31b1549ce7fd8feb1f063eec9b790dd1b16275497792731d3e3efc7c69216a4e72d546898f83201e4dbc7eb8d991ff2441c80092732985523e1cb8da511ce3ec4a478fb11f060e5c6d288e70be6040c4cf91252572322c008823324b23c5c83590dd20d23a6c977548fa41e53aca478e9b1916004492c8f1726de43744ea918d25dd53fe1cb8da5289d53f6a338eed21ea533ca258ef523664ddc9ba8bef1c8653c48ed8d151ee2518c6618f3529da444c2f754d59f5e5352a7dce131f1617cc4098553098e432c3a788a3088a42bc92f912f25064cc43978e2f21fd53e6857801129ef267c90f54f59c763c22a79ce391e1153c66d280e528d953ae4cf9038a9df07647d49496a9db487483291f6a80f385c4cf94072819519ea3394ed28ce333c6658809097a45348fb91550e2e53bc902911d23024714a2194eb0e2e47148c09131199e510c66e89cf271953be6869466a9db34349029347223953ae1cd90631f6a459289fd13f0b5d53a60a88efea9cf054471a54e58356275465c4d959b2e365416754679ad6519c902911d21ee3b2c69a9196a96752cc63754e382a20ba477f54e195f627545af9066a9bf30748ec54dd8ae22d0c9115141a40a434c8a691412289519e8908eed21ea533ca258f39236651047658c992886519ca318cc31e6a326c77a93751f763e0ca6e8eed21ea533ca258f3928ce46cc9ba8f831f764484a208ecb1932510c64d8ef528c6537c8c69462a9bf51f48ed8fd107361fdc7218cc91f163ed43a78e0925ea228c222908d230a494c8979279250a150c2288a171d02537c7b88d1719863cd48898c40a9bf537c7da8e090e9e4bd44519255088a3e2c7dd8cc31fb62fac6e4945d25d6538494090771a2e532c7128f0b27463fc4174946f1dfe307488154e1a3ee40fc88f54dfa74a4dbc86e8c1d105636546cc87ff13aa4cf497d932124c2478499f8fcb1f7e3b540f4909b220e151432d91eca9bb42e46d48fd107361fdc7218cc91f163ed43a794711c124fe48ed88a3215e4614a46945d1d0213849948fdb29823c2c6908f71207e447c8fb94cb22263102a6dc54320964704a6cc0331e7d535e59b905c9d9f4614767908500664aeaa6ad1232043002c64291851d9e421401992a8a98338243a793f9211a150c22288a30c5e51bc01a91f2a0bf382497a4f119b523e0c5cc8f1120bd35566798e46a8fb4dd47c18fbb28823ec470587f31fa20e6c3fb94751c8633247c59203114642bc8c2933d190a285c740921720d24dbc86e89f11d2e4cfaa02cbeb2809531e45194ad291950164ea9404a99b345c55794a98af64c1aa67d1b328d1519e64c91b328ce52f44e79442a91b228c857918528ba3a0481650b7a16e439439a8ee2a97b46cca3454839ad652bc765911d240a3bb487a9483217252f46d991b3234a40fc88f92db28aa40aca258f391dea5234a6794432952534c8128d131e6a518c66292411a4e45faa54cd6b295e3b2c88e92052366469481594cf28863bb487a944b1e7240fca31926701d23324a548d151a26476ca689024a953490477690f528963ce479a8cc51a4e45faa46cd6b295e3b2c88e92051dda43d4815944b1dea3ce46d991b3207e447ca2a91a52172518ca4694a9288653348ed8d15205e36cc81f911f28aa3cd46628d2722fd52368178db31ad652bc765911d240a46cc81f911f28aa3bb487a902b28963ce479a9463198a349c8d2926701d233244e79443291a40bc6628d2702da476c68a917ea91b2fbc812948d23b634548bf54bda90642e46b594af1d96447490290f51dda518ca5e8e0d298e4904686947d236651a48d293752896449c6d283971e72267c473944f1e6a330c8928e430466344c83593ff23b63dc48bf54c7a90652f470690b91ad652bc765911d240a43d4776902f0326206c60883371a1a51f48d99469234a40fc9ba944b223e3e0c8938da5072e3ce48fb899f11ce513c89292b91c86322c00882331ff6344c92c8f1720d6531c8ed8aaf1eca4c24983835519ce35547dc8fab214a53045aa94c31d9216846ba9020a9a70a043018e0d00da140c7da944f0e9e432c6f98445225e3c4c758872ea9a305b4a4654cfa23a481477690f52056512ca548f38a99b239c70682810a06361c89a90e723fe4094005843921b64a0481c8ab10a6653266648c33098e4be2a54d11d240a44426aacd131f063f649b7900f105642945aa94c31d9243e42998cab195235542d08f43226e362aa63cfb120d24dbc74d8bc325de14cc86e8cc8a8fb3044a4194bd217235aca578ecb223a481487a8eed1a1a4ddc8d99469234a40fc9ba944b223e449c6d28f3923ee48748ed80e5212552f6a4190b91ad652bc765911d240a52f4a3e92411a1a30448d99469234a40fc9ba9443223e3e0c8938d17298e52a48fb8e43274a1d3c704882b214642948578c8527fe5322a3ed02f182252f4a4190b91ad652bc765911d240a43d47768d0d2366)) (q (ReplayFast.packedGroup 6 0x354c77690f528963bd48908f35232e3a0492890b926ea51c41cd8e42a4a3476c7b8839b1952390c92893a51eba20ac8525481a886239c1cb8e0d133e4ae47fd8b99208e00347988d569a77447490291b329da42e4a07903f223e34eca20919701d23324a408e6d1cd2399ca6254eda81e44749028d0d2366510477690f5297a512c77a9375232e518ca76937728fa3bcc8ed94ff1ee23cd47b28ca928b151f688e920529da4ddc8d9940f207e447c8fb8d0d288246c477690f5297a512c77a937528c6330c64c9197119a520ca21947d23b615ec8d78e2517d62cdc699540fa23a481468691b328823bb487a94bd28963bd49ba912128c6330c79a9197281e4ddc7c18d551b4a239c1cb9097223a4814a3191b31a1a51049ba8eed21ea52f4a258ef5281e4ddc6aa8ef323b634541cb88e71b4a3e0c8cb8c110326520c706899f289e3a7c89292b91c8600447b28f17195632a484a90a5090a2d54a3094c328a24c247a18ce71c8d425e85c8e0d133e513c84b91252572390c44c801121b61c9c4ba83d90afa138478b918b29e23e0c7dd9506a9e3476c7b88d1b22fd53fea7f8e42a4df49bc36c548f955e391a7a1cffb23620cdc40d8ec921f216847a19137208e046c8504ef39c2e3bcca478cc89aab44749028d0d23664dd4a0793771f063eec77690f5297a512c77a91211932510c6aa911d240a3434a5e8c99288646cc9ba940f26ee510477690f528963bd4a31919728fa476c8d794f1119a330c7ed93fb1e16304468b9461214a0e6c72181d91056424aa78c7f71991355685c8da91d020e6c7218f8b1f6a38243a793f92877228ca1d948c9d0334348d993751b523e0c7dd8eed21ea52f4a258ef528824484a318cc31e6a465c60888cd1fb61fcc6e591db1ee234841cd8e431f162c547da8e090e9e4fe44518445230a531ca46945d1d0237d467d924d0d2a41743fb8fd31aaa3324983930b1eba402c8528d6d10563f2ca2f8ed2a35f304468b8f830736390c9d2882b214a51842bd906523ed424e0d58e0928de11149fc53fb9a2e05149fd547da23a481489090f528f9503e88e92051a1a46cca2091b11dda43d4a5e944b1dea4dd464c9197055a520c79480e91992273ca218da50e4253b485c85f31c1a267c90f8899191600448979279250642bca078da501ca424aa07d1db1ece503c88e920523b63d9c85c85f31a1a52f48d98e0d1dda43d4a258ef50e424dd46d2899f243e00448578c8b209e22649419279225e3ca47dd944123620ab47ed8dcb1b8e14bc5f78e430e9e467ca77904d25f61aa40f48033174e3c2493190ff28de3f5c8418ff9025646bc823540f9ad22fbc8238e430e9e53bc826940f25f61aa40f48975174e3c2487f81af025651bc7eb9082a9db447490294bd2366465c64c89cf28863044a768d0d23663bb487a94bd28963bd49ba94f117de390aa76d4ed23b533a67c587211c1a267c8928c8b002208cc857874f28ba33a48265197a32e34d4a335197a68e44749028eed21ea533ca86d44b1e714ece7ef8f652765519ea338cd1236254348cb8ecaaa1b519c88e92051a194d3e70682c30e9e3ebc9a754679ad6519aa85c99f1b4e3834473912504664b048a1801123163c5c64590ad20c23a4c7488e890be6542c8488ef19d263a447398ef10f3a3cfc2a2891d21d5542e3ff908719723cfc6cc875f2095519ea339205223a3b2c69a911d232e43da9fbc8e713aa4fda8e8d2531d263a447448e2d1c5237948488e351b3203249d28cb91daa3e8c7c2881922173f0c97153f78206419c9fb94ea9b870b0c5f791649b83202425e914d224e4d7c7658dc11b86506ea258ef4a9f7487ca6cc01120c242bc82681e929b153f67eb8a5929f94cc62a98e0d129e1d3c9aa88a3209e46148578faf1f16153c70e8d7d1fb637d49988e5129f6394c1708ee9267a198490b908328363ccaa7eced113664a1aa33d46328ce3bb487a94cf28963bd4a7e910b23a2239c85c8da72366510489093751f763e0c706899f289e4ae484b91251c861c9c4ba83d90afa138444c801121b644bc93c8f1723164254a8392fb2a123b7494655099cda39a40525507a5064a0483b912f1f6241a48078d97183a36648818eff2a064a3471d8e810a6637bc66484f3220e027487f55039cda39a427951d1a3660e5c9ba510ba6ee442ca338eed21ea533ca258ef5236653f44cf8e0d26ea3eec85c8da722422fbc72182c3233e47ec8928f9911324ae42708edd251954164cf8e0d2172369c7c582c30e9e0b3c30c912f24be226458c921ea0ff3e8c99d510ba8ce46cc9ba80e523b614bc7ed94cf29fa510477690f528963bd469a91b12906519c79a9463198642e47b38bef1c861d3c161899f1c1a369c6988d651dba428488591bf20fe541469191d1102a4434a7c9503205154167b891130bde4c328cfce691cda3e2c3a7945d0c3213ca962c74f0586267c7068da7102a443486c94f91132413417e8ed2aa070bf4826507fa0fe46fc7ea900b131a16348e891bd049642f2a7ed4671dda43d4a67944b1dea53f48d994412a06519c70694632906519c8d994411dda43d4a67944b1dea448476594fd26ea53fc7218ca919563e0c1cb8da51f76239ca4791db1eca4b149ba94ff1c863dc46898f83072e36944738cc31e6a3fc44cf92b91ff6467a962d4eb1132) (ReplayFast.packedGroup 6 0x45948ec940f101212f48a6935f1b8632648aa871723023704a769463232e520c8908ecb1df6447c7138e0d1c524fdc473949121ee1c5c6738ceb2962344c6618f3510363d7c5aa90f91e7a45faa58cdd129620d5485054b19f5652c48e451219aa6349ca318f351986344c8bf5477a28a51dc9af8ecb1df647142999164a8ef1c5c6dc8ecb19b247142999164a3b3503c40484bd229a4d7c7658dc31932455438b91811b8253b47138e0d1c524fdca3194912366481487b9197290632a48ec940f101212f48a6935f1d96370ca768c9922aa1c5c8c08dc12922465c608946327ae354c95e91c91f62202425e914d22aa52448d988e728c6344c7138e0d1c524fdc7498e911d1238ac902871719863cd440d819329623f847af8b552986266c800947718663b4411490f91e7a45fa8ecd0d31f0a2bac8ec8d131c4e383471493f71d263a447448e2b11ce1c5c6088193257a47247d894b128ea530c4cd900128ed47666a9930521414af66898f65155e4c1aa3bc99f1c1a239ca3b899f1c1a239c25e8553098e472c06a92bd1fae307492580911da14af665c83ef165a41ac95e92bf258245aca2f906923b23b4c8e69120a8ef40e40088f17231651da890d0911f8e48da69dcdb91ad63b2a6a9cee7227245ca89fcfeb240a434c89f91409b87202425e914d22aa1c5ca0791811932510ca4891b31b86518c8c68809097a45348aa8717281e460464c944329da37046be8d7b292246cc9028cc3232e0cdc2ae88cd0356354c69d8f8b1f6a38243a7903111461114857918520ee285c86e90d3272a418c890925d1dce38a471691c5226245cca71857b016a47248368d111a8e1ca2a71d3fb1c4a472c7f894e29a77202425e914d1a7636e47658cd9238a0e6c8b24d3ba6be3b2c77d91c5073645926e1c7f7228944866dc936f1d963fe46968d291ea9354e64c8717230237040d58d171afa35ec9028cc31822233440484bd1fb64fec8e5815105d2354c704874f212640c441588a3088a41dc890925d1c5238b477f91c51fe244c46e14d538e2e202425e914d1aa61c5c6dc8ecb19b247141cd91649aa74d7c7658efb238a0e6c8b24dc39c4a41748b991a11dcd44867ed94910e2e36e43f98ecb23923364a308d2f9ba2447aa76d40f2922326440484bd229a455438b91811b82465ca768d2f101212f48a6940f292246cca3191971b72455438b91c522624e3407491451df63a4c7488e891c56389ca768c9923023704608918d17de45948908dc31aa634ea6e1c809097a45348aa919728c6330ca0794911e6a370c8908c99281e202425e914d22aa1c5c8c08dc1238a3bec8cb9463292246cca768db91c4e38ac898938d01d245145f791650e9e267c70687211e523a4c7488e89240a520c9018faf26a2228c222908d215e413c93b800717e6004464294eb225a32ac081855321222a9c9988d589b8747247b88d1522fd34be7658d2b1a5e33649af936b101212f48a691b301d245146d28fbb22aa1c5c8e28dc3240a53e45f78ce922c953e67068da5223e1c5c8e2895b18223f6c07291c91ece3454a0c9341168e07846e88bef22ca53bca7c8ff1098e3d448e54d539f1638343908d7d1c3a480c7d793511146111484690af230a4cf482792770a86001c5f98011190a53ac89681030aa64244553933124a63ccc90b89f11f8e3efc769837d1e414cc699886e71f92454489e9237171e169476953bb9a9a34649dd51219932503c40484bd229a455438b91811b82471477d919728c652448d994ed1b72389c715911f22624e340749145231a2fbc8b2874f133e38343908f291d263a447448e2d1c52481487b94831fb6448468a83c513f6472490181fd114611148579077002232ac6ac93311b32354c8e58e811c1a480c4518445215e00449988fd71fb60ab492591c101223d847688acd1ba13a068b98ee7260a4282890c809097a45348aa919728c6330ca0794911e6a44847ed8809097a45348aa8717238a465ca31940f29da36e4898938d1e5243dca4181fd1d0220248cb9463198612f48a691550e2e503ca4891b3193246046e08efb1b724714898938d01d24514a768721133e2fbc8b2874f1fb63834901844503fa3ca49028f35290653f4a408809281e326425e914d22aa1c5c8c08dc1232e53b44cf91c51df6518c6619491236636e47138e2b223e44c49c680e9228a46345f791650e9e1c847069203088a53f47948e931d223a2479a82ad23823d148bf5481855a202425e90d32902420c7a2917e9d0345cc7739305214144868e48f7122fd354e2638efe9ab336e48e29131271a12f486993d71dce45cca7e90f7066e0ab4a4090831e96474c2e990a0a663413c3a7899f1c1a1c84943945f24c63f3c0198b8f25c644f4702898f243d47067069203215e32148468bf30a86111493b88a3209e3ebc0fe8e1d1fb61d3c7c5899f0e42420c7fc913d171e3b4ca2f91c103d20df42a793310aa6497c430863921364bfc84889a70b4a4542a40d0f70256428269dd1c9173e48749d754ed901212f48a691550e2e460464c944329da202425e914d1b723b2c4e7936aa9db471489889cf2719503e64c9197066e518c88e92051dda43d468694bd2366512c9ba8ef5281e53b485c8da91a764ddc7c19481223a481468691b326ea34ec9bb8f83297a53b485c940f1ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a5e08190a0a1673cb46938cc31e6a0b1c5f890b325264c1c0a78d43252d51168cb91b31b66515481f911ea88f0a04a274dc1942637026e1d1971b86511c88894449b87465c8d98db328aa40fc88f54eda0ca4b6a8cbd197299f4d1c88e92051dda43d479c94cf2895370665c945f201e23f495d8fa325c546066a7924ca81f3454a3054d59c2253528cbc809097a45348aa871728c632648cb940f292246048d98dc129da42e46e18e932886369c6968efb238a38aca27916521ca370c64c940f101212f48a691550e2e46046e08e932886239ca769463232e52448d98d2d1df647144cf90b91b4e38347159125046641aca2791651c52389c6618f3527ee542c83491c91ee2346c8bf50e58a664512715c809097a45348aa8717281e460464c8e9328863704a769463232e52448d98dc31a5a3bec8e2899f1c1a38ac71390b91b4e239c90294830622439440484bd229a4554a0794911b861c5c8c08c991d26510c18891c91fb63704a769463232e46cc6968efb238a267c706911f1c5a38ac7148e271b7242e46d388e718223fac2f9921f1132322c008823320c241dc856904f215e450c7789477228251349eb8d5326be4c1c68d91650e9e41ea872d1450a6645947da874f2196228c22290af2322413c89791d724f249ec9418011243e215427391cb21ca3fc43b98fdb1b7243dc5c293d71aa6428434e85d31ee543968698f85227a439401a81c11f264a1ca3f9319174e398c91c92faa6bf4a0c8978fe304ae3744415840128be43fc5d34d2da172369c64c91811b82239c9028337101212f48a68ecb1a5a34a466c935f297e47147c1912122ca38344cf91252572004439383d917323c5c8c590d3001a3d542998ff9247a4512749d40f292246cc40484bd229a3a4ca319197101212f48a691550e2e503ca4891b329da370ca4194df23b232648c08dc128761d3c58a8e09206242342f8844522d641dc7168e2b1c52389c6dc8fb52172481487b8cc3170a233489f90631aa651dc8e581450b723b4440484bd229a455438b940f193246046e094ed1b86518ca419197292246cca6f91d9287636e47da8e27162a42e48318d53238a1d3c7049031211a17c48988e2921ee52e44bd91c929c24282768ced120ba34848e494e121413a4e3fb9144a8ef0544174862f1dfd50ee7da8b151f1642e440484bd229a3b2c9af8fbb1f0636a43a78e09287640c28ecd1d919b247141cd9164a3b33b2c77d91c507364592788cd69039606ac7888f9b21b9537e85c8809097a4534a6f91d928ee38247da8c990e2e46046e08b150e9e4bd4222916b1146413c7498e911c5638a47138db91fb64814a4890f71986326c5c288cd101212f47f594c12282472c9eb81451aa6532c69091c916be3b4485051d98fee4512a6fcd6b1d953b461a785d329ba488c7688ff929bd51de38b94770e2e33648e2839b22c951de7658efb238a0e6c8b24dc3a9da42e440484bd229a4554a0794912366370c6d38c990e2e46046e094771c260b0c8ec82c31c2642e46d38c9b26be4dac7dd80e9228a267c3a785f3233e487c6458011215e41340f480331dba3b528eccecb1b723a4474991c522624e344cf874f01d24514a7dc5f329f551de38b8809097a4534a3b871719b24dac8e28bef22c951de7658db91df64714898916517de4e326e1cc990e2e460440484bd2886370c7658db9238a44c44e7938c9b8745344e7936aa9db202425e914d22aa1c5ca079181193237046be9491236648148cb8107182253b46e188e728ee3e2c7098fb523b244847138e291d123a447498efb223e339c4cf874f2196513c4518445211a42bc8c291911be638147009253225e475c93c9283250a17c40088a1729d647448c181030552254c86993951f8645148e593ab1ba24cf487088e71f6a267c3a78e132196228c8c8944f1c0a11148eb9285230a285c9d590af002253ac7f88c851fb24d3c83489850e8620ec8d58cb91f4630746cc8ed12642077415b921920024b8ca5850e1a3924bec68a84851eba1cbc98490ff201638bc73090e1250e0e94a2d51d1a8c6202425e914d281e52448cb94ed1b8651dc8ec8c9922aa1c5c8c08dc12242339c8e891c91e6a330c68a8f7122fd516e20c945aa75720ac84a8cb9218a3e8c7c892392756398c9719262a3a3384c4738fb5219642bc00894eb230a285c642908d17e61144222928520ee513c7008e0511461d3c4cf8e931d223a247c58d7d292246cc9028809097a45348aa87172302518c64d948326a24d3c834933d130a47447098fb5219642bc642906911ce4d4400894eb230a285c8468bf3000e150c22292851146494c86e855321222a9c3ff8cb9226630746cc8fa31e4248dc7df8e2f239947468a291d1141e0f9c87c94e3198615742e990d4a9c7434c7c2900f24c230746cc8fcf264252c287cd0a121ed52c69458ed299cf4634a3151219f6a384c4738809097a4534765935f1b4a47ea8ecd4ed1b86503c40484bd229a4554a48946319863cd48cb831123923dc468a917e9a7731845a69262a8ef503c40484bd229a455438b9491236651dca76940f101212f48a691550e2e370ca319197290634eca4890f70e2e304440484bd229a3f6c1888773072e52fc8e48ecb1a2a3bec8e291651eca4c1c5578d531e5a4c148504d3b9a764d7c7658efb238a) (q (ReplayFast.packedGroup 6 0x447490294cf1b664444a2a943f223d518ea48911d240a46cca208eed21ea52f4a258ef528c63264a6794832526510c7e88dc123b649cc88e9205299e5244a5e91b31dda43d4a258ef519324a4ca218dc123b634547e8859b288246c4a318e8b1d1a520c5f780e91ece40846648e130e9e536485090b326ed428688e92051b665154a1f911ea4e753b4a6990210a6633249398f65050244749028eed21ea512c77a86031a2a46c470690b3252e4282939cdb328aa50fc88f4dc19fa2166ca4894411d163a3470b8a1902da4d3c810853317de3324a7686031f624ffca43800b112a321421c8e0521b63c5c6c38dc120714dde8508e438b9a040c81c5293a23a4814a678db322225154a1f911ea91f39cc0c786a91c2a4214846839528463a948755021a07e4092a76d4ed24cd533e88e920521ea3bb4a3194cf1a1a3264a5e91b328964dd477a90212886523c85c92931c8651b48ed8f0b26ee49cc79a8f710bde345466191129e1736947855273a36634349ba8eed21ea52f4a258ef528da476c90e906523ed4a4ea48911d240a533ca5e8c992042510ca478e0d1dda43d4a258ef5133e42e468691b326ea3694a2091b128c6520c6898fd125262fbca675293a6ee3e0c1cb9125191600441198f1720d642549ff90a5267a476c7b88cab195214cc664929319863cd488985eea52742e42428f5f133e36947068397224a00448c58f171916496492990db1f06465c689930928a2402c9499273214253944ea93ef1b3251e483e8e4f1f7d4a4e0819292a91f533ca48911d240a34348d99375297a326481094431b4a51048d88eed21ea512c77a946319863cd4a418fd1133e3834a478e0d133e3f44a489441299e3a2c7468bef01d24d1c721548fa6ee3e0c1cb8cd7232e513c89291db12ea390c0088f711a363d9478b9095214a391ca4791130bdd391e12b8e46a68f4d1c664548fa60e4c2445490a0a5273454a2890a0a4db3c5c84a53478e9e53ea8cbcda511ce0e5c95c4f0b872e513aa36cda501ca51b2810d491223a4814a6791b328823bb487a94bd28963bd4686937528c63a2c74694831fa20e6c3fb8cab1952273c7218cc926ee40847da91db1e16447490291b30736390c3fb8fd1223a481468691b326ea3ed477690f5297a512c77a902123b634846618f3519363a2c74691971c123b3c9a38f71222631029a3d347299647dc81f911e9e1742e43a78e0920623b3c4518a1724aa4bac3a78e092062111483b8d211f6a4dd4a208cc3193632648cb8f0b188249b44629293291e3e0ca2091b128c24c1c8528f4b105642549228beb1ff2362c8e985d321413c2e9fd8f0b2746294c17490931fde20ac7f890a51c4a518466d8186a68f44749028eed21ea512c77a874f1c1240c422290771b523e0c7458e8d1e164e8c52982e90c5e53047f7857d264d465e2bd91f7207e447a810cfb51d163a343f98e1120424ffaa48d491232e48149a3911ca32f465c6dd8dbd29223ce4a2591b328d151ce8c38f19202536fe7d1900ea923465ca489205223a36fc6b58ecaa3bb073c8ee8fb128e54b269718894a83b3f2c9714dc393da4162a48d1971b7636f48d99491223a52f4a258ef51b8640fc88f92db283a42e46d392c9288a4b246e19197297a46cca0e8e0d2172369c81f911f25b636f46dd944b1dea166c39085f3243e22640088233225e42bc9d090b91b4e17cc64c816d29a250bc8128bef24cd4e868ed8d1b204a1d3ca81904d03d200cc76e8e48a88b469ca22903f269e14cc8125445a3b6346c812944701d2499a964cdc3232e52f48d9941d2172369c81f911f25b636f46dd944b1dea524488e92c91b86465ca5e91b3283a383485c8da7288a40fc88f92db1b7a36eca258ef50b365104a48946329061c842f9921f002242bc9d08dbd1b76512c77a859b1c1a1c8485c8da70be6487c119906b207e3264a6890e7204a2fbc93353a1a3b64e842cd8e0d0e4242e46d385f3243e08cc8a180111e2e22649408feb1e5a349c8d88cc31e6a3d949a08603050251246c58c3329ca517c3ff893b1e120b1c982941722b649242f78fe31eae4c348b48f151e26402c2c68edd25f246f4989919aa6832fbc93353a1a04a1d3c82681e9006640a2964d1a70a664094a2380e924cd456e8ad9306a9930a047cb8fa126b550768cb91b3207e370c6de8dbb297a512c77a941d1a2a344c8ed934f20494a5e08194e51e3253aaa0ecdc31c1a518c8c691972366511481f911f25b6349c6de8dbb297a512c77a859b292251048d88cc31e6a36cc6df9483283a38342cd91b3288246c4a3192971c1a51040b68bef24ce239c87391ff1b0e002c21c90db250253ac558853329914a5e8ed8f6517de499c301828111ce42cc2998cc9252e53ac44c801128be3c5ca7292cd25915076812874f05864d3c8ed941d1e5a44746618f67173e42cc9d082c30e9e38342cd944123624a5c9a085cd21414d06a7588990022418485785f121964134a778f991f3607a48528f09268217bca0b9011208e3fec89484b10b1e419c6ee9286a74303a48d3541da4ce180c140941d274a4ea4a0993a1214638147d18f85214a228c222908d215e3d74242927b002242cca75929729ea0aa43a187cd07d24ce498c8e391c763adaa7ad25929ea53cc763902d1ada402c98491130bdd4d3e0e7816d269d) (ReplayFast.packedGroup 6 0x509a7facfd91fe9459e7ef9166a1173ffc845534b91ee4d2aa0bc643282d4f1670493c4aa0b54148f1519f9c12467aa3cc47b28f14f8669093e0a87b3e0ca1e52b99b4a4ae2820ce1320814c567069314a023382c808537b9c1a4dea8bcc81522f1534e7c694d2a9330edca4c53779f8e4dda849c5f3212552de70794b6a32f3e0c8cb4e7b9cf652bc99f54159c265052a65ccbf2995361e36f8d86a2bb3eac8ae54498b365122a43ce17290d51c6a579470a90b369ca42542f82da50baa15c6df2855483e188920ea21b385488653419e5e4d02a68ce1729a150c67979430a407382490153fb997e4feaa11ce1528453d262728f489c8b382472250cb9c26432a711cd151c454f7e70893dea92b3844a4a540d9c165032a01c8f728054b6696c90faa6ab38449aa538f9b064e3a96cd2d9193d4e1680e9384a2c345846e05127a03a449aa79ce3d0ffe261c7458e8d29e637ec7378321232a1b7456f926324023a4aa79ce3d1f721ffc4c38e8b1d1a53cc7558ed31c1e505a749c6c121113aae4c3827f0432482c7559088a9e7261c5fe86c12416438e8719088a9eb23ac853542da85a49129d8d3b120554d1e6d68daf1e094e6e7c184e127353c3e8ce93471e1d387ea488e311c72387a851ce7f233940bea488637205e405439691b51c66445a6eecddd28aa47148b24ddd999647148b291f6a0cf367c9b78cb91b5a4a228ead00523a9524671e9490a2531aa48de516d9ed207948b65047a5d2497a969d04519713be655d87e91df14b669348ccd19a64b646d992d2a04f38247d49026a7d34fa499c53159b4e4c52808c1cf1b4e1f3ca43519b9ed24c228decc232889460679b9180a4d7075491f51799c3639cc8bc531ba03e261c47b931aa2b7353c8ad534b9f8a39c49a55051a95e41428bed4af20a147a6a579050a98f52bca63548da95e52329c4d1e9271139fea578e7ea2c752bc6b591629e1f52bc78751efa2fa47ba9a4d34923dd3c1e783926aa2333c1c88c4dc5a95e3712864d4af21914a26a579288a5a747a496950d1a95e434274ad4af1d293396a578ce4a05b52bc81650eda95e43b2946d4af25194996a579264a41b52bc90652d79e0e4b5a92ed4af24b94676a57919ca5b33c1c96c51b5a36a47ba8fad4af23e9502e8f791b527b645f4a058ebaa6ff321c9bf54af9c7a52ba8b4cb5f21413d5e3ce92e2a6073f3c98151ada30a46b2a4ecfb71f8e52726e1ce731b85492617092fea2b73ddc1bf84552085530e68994c2a5274a4c84c54179f8e39bc9a54f09934e1d7c8444f39a6863ce29a0c8eb2861534e7e794d2a9a307f489653a19efa352c52f81532085442e929910aa88b3ed497953d59e6200349ea4cdb81d245129eacf7915364f52849c721210d4e8e41792f29b1737cc39754618eae12dc8b74e59a332363c77b4d039a06396484c53ef9c2e0c444739038a2274bfc23792f0a6ef190c7dc9098a59b06bc9ec51eb9c1a0b0c3a7904ca95f52bca4891eb259a52bca48872d1c5e34c488b53819a963ddc9c053bb95724eea859cd1306fe530a850cfb3107644b2771ce71241146b64509098a65f382c997529da53a46b489ecee32279510e80e9442a36340ac791911f25b5414673f919ca20347dc96d8dbd1b7640ac64f910120a24d3c77a4f8999aa332c66992db28aa40ac880946d224d32869658e3b237551066d38da5259e4dd668691b326e93b6e77690f51dea512c8d99468a3df12ac8f74f0798de47a64d0913123d23c1c76d4d8d9b1a510264fcc9f193631146508f889b8334d476e91ef236a12aa8f7cd311c7a47bca4853879cee38c46d48db724aa42b4455827d0f063fb29aecead220552ce80e9443296640744e79442a96722c49c25293a5c619ca95fd2bf01e94f1e1be8609292a07a49e35273a29a49cc8a6929326d240ac8a694b317de31145718937196e4464669935ca4e7499c8aa8717260249a480e944324e649a480e9387229a455438b8dc0a4e745cc8e291309b83332c8e2913125ba0e6c87d5369999e33549b4934c9e4740fc8aa91c8a40f366490acf21160e412a9aed173226245549ae5241958e46ea817d241205d37d66988cc8a527407449b94429d6309bc38b91c4999347c496593479c5e46eaa69cf8524c13e767ce900e9dbf3b7c3975483a49a099483754098d7e2e14805940927b5518e76f82ce9aaf369c2e683b7233137562f98da7290a375490f52d59f924d2aa04cd511a16502480a53c59f524f12a4ccda51c2652626c1cd8325aa40aa711cf5d1c45524671f9490a5ab4b546659454a26f355c89b4ecb93aa3f6461191aa9bcf38446f351d59f6a47526f3cfb11bce308c8c28a1721b94566005913a9d1f369c2f99186a923524474791591ad63b2a8d2ce8b1d1a0c848758a33123a498aa28cf5d28a1533e709899f0e9e5364892511d9c164ffa8acd49122b244749028eed21ea533c66f91a5299e36cc88e920521ea3bb4a488e8b1d063a3464c8c9b297a46cca2594411dea518c85c850300da520ca218da71c1a3f44a698fd11c1a369ca4894411d163a345f780e9268e4082a69d4ed0c060a04a699449224a408444c8c8b0a6644bc93e8f13215a496466485c117c63ac42f98aeb28be3fb405293111daa37d494951a59e72512c8d98c45234a48546668f23240d4a4e3ce89c8a907))) (q (ReplayFast.packedGroup 6 0x535e65f897b29ad380e360836121113a264738f831b4a385c896800b190a436c78b8e031d113d166888e73249a348c8f75481a37e304490e54fd9cee226464582332286489c9468b252961470605481bd22c13a7605481bd1d393a067d6814720a94dde9bb87ff02ee3f0a7a8cdbd1b763dfa674cda11b3a497aa7cc6251c164bf26accfaf292a11bc97f53319af635f486454b19f9615d46b65349a69235aca1a8e7f237637049b2919c992f325c96d902b205d3ce66228dbd1b763ce299cce7504d24ce496f857529613fce96d8d891fe541b68e291bf0326447c8b294c31ba1503e8df8c11281d52d66be8d7b26de32e4a2a86031b2e459492e88a320bd52a67ae8257295150966d48975284946ae7d88e0b1f0636d47dd8f8b0e9e2c549fc9475235652d44518445230a45c41d2800b24c244b49ff8e971cf546ae7ec91aa9dfb476c8d9947120414ff66d98efd27f9538e72f9054a1f3461400592fea8b703949c74e29810a38a2819cfaf265e40cc72254b195123f0a990d2e515bd438692291df1f064e3a676d22b19da32d26fdce172259482e1a89336a32b46546fd920aa75738541909194a78b1e149e251839c2a302c30490fd20b1339e7068ce6a3a31dcc5f593b09c034614748537392a64dca673c8e7133e3694744c39722493a467db8e44a9c33ecc997541193da5042768c4171c2a4162a30cd1928c144fe17e8e150a8a491aa1dcfaf1c2a39c420b9085230a4234005839525fe26149234d75a42635d48bd51d99bae537e7c19374a9233f6436f8efca88338f4a204ca199425242a6cce3d29b153ee71e94faa6d338f49b453759c7a4dd276dce3d1db533266649490a99f38f4a674df59bea52428d8ce3d23613c8e71e8f22a4e738f49394d3b9c7a34ea962ce3d258952f671e94bca9ab38f4a6a4ecf9c7a3b3aa6dce3d29b544d671e91349a1b38f4686543f9c7a50fa78dce3d1e35388671e8e20a3e347c4a4852a59c7a4a926efce3d1bbd4b2e9659490a2ab38f48aa4f3f9c7a3cfa769ce3d1da5498e71e9262a57738f495d52a99c7a4aa2724ce3d1c9142c671e90b0a22f445ca484f7f9c7a3dfa92dce3d24b546ce71e91b2a3b738f48ed523da4d2512a7aace791ad944860e789cd25f952fe8ff8ab11b0d398e81f911f1e4951fe4cf92cf228a1c8485e52b99f0e046c95c4f73a67a498287bcff918b248dc1b88ca4a6bf2a6c9144d53a056510c4cf902b24ce465ca2154259f064fe45f59424a73f382458a939ea6b73eac9ad544d9b4e511a81dc2c305fa436481d91eaa283322c85688aaa8ef18248264ef18e423752a0ece790f3a50726ecc18f1ce60c848754ef99df2422491090551bb217047d18fc9201e3c329d3c9530b9a53aa9adc40107e6180c7068da70502239c9ad9314a89338346d39448a6b74d6c44c8f91274d539630194e49b7339049c754b7902a52da874cf8d21d1524e8f1898508de524c9234f579cee3f1c7ab51f99c160c8499791f9248d43a644a90e91c5b36ac6d79260aa174acc956827d11561e0c7f653f7831e52da713ce3d1e36225487353719b661fcc7d88f83281a4dc2714ce771f9e4b7a872ce3d1e36322c6eace0d1ba94a3e71e928e9c57139499f4efb9b7a4d0c77a4d2d86aa3612755c8151b4e4dec05d909f02ca4362947cdb71b6a4a3a9f9c60323b93c3e79682c7260935ae6b58f0ea6db34d46b28d5f26d94b5e96b8eeb21762b8c5f7901d1bd1378e5718bef1bd14d269a491e8a7074b6c8159267139e510aa86c77313aa0f540818e17241e41a47498d9d112a321492e8f171b5a32e296cd2dd24d2499c96c950d270537867759269224d423e6668cd3267d3a4e70b8e93211e37846f193f320713a4e37d88cb21b6408a845cda506a2422c86f8fa30df6232c6b690db1bf63bda811ce3d1e361c842cd91871bf253aa6c4c5cd0a5e4e3a9bcd37929214e2671e9154a763510c9d893891afe36249a19022a0fb054483e4d839b7636d489cd139276143ee44581d31b463fbaa4fcd45293e46fa8e1cf8d1c6638c444c8233251a3ef47e591c2a95f38f4451844524be475c6d0934724b54cfe9a691271dce45cc720cdbd1b76506a6b1cd631ab63a1c720901aa75f31149a6950d224e4eba927cd49249d4bae8e283950dba42346c0911f22ca409c6e84ff3a056510a996d269288546d650291789963462c94e85b3196140be622950d224e4e3a8dfcd351a62357c6b291bf205d54366de8dbb2a193b066e08e871d1a3b028dfce831d0a46fc8da50fda1fa41326fbd0511dcb35846b38e9ca9ef1c84a7b4d29a4aa42b47f689c8a16f2b1419e90b69a5734ac6948cb49cff34c473f4f2f92763cbc8e94e7fa92238bc73f91169c77382c71c8e3b0a8a499473881bd248d512ea21944b07360a14772500d9c7a471489893b1193e4074a21839b050a4032a60cb15193e53029b9d0b91f6a4dca9adc28111ce4d6a9e3ca231c224f1a94bc77311ce4a5a8eece0b0dbe4772a08cfff17d650428fdc2c31c1a47ea85ecfd5200a42f2a64c8e71bee5322989ce0f07f24c4a88cccb7188a4462a1acf77042650d29a0ccbd2681514668a9450a8533ed470994289bd332dc6f44f3b9e764cb26d8cdb11c7a3fca99ecdaf2679368e7358da325d53fb67358da31fd952867d694a0a3e7327c8f954279c26) (q (ReplayFast.packedGroup 6 0x54faa9ed269196d54962f98d8eaa834f7c6eb92fe9aeb08246298ba69dd338fc96d947d1fe640ac72c94429f4b3f44a458cb69b8b35f46bd91cf1f6241a474f86df1b89363e6d394f6a657140c0e78ba6a8ef1d3ca3b507f89c236a489693e920fe2252760cfd1290a32da9f4ce791b5213849f4510f9f661cc4896547d9c7e51f26fbce3f20021d3c6228c9b1c223ebc7438e8d1bee12f48a691550e2e4c048878ec100164614a329355292e35fc88f903f2366451407487f724e93b0671f8c451d1a3a1c6fb84bd229a455438b8ec1088e54fc7708f870e9e38447d78fbb1f164cac58a94650fe63a7c4519185281a379c8058f73142e3d6c9e98ff924263d8c8528dd12366447c8a287f722014cae8978e8d1d0e37dc25e914d22aa1c5c76084472a7e3b847338e391cda3e1c3a78e111f5e36d47dd8f8b265624cc6e49379291a54449aa94971b1e47841708d7f22e2447c7d2903f1dd23d6c8d98f63228a1eec9098d7518ba54ca995cc451d1a3a1c6fb84bd229a3b047c3874f1c223ebc7dd8f8b281a4cac6bf911f207e46cc967954111463dcc7ad95251c3d55067e89354a21f3a347438df7097a4534760953f1dc2399c736874f1c223ebc7dd8f8b088a443ca3294971b5235fc88f903f2366451496794351c3d4cae7338e6d1f0e3eec6d48b99265554fe3a7953f0e9e550476e8e111f5e3eec7c588a3230a002ca9d953d24ca51746e48fd11dba423422891850016285c4519253215e4a048b5927f24ee40243a78e111f5e36cc7dd8f8b214244b4891913b281a1cc49ed902d267a38c47348e6b1c7251746d48dcd217249842c28fc90bea13244f88db11f7e44cc8b3905b1e424bdc8db916b24f6366491d9318a36f46dc8a89286aa833f449aa553f888a3f449aa553da30a002c7dd873123da371c9f3553b8f7a4cba8f6d1850016228c7e2951305c23dca790d28120ee43ec64e8bd52205459e228854322ce3c840a891ecaa733dbc053812121053d4671f8f510016433aa9bce3f1c263edc553910525e6367c92d88a2aa6b4d3c72052bfa57e41ca77ccf9525e549be7078f8b0d5220bc7a9904d2417244c90f5495a30a5252a54cd21295148c69ed90689b7338fc96d902b1b72524494acfb127a632e4301938ea4a33ec4928526b9a4a353493551e595c2504a772d44d27d94d7e7b1892d26bd4f4e3f9936e996f32dca214d679c1e370a994cbeb1b524ca2776ce3f1dd938ae71f8f691a4246bc6758e2a9eff3dfc6d591329eff38fc86d8f7f1ac336746cf9124a3a32b848e84cd182a21e1487d4e5b9ba23c8ca96c4e5281d411e71f91c522624b746dd904722ca2fbc91e50479c7e4b6c8159267139e510a742ce3f1cce3a1473a92ba9d172d2462e9530a3bb38fc94090db0a0636cc822945f23ba4be47468e8b25764b9c47e8133204654b482351dda1720544a37952d1532497c87d84c71f0154768aa8717238a447c8369165207e1174a8e53ef9c7e389c8df8b850a06439c00590db23fe321478b901327de2ac47f88ff91faa311464d8c991ffa337c7ec8fe522c634ac71f8e2721ce321478b901326ca1ffc8ff85030016436c9f78ab122c6239c80891bf170a382c36f91251c0a3fc47fc860323ba3f54900929f256a473c21c8cdf1f623f647f2900b287a396c6688d611ace4f4c77291e517c6171c6f29295200a48c272dd00b039e46742818e5a9a57342c695920b24de479272dd1bb1bee08243608e5b1df1482e6858ce319693cbe902914d21a64e549678f791e5d38ce7058d7d1af638cc005951522423e6c864893329f2339473a920a9d9f38fc7058d7d1af63ebc767951580164f9c8909514aa673a1c7469531a0324052a4fcd43293d54be6be8d7b1f764322a96d0b92a57101c3a992869eab0f647aa55299e6a330c8df8f711a2a45faa93c4e90dde23c2a92c455286540be71f92db205640bc79a8cc3237e3dc468a917eaa47455438b55219d063a2c80d5353a37e29b49a9551f9ce6205482c551da28a46ca74ecf711a4645fa6e0ce9d1b813b967728dc09bef37dc6e0531b9a6a4c6aa05cd35281550266e080a9037a50226f5cdeb1b814d8669a93609dc33b846e04d71999635c29ded3bd1b81546e69a93e4a7b74f6c6e053f59a6a4fd280dcd3520353ae675c8dc0a02b40546e0501f9a6a407a9b1d3631b813aee69a8ebaaa333e0c9304f2781363c9aa8bcfc51cf215d499b551592664322a89c7311c164bfa924cfa724914d7e7bc935ea35f3da4690930c99df1e946778a0d1a154ed63bb8f759eea4ed273fcda924bd4d966e093651cfe46ec8ce4d7f988a35fc96d902b235e499aa88cf8b1c223d4aa87c7211c2e5212a33c5f3243552d68df855d1986351c478541b9c1253ba650cca126f238e49324f8983564252880cf89220136866d08d9f059d43d65cc93269ddb3bb487a94bd283546a68d494b4aa0f42342a19072a9e3021497153eda7da3c2c8c293309e8733ac95e900b1fb645e274fc7f3225933ae675930ca12f3ee40bb909899d733ac9844d559d863bd2699d2ff1bae44b28d7c9cf28855166104909aa9ff13847aa4dfb81ca37ea779c6e7213151f696d902b1b73449c6dc52499c1649229e5c2e1279553167c188e7072e44ca72dce5d1cb64a1a928c3111bf532dea258285073632da725ce4b21d1) (ReplayFast.packedGroup 6 0x54147dd9455207e447aa82d1bf1c7e478c787899f1c1a54148108d1b28a640fc88f8f2528aa3bf412b94ed214a339c2009462993338fc7068f671eca53b481093ed05024ea2a29d2f728a53bf697b921d2a0a2fbc81051db9c7e55947068edb1dda46cc8ed899f1dfa326471f934f204250bc0b6934f2042469c40a8db32382239c4cf90b91a263ec46228f35237e3864896800b21b64494663903f223e5154693917ea85f2fbca764c99a6ea3694a3680e520423f44892823320d62fbca768fb11d1244740de91609dfb459c71f95471db6476c77e8e1d2aca3bb44cf91b3193632647068fd5285e32d47f88d0d19be05b49a790212ac6002c44a8c850872473c86d92b525464a7c90092a71db646cc686956502da3bb49a790212ac63214854800b256e4abc83581cf196a267c7068401092a3e9c67090791d5a50f46f980fd0e5e4444651543d9db63bb468691b32aca05b49a790212ac6002c86d899f1c1a3f4489252a7a14a2fbca618fd129da40048928d87297e3ec48ff8603238e4fcc7028ff91ffa4a9c8058f851f42180ca1e91dd00c2415473e8ead1d6e38e48e651dda3ba1fa46508e8b1dc14a9e953876f131e3792953d2a718a634ac9bc548791ce521a941d28328be51bc87f51119cc22d5c87f4d0d9c7e32d4a1795651db63bb44cf91b31c1a4dd46d280e51a1a002c86d8fd12249343671f946d204203946d2899f1c1a2fbc7e894ed224a3ec48cb8e89223a322c00882330a023a6c92c8f1725824bbc848817727a532d671f942f2aca3b6c776899f236638348d393751b4a51b407291992042322c008823324b23c5c83592c117de3f44a768fb1232e3a2488e93d317863a6c97781772121469e706816d269e4084ab1800b21b63f44a7555639c7e558aa17ce3f1dfa559476d8eed2366369ca178e3f2aca369c76d8eed133e46cc7068ff10be60edc42a91a71c7e4d3c810956302da002c86d8fd12629469e9ba80e5234e002c86d8fd12249469e71f95471db646ccab28eed28da4084072899f1c1a36345f78fd10a6653b489291a71f62465c744911d191600441198ffb1d36402c78b92c120a242449b784bd19423fe403091cb196a2a14652542fa85e38fc76e918d1b4e267c706946d01ca40848cc8c8b002208cc86d9253215a35a478b906b2582503499e8bef1fa253b47d891971f063a2488e939b27a6470c4ba8ce5212239ac73387ff1f822b72a17d375269e50bc8108bef29d9558e8738bef29d93bf6ab28edb1dda46cc85c8efd02da4d3c81095631c7e08cc83590e717de53b2ab1cfd126293bf671f95651db63bb48d9937528da408477e8bef29d952f676e91bf201647bca058f7520354fa676e800b21724f9ca7c8f9b27d2339277eccd7207e447aab2d5651dfa46fc71f8edb1e6a52f4a218cbb1a423dc48bf4efd9dfa476aab2ce3f2aca46cc77695631a1a40847da94650e9e2c548888445230a475c50b94df1c7e3bb4ab191b31a1a4084a329185142e444458a8fb5226a4f4c9ba54dfa3b6503c852882b29be50b48ec92449a1b38fca5e8cb6a22338fc76d94bd2886444471f956523663bb4ab1873d29be4294a0791db226a46ac9ba5111a22238fc77695631a1a4d4471f91bf1db652f4a218d1719763cd47b8917ea6a3476c89a927726e9398e71f8e629a1b38fca5e94431a2e55948d98d0d1c7e3b74776956328ca42341ca8451230a0e840058445250241dc4519255215e2c543a78e091f6a3e2c70e913526ea51c43f98f831d3e368c9a893ff22464e946fb8f729a1b476cab38e63955e398aab3d2f7260e3da4ab054df9c7e3bb4ab19465230a285c58a93a929be4252ab2ce3f1dba52f48d98eed1d62558c7ed95652ace476c70e8e0b1f62343471f94bd196d34368108f8b28ca1d3c58a9135114611148c2908d215e4d44686937524aa41dc940800b074211441ca933d235251c47c191ab2a7e4ffc8918e9f24c2368c9d28df7930a161474b8bd91b3240b48488e7b2206399c6fb90eb1bce38d48dc55679c7e510c272857b1e4a40fc88f55659c7e52f4a2191b31dfa476c272857b1e4a40fc88f4efd9c7e42e48d98eed2ac63f9477e8e3f297a32da77ed0211dfa44d49ba55639db646cca344edb9c7e311476d55619abe35949b15219aa8a3dec8e98f7926c546de8db8665243146a658a8fb52352528aa7ad1bf19762fc479694f4a35f4bdc30691ae99af38fc76e90b923c651f44738cd70fe63ec47448fd525b63e0c7ec8e0b19ce267c6a988990022436c74d912f1e2e33948078d972a0543d66d48f8721e9557e71f8edd217236a47dd919f258939fe7398e7e9abb3cc46ae555d9f8e21aca3d4ded974e37b43dc53399ca639547279401267202047865521aa424062a96d03f0e2e3ebc7d491c92a5a3742aadd1bf1e6a349c660917eaab33b749b691eeaa273b74005953b039e544c672546b9a4e51aa89cce3f2271555e71f8db71b6a496a861c9a7218555567e282d32131554e0749268aaa338fc6d58f331b6e496aaa7cfc520a951a671f946929da273ca21554d9b4e267c1db921eaa97111c8df554994da46faaa3cb85237d551619b91beaa87256c8df523b8aba46fa8dbc107237d4bde60891be9e43206c8df505b93e646fa8b3c193237d373615691bea7b723348df50a19b5636b49225277a8da)))) (q (q (ReplayFast.packedGroup 6 0x46faa20ce3f28814d069a091bea9b33b7471f94d8a20338fc88054fb9c7e3b74a7d540b9dba502a71ece3f1c7a4692980ce3f2601533e71f8edd299d53b671f94eca987459ca6153b3a5ee4eca69dcedd1c7e34ea9ddd549277537aeaa28deaa8a34bdca2854bb9c7e52ea8bfd17f237d50c6a1891bea58b3b7471f92c4a9833b74a6054d59dba38fca6a54ddaa8e5372a5cce3f2971533697b94cca9974f6ca6551f39dba47ca9c6ce3f27194d3671f934ca7f74f6c9fd52bda5ee4af2a0cd2f728313c8679092eca83f507c8df53e1a7c246fa6b8cd71237d546e76e951a9e3738fc78d5137aa8a44da6c2d2f71b0936369ed8e249aa335448df5305a60a46fa7a4cf49237d4f5e9eb91bea7e34fc48df4eb79dba3ada9e8d3d12ac94fd676e93f49c4338fc71053d9a5ee4f629dcd3b9237d4ede9db91bea0373b7480d52a59c7e4a926efce3f1bbd4456aa39114a14f429c8df4ed79dae4812869d0d324094b3e9679564a237446cab251f79c7e47da74acedd1d29339676e8ce4a1db3b74876528d9dba4a32a2bcedd24c93b5676e8c9f1da93cfe76e8e3f1e7d3b4e71f8edd1da5498e76e8e3f24c54aee76e8e3f25754aa671f8edd2551392676e8e3f1c9142c671f90b0a497492c8df51cba3964812a27d1452ac9496e71f925aa2e738fc8b94e639c7e4b6a96ece3f25b93b6e71f9398a6af38fc9ab501f9dba407a75fd54b1d7d4df691d937ca49b49348df4ebb9dba3aea9cad3952ac9490e97b92429d9b4bdc766506fa2ce41ba7bdd5451ef53b267908ec89e03459c7804f15a5ee3c52860d2f721814c3e97b930ea61b4bdc986530ba5ee4c2a909d54b24254c2697b9308a60f4bdc9834e47a4760b22aafd23b0c214dd691d88f09c6f3c8471b51d3aa8a474a685d5471a15420e6e69082a447551c911517baa9645ea914d54b245141d691d9074a16b552485a523faa9248fa915d54724553c7eaa38f1eaa8748ec27450f3aa9243ca8b7d54922dd416e82d8246a0bb4f6c82e5175aa8645d2866d5432199435691d90d4a59b4bdc9b092cc993334c46b551ad969a3a447db88b723594db676e936d23dd35de71f8edd1cce39bc931502d9dba39a4190902ca46746fcab291631992558425e9435246543163018b152189410e76e8e671ce23ada8bbcf9b25c540ee4cf903a9b1f063c9fb91771b1d352e8df8d4b23c6346479a85b51956410c6538d419e963d3c6a05071aa9248fc6bb90709ddb48ec6618c871a9e174c6a388f0a3b721ac7ab521d9c7e3b743af886b1c91535e9ed94d6a40b4814ab253619dba4d844c691eea0cb3ed458a81cb1146403c6cb93549d63386473990591b8a0e52ab2d5651d6242e46d3906525ee38fc758921d1fc655948ed8eed236632644cf8fdb1bae4c1c9ba8d231a364084aaf9558a0cb419497b8e3f1dba559475890b91b4e48747f191db1dda46cc64c899f1c8e38fc8df95651d6242e46d38edb23c6330c8ed8eed23663cd47b88e6329da513c8108d1b22fd391e983930f1a46346c81091fb1f2a3edc8cf92c523de391c80f8ebb00da515a758d1bf23b63b6c68a8f351ee2329c8bf55059a9e445a90ed1db1db6487476e8e3f23b63b6c79a95651dda46cc64c950519f6478c6619397217239b47588d1b20424b14aac4eb1a37e478c6618f351ee245fa9cbd1bf1ee2348c9cb4e479c7e4bdc776956523b646cc64c8e47260e348caac50659c7e3b6cab28eed23663f4485c90a5133e38348928011215e419471f8eed1d625592832d4ed29062fbc81054839f52432a758d26d26b64dd2731ce3f151e2e7c792903f223d32667ae8c9921495416ab291b31dda267ca828e6325963ac4a4190b9076e4192a41d1bf23b6345476d8f351ee2329c8bf521d9a2a3dc490e4eb1a2ce4bdc71f956523b63b6c75891311dda46cca8294831cc64b2c6c6919d097a45347068fd51fba314c3a78d971b22408468d8bef20de32ac29994ed2002474494b9453281e388c54c952922ce4b2ca298e0d252e3f8444c8c8b002208cc86d92851e2e32e41d283e9051a4c7c6df92d11c623a1c746911721663b82968cedd1c7e494c805899f1c1a3b4c9688edd1f1a369c73b94b11c0e3a54a9785c124414b469688fc325c63444a5a8ffb19c654748cb9454aa535534a9492d09b7f3e6c6df54539dba38fc4cf8e0d2172369caa68899002208cc8978f172a123b4c7c68e771c0e3e767ca8f9ca0cb38347ea90b9059e369c897889920ca3ba2731d5651db63bb44cf91db1c1a398caac94531dda331c62991ba998f46fc8ed9483281e3f6c68a95651db63bb473195592a0a267c79a8f711c1a34c48bf8cc92376331c4a985451dbe3962a29d0b928a6314c8dd5453859e44bc44c8fd121b1398e7b88d23243b46fc79a8ca722fd520e8df95651db63bb44cf91b31e6a476c70690a50802520c76d91b323b6487468a955b1cc5520e8f190b9059e330c89788991fa2436474e9558a43b4bdc71f91db1a2a4c1c7ed91b3214a3bb4ab2903f223e487476d91db1a2a556a90ecf2528aa4874a76926d91ce339c7c1926d002135068df91671a8234f4a415505a5ee3b6c8d98eed23b65594a828d1528a2429464c94532ab6398aa82ce3f23663bb48ed95651c1a42e4a828f671eca53b47729020aa0b46fcab291db1db6478c78791b31dda) (q (ReplayFast.packedGroup 6 0x3eec731902b28fa311439792fb1d5e3a3476e8ed52556400428d8e55097a434c21e8f311ef6474c80d8f7d23de332468c8633293d4e767348861251a08249318edd9f1a39dc7035075a8fa46347ec8e0d1faa398c6a98ffb19b2046c83a91e9097941d6a3e8c4520ea434a6ddd55928fa31146618ffb1a9a395425e8d311a8e41d472390d30e964ae4664535395724d4c9dd84132ac146268c48e2f200204e28b8d0b91aaa4e3c1cb947d11ce3f547c18fd91afa398c706899f19ce354c93688991916004486d906109c245c489792791e2e36eca2b8edd273a3ee48078d991b2e36546f79519077a3f1c155945924c536566cb8d951d6613ca9ced47d1aaa45549ce8e0d133e42e49c78fd91faa398c6a98975173242048f1872719ce2264897916b00224a7c119914324fe36c464584e1072e49b493c8dbb28ae3b747a783212412261c7548ea31d4e41146f68bd91b363fda7a7cf17289e239c6d28f831f764114aac8bd9201e3e5c92f8cfb1e9d3b766aa938f28fa339c64590b91fb238347ea8e631aa613841cb926d113244bc4cf92791b76515c119914300223c5c83b91e30e4e0f64840857d22aa4e74a2788e71b4a3e0c7dd8cb9226636646cb8f9724be33ec7a79559064237b49048fef1dba3aa49328e791d3634a27a7d47d188a330c79a93970a6645f67919024a73b42e48f1938f072e51f44738fd51fb2398c7068ce71aa64e7400883d91ff23c5c65c8d9920794e76a3e938f072e42e478885f323c6239c6d28fd51fb23eec6be8e631c1a267c6738d5324da2264645823321b63fec270908107b245c48979279228636eca2b8e3d273a51f462291e319863cd466c8f8d24be33ecaac8d4d272e47248108d1f22fa493425e8f4f1e9a4c64869539da4c6314c1be945f041240f427987ff0d5637bc8559518a63300348e94d55a3ee398c8aa871728fa31149338d551e524c648128f231ece2a3ca4090b91c1a03a44cf944f273a4c646aa8e632056499c8fb90251e465204706947d217231148f180e9289e549411991430022462c44c9279225e322c79a8cc31d3a267ca9c947d2172549411991430022462c44c912f1916267c731902b0802540c839879d1daa4fdcaac5539aa724fdcaac55399b763b543ce9072a73b420c3308a591ba210049ce8e55194936ee74692fb2a1141ce7fc85f328fa1c8481e907306fa36ec9315319a8fa31147318bef24cd36ee51995589aab398c933902b28fa31144e79442a45f398c815944328fa31144e79266a07b383439085f3207a5492824d0491d0648ba71dd08d072a38ea6deca210ce6426482a898b2399432e8658dbd1b763552865d3b11b6e36d46aa4d039f9222dc68155359afa35ec7d7953528da432c8c8920ca1d33f1c8744ee99cc640aca218da71dd154be798952ea2a31c5c786d1c5226154be29b8f7aaa3335f46bd925d2a5e546284ed40f2139364e66c91e8a6ef001c1348fc70c8639bc9bb92de9eab180c2ca9286a21f44ec887928ca2bb1154a19543b9c32105c73794ab1146461484692f900160e5497f92471d6650eca2b52f9837a02a4a2b552d92f63632a76c74f1c124d5497a946529da453472a84bca9db499c731911f29da3d648aa87172a5a4724a669357238a44c28ffd44329024d328a9cfbd1f163edc7e28f72a8d73dc48e4946a9e671824a2f5299a1924cac92d51ad9f9246b29fbc91d27ed4ac617e92f09cab34c46b554dba5ba49a4a4093d9173e4d32712cd15139e38949ab857b1b09389627290631eb24c32910c27924415596998828129d5336e66d9564a7b74f6c76e8e3f0c123eec66f8c45230a285c84688a31f163ed49f68f8326de510c9228fdb1b9232ec6cc945d1c4a3fc4a6d4e539dba394c72a8e4f1f1a38c47178e1d1f66382c896800b112a321421c906b239e43a49589299253e480457b90552132262c7998edd1f66393c72a8e0b225a3214900909920aa262c70e8e5321d235f421c92811f1a2254674800b22a638c471783a502ee442c8ff8edd1f1a38c47c1939b1ee6051c93251ffa4ba140c8ff8ead25f249948ae94011eaa364c3d8801d1412478c7f7886124bd45767dc8e0b225a073c9f98dc5190a3e4403b90a922ba473400390549e674ce49328e811d5a3dcc387910b1e663c346d989751b5245447b5925f143a139c7e893192a56478a6e6cdcd2a7152a697b94a8a4d755249354e2ba5ee38aa64bd565237e38fc7c28c9725b640ac9c28cd9066e3cbc85184bcaa8b5594aa28f2e9d9f3b747675527a476549aaa3d54719dd33b6aa38cec9e874bdc7a14e9d9d3a46fa675d2f719d54cce9ed93329fe738fc7f9519ba5ee466aa7ecedd29f93dd67ba91bea76b4ed48df4f459e8a46fa793cf27237d5186aa494609bbb38fc6ee550d9c7e5432711d2f71c45360e71f8d82a70738fc9c150239c7e408a749ce3f1d25389e71f8e269a6b3b7469a93e527d5403671f900ca95f38fca5750f7a1ee4812652cca524094a3e71f928ea5d738fc975508f9c7e423a872ce3f21c94cfe71f933e9e4b38fc79253af9c7e4eba8b6d2f722d934b697b8d2c9e1f3c3c8df5181a30246faa3fd47f2ac953ce71f94f2a6373b7498d52d99c7e4b629ead54527a950cea1991bea2b7456c8df537fa6fe46faa1ad435237d4e069c091beaa035524a8053a1a742) (ReplayFast.packedGroup 6 0x337c7318fd124e251f46228cab1ff236cca2a8f2d205e3c3c8b184bd2466434c49d91d31efa3322817d47d188a36cca2a91e31a2a556a938d26724e203a47b39083289e3f5c731926728fa166c6d99455205e478c7938ef11132517c9bc523395d605dc9195365a3a63df46644d5d9ff21ffc5758d5c9f571d2c9de8d4d247d34768aa8e632056510c68e8e632056510c6aa8db328aa3eac9b24d1da3c634748e48cb720414686a3e8c451cc640ac8d0944f20264684a27917128fa31146aa8e6301d2512493350138fee510a8d0d17128fa31146aa91551cc6468480992671baa398ca3e8d5522e2468480992671b7631146d994551e5a330466f8bef204a3c8c77892710022429c9eb8ffb263e0d0494e89b320794c7e79390d322c612f26ead1e31baa51f46228db328aa3454aad4dd5a3922fbc81050138e42166c14090131e323a3a8d0d1551cc640aca2191a11aaa36cca2a8e6320563eaca2151a1a6ca478c68e91c9196e40829b2ce632056510c6aa8db328aa455438b8e5b196e40927d5d47d188a398c4e790631f56499a6ddd17128fa31146aa8db328aa398c8158dbb26ca2754a24944323423eac83151a19cc640ac6aa8dbb234251f48b8936513aa5124a2191e31b6651548aa87171cb632dc81253659aaa36ec570947d0c06468428191e322e236cca2a91550e2e398c815944f26ca47246ea9025263e35546d9947d188a51548b88dbb1cc640ac7d5935b20c6510a98fcdd11cb6388ca21900b1b4e0edc70688e72892532477483a507d20a3444c8c8b002208cc86d927d24a642b478b8f9d28ba4c7c7178c531f824a1c0648fed1d7a431c0208f6b1d6d4c7e9429263263e39dca588edd1d6e4e7431c85c120a53dae0368f129abb35748694dd5a8fa14cc6225365a8fa311429990209b7751f46228e6324ce36ec731902b24ce4d94a2191711aaa51f43908dd522e22bec731902b2342499c9b294431b4e3fcc8f1947d188a35546d994551e5a33048aa946b19be3cd444c8c8b21b649f485686fb17de40947918d1524e2506485393d9029e3fec805924d1ed634440b18fed0db536ee074944ea6cb51f44e78c44a34351f462291551cc646848e4902126ca51f46228d5522aa46848e490210a66513c8b88dbb1cc640ac57094e5142e072c86d9023196d4d965f79266a34335546d9945522e236eca3e8c451e5a398c81591a11b6651546dd8e63205651f462293651cc640aca3e8c4501d21fdc9338fd128863fcc1d2859b1b4e51ca9b2d44f26ca175ca3e8db328aa337c6be8d7b19b2166c3908da70b9a3a3c8fa88991916004493f904f1e2e4eb4809927127ae434c8f484bca6cb510c83189cf1f72499a8d0cd1d28863fcc2cd8da72342513c07492671fa2180c8c380111e2e32e47fc828d26ca24ec869934909794d96332936521a6359490c5365897a4d94a1a8d6aa343369ca3e859b1b66515466f8d7d1af633643908e8f23ea2264645801124fe413c78b93ad29ca49c49eb90d3214612f268ed17128fa31146aa8db328aa3cb46608d1d09ca4684853823f20b936ee731902b28fa311457d83b7289e45f63fb9442a05f51f46228db328aa3454aad54e982c653a28b8d47d259e42e46228d551b6651548aa9171205e42e28b8d1c92042344caad4d559cc640ac6aa94431a3a45548b84d1d9a4234748be5171a8fa3114731902b288632ec79a91711ee245fa7bdc82b0ffe49128b8d1c9196e40826aad38f1aaa3e0c7ec8fbb28fa35f47318fd51b4a239c1cb91711c1a267c6738d5324da226464580110466436c7fd8f3b225e49e493e907724a642b478b929f2542450c7bd8d55271e51f4673801124023c5c6459259113249e48978d7d21b60e5c9368f3b1fb238347ea8e631aa6267c8b888e71f063eec815918d1b763ee480794c51b2e05dc1d292ef1d0e3a0c7e28e9b25f6470c9308ed51bde1cbc72b94e29b7755848b8938f1aaa51f447383971c1a267c7ec8fd51cc6354c8c68dbb20ea364c25e8c451986339c008918b1ff6418472394351a9e1154a2795270aa633448e54e47988a330c7fd8cc927aa434c6a18d4721aa391c9ba944f1fe21afc7f38aeb20fa472a7bdd2cf09c225d45cc939d1ef648b4946947b23124a346b78e0d273a41dc93e912f28fa267c4738c450be6395425e90d31e6254ac6cc8d97183a32948558d991f1a1e74726903d0d563dca855d0ab25a642b43558b2924c237bc6ff872f15ba3ad46ca52d3a07a3f9c90c863b2ac146268c48e73102a48247538e4f15ba3fb485f8bd51b324b4aa3dcfd928fa4e3c7068fd51cc6354c2708ce711323eec7c18da511ce0e5c4cf926d191644bc93c80111e2e48b49468f7b04664e745cc947b271e3834a3e8ce711323f647ea8e631aa613845cc8ffb188a4a346b78e55097a434c21e8f312432161cab0547ba89e17cca3d918b1cc640aca3e8d991b2e51e4883879d21563b547b992ab1bde3abc397547ba8be36fca3d92629c9f393c7e04d95a17e3fb2a95d45f1972498c5d8952b1db948b6746945d25f63e5c91691e09ef74e3c7dd8da51c1a51f46738899191608cc7ec8fd51cc6354c270939d173225d40088f1724f244bc7fd9061072e49b44cf88e71f0640ac7dc900f298a36646cb8ff90ffe513c7bd8def1cda3dcc1de8fc70556426c76a4f7ba71e))) (q (ReplayFast.packedGroup 6 0x4aea852d1eb114611148c2945d11423b4ca2f8fd71b9a492c5e089fb1336053c9b190a5283e3edc7e490f721053fa66a7947d188a115466194eb224a3fc40818da52a864b2c5f89454a45f174c9114ee19f9e2e3c85b54d98c121d3c7048c45002253648578e311d0e3a348f5938b222e4004770939f9eee45729edd0b91cc640aca3e93db259653d4a218f0b273e5152862ce63205651f462280e924ce43149178f0b28854316a3e8e63188a03a49339465215e00448c28a172322228c58a86651fd61d3c7048cd9233a12f4815938f28aa140c30190c50fee3fa4a218281288e36ecab293a51b7e38147fc8ff11f0a46dc869900126fa442ca8251e59aaa337ca3e8c451cc647948d492672982398c6aa8cdf23ca46a48ef9266a98303a4a2751a9a596382466c919d097a3f7c7c58e632056455438b91c528fa31147da8b1522e25194a2188a3230a418c50b94551f7636a47c1922f289e32ac65491a928fa31147da8e63205645c4a21906328aa36a47c59465114638247dd945d1f063c944bd9185142e32ec58a84bd1b9653048e585b917920d3ca96905d23c634947fa90d30ba653749118ca51ff2307492251a99e224cec84a91a921a63fec7b98ff91eb6474a7fac3411fea063caac522fa8fa1fdc62251e59aaa51f4731902b188a4794a27922f28fa31148f280e9289d48be93391710fee510a8f2cd5528fa1d3c704952b23ca509491751e59aaa398ca3e938f23be499c4ea91e4a3bf51f46aa952b188a3f649c14cdf9aaa398c815947d188a337c8ef904b28fa311493c947d188a398c815927d1aaa51f43048cdf23be2bec7ea8d891c263ba468e8a23237534766d38e1328ce3e5468e527d939e510a93cc0e9289d412e9338fb5162a412ca219279280a418ca2a5279a8fa3114731902b2096510c3fb944ea09745c4a3e54cf9c2618247c5945d299d54ae4cf952aa3bf337c6aa8e63205651f46228e090e9e477c6aa947d0e9e38249678cdf1cc640ac7f8904b1fe23554a3e874f1c124b3c66f8c451cc60b0c6c4899f29d62264008912f24f249f483b90af1b464fe48f5948324ce336ca6c8e550d523a348f084bd2ab24bec55c94e92395412ea2182ed03aa513caac86090d5241348c2908d142e150c6bf926713aa3ed48258d9921c1477e8ef94431fe60b0c938947d1cc640ac8ef9443133e0b0c3a78e09259e3114a3293ed27b642bc8c88dbb218a513c0088ff9074a3fa49d391b72ac22f5caac5271a4ce336c08194eb29b238e48dd51dfa8fa31147318d7f24ce4f6c3fb944ea7b751f4a329185142e2c547da89d527b6180c8ef53dba8fa519470490b91cc640ac8fb93db271d35fea3e89cf1889337e6aa8e63205651f466f8d7f21724b3c704874f24e21824a7a9443273e51547af8fbb1b4a3fc468e94f69ebf35fca3e8e632056337c85c92cf29ea510c6aa92710c123114661874f1c1251547dd8da51a3a53dc2a99559195648ea9cfd47d133e18243a78e091cc6332c66e8f2723ee499c3018dbb28ca4e7c8c290af131e0044ab2523b9a9a351c91d8728a9eb51f46228cc329ea2cdc7af5271a8fa31149678cc32172398c815944f19b614249338fb524e251f46228cc31e1651545f890d4a4e3510c8318f5faa5a3c926bfccdf1aaa51f46228e631afe3d7c9c792711e16267ca95926701d2513a938cd5528fa311466191551e6a398c815944324e24724a348f5f271e51f46228fb5162a3e0ca329185211a285c2a191152016481c1ca8e73227e46ea903d5590fee4ef4a2787ff154e481c9225115a8fa519484683951c123e2c7af938f1f7636a4451945d1f063ed462291151a4a55643fb944f0d52523c9fb913d29194456a3e9465211a150c8c28a171c123e2c7af938f1f7636a4451945d209e495c7c18b151f6a2cdc8fb897b19963f7c731902b22aa1c5c8e28c450fee532ca6b944f19ea342c88a8ff91ff6042c8d4924523e6530460e84e71dad35fe6aa8e63205651f46228d7f1b66515490c8fb5289a418ca215219a8fa140c6aa8e632056311493392192a56273ca215219a8fa3114074944e9aff3554a3e8cdf188a398c9c78fbb1b5235fc9c791f71c12478c731902b28fa31149f69443197654b44bd8e55143e12f490c944e9aff499c6bf8f9d01d2513a89ed41d24c53b5e89e8ed6a4e33dc4690917e9ebf51f46228e63205636cca2a94f51e4e510ca269266aa571d3c6d394151f2a3e76161874f1c123474a9252199cc640aca3e8e0923c651949ed8aeb21a61ffcab08f79188a3cc47fc8f8b1f7636a4451945d215a49547c18cbb1b1a32ac7f891d31ff64ceca6091cb1fda02f436d8e732ab135be6f58d6f243153268c08cc899bf34c46644d1d9f16322ca2e94d8a34334649a94dbb8502504a8b8ce09289a4fb26aacd5522e236ec8d08d1d19be45c468e8da728fa35542cd91a11b7645546228e631fa214cc5f7944f24ce17cc30182812992461c44c8c8b002208cc78b8dbf1f3a54ac3ff947d188a3d7c8ad95609ebf36cca2a947d188a3d7c8e48f0f19913d7e140947d0c06166c6d385f3230e004478b8f9d1b7e322c44c94c91c1a4d6ca2f945d214a498c7af8e770f3a4b948008bb114664a1c7ee906f1a3e5562a95d1e31c1a517ca2e92632a5639dc3ce92e499bf40947918ff928fa31146d994551e5a) (q (ReplayFast.packedGroup 6 0x4e3c6aa816d1c2e398c93393a7046641ac85381cf202d4e9e62294eb274e154c8b1914f19b5429e6458d55185e4be481cce3926f13306731926728fa543c622945519823ca489d8cd9233a12f48a690392596026c7939061214e50c4967944f1ff6434c1a091411ce64db281cccd9233a12f4a3e950f271e166c89d8d55299e40e4a67914d2a1e4e3c6aa816d28aa51f46228ee30e42040c69a8e931b4e12c47fc95449a6b51f42cd8d5502da385c892823320d634d281cd1ef1fa2254c0b68e17207208cc83591209dc7398c933947d19b63112a67d13b2a363552a87ce6324ce40aca87947d188a398c4e79266aa1f510ca8794cf22763554aac80a9037a4582a67d47d188a03a4a678ee30aa6513c8a68e5509793b8e6d28d5501ca385c70e947d1cb2322c119906b228637ec97e8f9728ba53e44c28ee328ad533e89d9558aa1f543c72a84bcaa1f51f462280e92172398c81594431b4a35540728e1719ba3c94794913b1c3a45348aa944f0e2e543c645823321b63e84a678d6920d6434c5f79025281a374433093e92016502c6e68ebf25964004aac8d8f23754fa6731902b288636946aa80e51c2e38749f393e91f2e5172a8dcc2f2a3647ba89dce63205651f4622913b2886557c93f90c5097a4534a3e8c451cc640ac89d944319c61fdca2781ab1aaa3ec48c5927f218a12f48a6947d188a398c815913b28861fdca2781ab1aaa382ca2d900b20d2321478b929513aa34c4664518b9a4a350c6988d45199242d4a0281d5259d557e4e79266a4ff49fc6718f8319ba3c94a2d8e63205644eca21947d188a32ec42c952d23c642e46558d4d1b524cec7fd8d472abd49fe6aa947d218a12f48a68c451cc640ac89d944319c61fdca2781ab28b63e0ca3a8fb103962254832929521ba337c9f38ff91866434c8058ca52ac2398c815913b2886431425e914d22aa1c5ca3e8c4507363de48128dd11d1f3d8c496922899c7398c815913b288651f46228d5528aa273c9338fb120c5516e731902b2276510ca3e8c451aaa52444e79266a277355489d816d28b53e86119906b1916369c70b8e1d12ea4cec7cc8fa11bf6517495c5487a3e24e04ab0513ba8fa311489d9455290e42e468c955aa6fb453496790d3272a4df2a43d47d290e1c84622913b28aa33046aa938f039e398c6719267133e385c86284bd1c3a369c74788991916004411990db24fe462c8359017219e3e5c7cc8f9b1f6651749e8904f188a330479493ad068242dc7fd90a70136440a9e8d0d325724f4404d9430a7a34f441178cc8a573186c27a9456a90f51f46228e6319c6499c86284bd229a336a830d47d01d2311289dcfd119ba3c946d28e6319c6499c6aa8e17218a12f470e947d188a4c1444c8c8b0466436c835913b28fa3694982823320d6226483b8c8b19ba3c947318ce324ce267c6aa8e17218a12f48a68e1d1ff64184a3e8da5260a08cc83590db1916267c6aa8e171c3a521c7f8947d1b4a4c14119906b00224a848c58c8b24a6226483b8e6319c6499c4cf8d551faa440470b90c5097a45348028e1d188a38c471c945d1f2e37ec95c8e6b1cd23fc48a686330fa6513c8e581511fdd4ae69bc883b12ea4ae45e190d719b63efc7815487a90e381c7f8889920ee08cc86284bd229a51f474d8e951d4e3a9488187d3239642fc3198151289d41868308e691cd63a1c746945d1f2e37ec8058c9d229a04846768f1f17523ff41a7944f29ce472a64ecca10a0225d412c8c9d217238d496750619ff6418486d823319ba3c947318ce324ce51f44cf90c5097a45346aa94871d42402c74d8e951d4a440c0908ced1e3e2ea4095834f289e434c8e5815121ea131c87d513ba64e3e647d08f871bf644eca2e90d32016515c8878e990c3644248f1800d27a204842e9812b27b71d2c91553d1aac24e046644e35a776472a750c23320d6436c6458da51aaa385c70e8e07a25a4bf4a7c93e91f2e18e4a2b8ea11c0d440e6988cc8a90f41ac1a88e9509ea53e2671d47d133e355470b8fd5218a12f48028e631fb23ec44738ce319ba36cc66b8e891f0636946738d531e4a402ca438899191600441198ffb1d363aa44c2907725023c5c9609457252a403c7358e391ff22f0c6cc8c1d26f242448818ced19be38d49e84ce3a8fa239c86284bd229a3554622938f28aa404487393f3259e002c7c28d4d21b6434c9ca8ce327ad431666c91e899c73f6c6aa8e1728fa53ac7f88c451986550c9828ce31b4a51528f2cff11ff61c9caa14d559aaa453472a84bca60b267c7069124a8073b1ca01532992ea4ca291dcff10be6154c91d9558a28338342f98da722825492796cf2d2609337e7c18fb90ffe44ca8c3d1871bf240e26aace63205651f46aa8cdf1c12479496790c5289e18249ed92671afe510c4cf94d91fd200cc8f591851dda398c815944319b2467425e8fdb1fe64b2c7938f2528aa36946e58dc7243e3fc426391cb069e3b84869812b245d3bb6a759125020636949658f2728a93fa6a3e8d5519be479496790c5289e398c81590b927b6499c6bf944329b2267c6228f290c12330c7048cd9233a12f47c59155222e11546a78fe91fb63fcc9658f271dda3c94a2a90d329023eec6d28dcb1b8e472490f8ff1098e550c8e587f9069e03548529001154e0b640f494331eb63ddc85b8eb91d0e) (ReplayFast.packedGroup 6 0x34ca716d55719d238b492e528b8cb62b1c9455241a006490487d4d59a39e42346ac90b8a86f46f4a3b9266a5c72e7c99f52d98d9a4172a01d259280553c6a7892d89e5b3c9c79692d89cdf34246725417a82e3edc7e38e151cde409c97993cf03864b8aa0bcfb71f8e385473790992526505c4508739286d3f9e7e38e770f3a175c94952df931a540299bce6f082e461484690af072a491c768902d1f964cdc96f8fe723c948de50b88a122663e8c91b53afa07e51f264dcc9b22aa1c5a64dccd3238a44c2669ccd3193633349d75369a6d2395425e914d22a94da638b91c4a03b407471f93689ca70edc7294ccf9a9a1d2c91f549b9f5200cc70482f12936525aa78cf27275d3f3e7e794f0a64339bc7e780852642370a9e7c6dd279e36f2847d2dd22be31148478ccf02de37a28e8d0cb26e647448da5267a5ba37849349267199639048b94ccf999e33549d75373a19647449b950c390b63a047d688471f26430a729cda70586486a94fd0db26614b9e3988fb31c16073c97f8c8524022254a0092591b663f1484c905525ce262c040929f0bae5074763529f8e623ecc70581cf25fe321494f91cf112a394c36f9338a057378ca9e4e5da5e6397497a520d9af635f49064e038bae380a6f1cc99199e33346f14e4b9c9a392a731d52325b94e9e8aa8717238a44c496e4c99a2be4b7489891c50e2e45548a68c9909793ffe7058faf1676525aa91d5232261367689c9442a7bb367c6ce93dc9b334284858920d1b323e0c9225193984646f48c99214aa0f541c97951eda8ba4aeaa46ce1d23da5232a3ed11f1aab35547058fd128fa31147ff93a71cc640ac6be8d5527063ec4a2190631e4a512ca2a94f528e2409489d8f83292251d46dc900f1ff23f5c60e9223274e398c8158fff288635549c18fb128fa31148318f2512f639540ad84bd194a45342b8915524961c5c4cd8dd0a447478c59b92230ae239546525523aa464712911cd5527063ec4a3e8c45274e398c8158fff2886418ca2a94f51b523e0c792897b1fb2342c911900b1ff64ff289dcd5527063ec4a3e8c45274e398c8158fff2886418ca2a94f51b523e0ca48913b19b2072c1f7906b1d3e502c6b4933b20a23fec25e90d31e623de454d8cab23a553d6731902b1ffe510c9d390b91caa53d425e914d259d3ffe6aa9383292251f46228e1711ce3ffca758ff1271e3ffca3e8ce727054e3e9c7945520224fcc6c38f851ff2325c9f784bd1a864df27ffd47d2706239c6aa8e171faa4e9c7ff94911f6244ec6228cd91132322c0088233215a3c5c950906b22864b046dc925127fe448c7fc900b28164024a6791f7271e3e0c6d28cd7212a4cf488091c322763554aac92f91c7246ea8e1d33b130a470c8ce91171ff63a6c25e8ced251a42448a68ff11cd638e473390eb20023bbc9cf8b2915ba4b3aa67c1cf1aa94e9e9c1913b1aaa4e9caac94cf0466429c8359250a99f4e9ca679163097a44ecaac947d2706239c6aa8e1729223ec462294eb297e339c72c8ff1271e51549f990cf1b0e3e148e78ff926fa325c6a7940b2ac24ddc8f854bfa74e35549c194911c2e51f447394eb19ce4c149c78da7297e4b3c8b1914ea99f51f49c188e71aaa385ca488fb1299e5344744800b271e436ca5f94eaa74f4e9c72a84bca74f398c8159443274e4e3c6aa938329223ec489d947d229a47f48a68e632056510ca3e8c4523d2398c8159443274e4e3c6aa93831f62382c8328e1907de40e483594cf1d3d38668328e632056510c70c90b91a2e3554a3e9383274e4e3c7c181ab292251d4705914d22aa1c5c8fb8c4519763ec489d8e1d1afa36e486e900f19be3fe461989d521a64e547eb8e551e62512c65295592ac23de48e98ffb267637f47b98deb00164614a3290251ba23d8c4cd892d1d9238dc1328f3d299137ae6aa938329223ec474f93ff037a39ea8f4c7f7289d47f696791fd28fa1fdc62251fda89e06ac788940521a65564739818f23fa47a47fd84e1194251f46228f31270606ac6aa81cb1b7237ac1178cc8a3d335549c18fb1227651f40d594052ab236a47c1949126761b749fb9378aa5f0034a9750659aaa51f49c18e632056510c9d3938f1f0606aca488e1928ea382c8a691550e2e3ec489d8c451afa33640e5889520ca36e486e8e9f1ff230cc86993952016502c8f4952f194a512c7bc9559204a37046e887ef1ec648a270cd38328fa06ac8a691550e2e398c8159443274e4e3c7c18d5529223ec489d8c451afa3c44a0290d322c60034aac944b1c323e24a3e8c451e624e0c0d58d551f6250146d48f8329224e6c99d8ffb2072337c6b78db89f13072c44a90651b723e2474f9231204a3fe46198dd120163de47478ca49adf3fe46b750399aaa44ecaac8e1927063ec41f7906b1d3e40e497c53a7a8fa31146aa93831f6236cc8319454a70751f462293831cc6499c89d947d188a55649d3947d1aaa385ca87938f02da44ecaac9431281655847d9912d0016436c72c94551cc6499c66c8f27259e453485184bca74f4e9c3908cdb229a326425e5431a2765564a18913b19825564731926728fa543c9c7859b1aaa05b470b94551e4e41847e8911b271e35540e7913b2ab205b470b8c8b046641ac97e92f91c7246ea88dd4eb21b2154c88d54319fa24e9a72ccda7102a39629d3d47d2a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x4dfc86990971dce48f4a278cdb02de37a2720d01d19364b747208e271ea249a466690caa883409441791e3259e51042c294fa9f0305bc6f44f21a04a326c80e8c9922aa1c5c89c94430fee1b846f44f41a9ea34dc005889523da4aec7028d631c5a47bc7e493a121a54ff67c5800b27fa2252773cf8b1f921b9c84c88a10ce64ff68c28e2d1d224ff27b0cf61193245a47738b4d18c246ec88b4ee7a04a326c80e8da71c163ecc70e90e929c249449ee944f247a03a40b78de89ec33d845a68c611dcd3d868128c9b203a32647058fb324ce5234a278f61001646147e892f29ec3494491e8cdb02de37a2773d1bb222d5236812947d193640749338e0b1f664f2c96790b91f1632648aa87171a6638744178d5925e6001c451918500164f7ca7092ff24a253447ed8fe3247a52348f88f27238a374477391311ec245cc3308db921063d047948f211bd136e6a7a8ff9025636e2a46ce311f8e43b473a8e2ca4cf409464d901d1c163ecc64c91550e2e34cc89c944324ce382c7d993cb21723e2c6998e1d1ab2001ca468f8b001622548c28f8128ba3a448de92bb21123f1c37395511ee552369ef94e125fe11bca4b88a3230a4ba40a4948d1f4642643ff85d72449499ea2787f70dc237a28f6c00b23da225291ed02522aa1c5c91e9266a7bb369c7c58fb31c1620bc97995371b565232874cf8b00162254874918528ba3a4495d4db9a1323f248695169a04a326c80e8e0b1f6645a4a278c9922aa1c5c699913928861fdc3708de8a1d339dc87450979f923e1484b8f730ce545a67058fb31a6652ac6cccaa71f163ecc70e91bd0ffe308c45191852322464c50b800b1b3245a46748e771b7239e473b8e67184608cc9ee8db71af6169c1f78b4f24c6515c2d981e91cc239948de8445225e3b14312884723ce4c8c65c4db9914646f40f49028a95740948aa8717296648f68e29130a447488c91e94aa9ac7407c7468d63203148f6a89923d1b7248f4a849017255e5244812918d188a330c80b800b21b622540b6899f1c1642a42998cab1a9e16d4a278fd1204644947f881030aa6479470295431bea47bca0087f9203542a68128d5502da405c7d9918d190a4804854800b21b622540e78fdf2002387c844951d29ea311466186e720464e5491d5509a2ba42e26dcd025241a41ac9288c4522aa1c5c5f791c522624e32957d0250016436c0b692cf1fa24c5291ed02522aa1c5c91e9139196d410e6a290b4a08f3f2484b523da92240948aa8717188a398c7ef8d7d0a66513c7e8923d1b0e411aa8ed44f2a3a145c8215089a13242247e28fc728ae1b0495d523d8ffe2fbc91e5513a9221ef43989160a087100424a904319c1512e2818c451afa3f445f7944b28be180c93454aba446400470594ab1aaa409470592232002455438b8503039e47148b28faf0e9e42142229185225e4784a899490a95740948aa8717266237748c294aa99b3269c03c8ce0a447488c66c92af281636e48128e0b188a4b3ca849025188a455438b8fdf1a8240946aa816d259e369c8f18721280e41b26a0c533289d542699890db2a4a14cca274cd9a4463364a84900b2816347c6a68d4522dd36e68058d1f1a9a35148b752afa04a455438b92af238a44c2957d0251c1631149578c451b723504906906b24a22fbc9c652afa1724574998920d21b641aca929251289e4b9e074938ca2bb05b480b800b21b63f4498a4d41a04a31146a08fdf202e002c6428439215252447d992e722b936e681292cf1c1631146dc9025259e05b480b800b21b63f4498a4db9a662436ca928533289d542681291550e2e54248e29130aa13409462291550e2e54246aa902525ba311466c8fdf1afa35ec8aa87171b72350483694912492002c44a8c850872497485492e722b95426299944f2a1252447d992aeaa1344e465b52af8a06073c70592ff00164abca848c85240210e444a90b923b64aec629875f1aea4cac75b8e5f2a9d4576299944e9a83344c6618f351a824572973d0251aaa073c8aa87171c3e41b4200849519c2269c0a390291d6e21ac74292e69ef33b6ca214cd999b24144a484cd9a04a455438b8cd9227232da828c7bd0e62458266cd0251aaa073c96791e31fbe31148aa871720da10049248fa7092a225464290a919c2524481289a72052476c299944e9b733ec464f534fa55e140c200849523c2517c95d50439c3e473c21c800b134e051c814936d21da410c32192e6a44740946aa91550e2e488ca9a91c522c9488e911934f1b7252429fece672575550600593311f5e3844aa05223a04a35548aa8717238a45929a7d0250e9e3ebc7058c4522aa1c5c9a7933122724614a2194970fee513a6dcc7bd0e624582a48cd5f1aca4d8a9a7c74f1f5e382c0e792ff001646147e892f4aa6b40948aa87172a6a4d3c89c543b9f5e50ea89dd331227637727f3c86b1fcd44ee8c29464a96740948aa8717227252cc9c64c9ba04a326a80ed01d204b4534a7ace5509793c967b681f720dd327e81592d6a02f073c80b4dbd912a3ecc92494e11b794b5e96b90bb193d4e0e06391e2a673520497193d8a36b15ec8da4cd5a752332e8c8920ca36b139499f4cb195f612c43468cb0999b273c4588de8a1f7402ca119360a9e3095c9874cd3a5ba457c66990cb24ce32fc59b952d139e53c2699cf1b112a) (q (ReplayFast.packedGroup 6 0x4b646f4549da1960bb43708cbf266637a4831933eaa9f38249678fb71f16409c4518445230a475c4508e8124c6269c861954e9d033c6c7e38e771d0238b47de9456a8fb34f49d791c90e2e432c6e8947d29524cfa6abcd3d0e2e3c6c89c87f72885332e6228ccb289e03a41618e131b4e35f46bd88a3215e4974008859b1aae449490f82811632139c775949d1e1e47c2665ce131f6e4414553859b199642129b2ca2b26c950fe698943eaa9f553ca2b543fa92250fc7b09267240a311488c92cf19863cd469e946b1e4634548bf5119a71642bc0088d7b1afa228c92e844505861d3c88c543fa92250fc8008c451afa35ec7b091452726228c8c2925d142e22846b58f61287e451469f92cf207e31126b5d1e31ad62c5430193c11e46504c8aa4d3f9af635f48009393114649746228d3d0e2e34fc8ed8f23244640a269fcf231a2a556c8aa543fa87e34fc9339560a87f52446228d7d1af63d84a1f8d311a7a1c5c6ee913b1a7a3d8438b94a51ec2311469e8717238a3c8c8b28d1528aa46cca21955b2a455296a5292ce9bbb311469e87171bba31147b08ca5188a34f438b91c51e4640948b29455289e3554a2180e924d1329681f92cea87f478ca1f8ca51c121d3c58a9465114611148c2925d225e285c45085030c06540c9e08d3b289e411c869937f0fee510c8d894132a45499e85c8da723c638344cf8d7d1af6499c7db874f27160b0c8fd88a3088a4234857925d225e00446e98dd72a06487c9438ded1632139c730949d1e7d499e69e8717238a459269fd4911ec248149c590af002211146bd8d7d11464974161874f188a3cd469e946b22324b3c6618f231a2a45fa779cfb7154e3bca88cce0d133e34f438b8ef11b4e4c5490f8fdb1ba6375c42a94a11e46503c6e852059a7a1c5c8e29164a2fb03a4934917ca8273114a3291851142411c8698f0f27ae3f6ca0983a51991329669e8717238a4592a1fd1451ad71d3c6228fb723c6330c79a8f23204a4534a2780e91dd649a48319442a29b3edc70490b923c6525c8468395284655646a49396a28b34f438b91c522c94d961249532a94b180c7dc91c51e46459458a9465230a285c45093c1294a3114a27866522aa3cc449d93d71e1e3f6ca098ff9074a4d92a52d0d302ee52929e0cfb90ffe2a9c9e052939cee3f1c7dc87ff10d64a4a8d9c7f7289d377699891391bba4614a218e091f6e1d3ca4b8d54a07f330c79a8d3d1ec251ac7918d1522fd447e64c90631e1a3baa6aac7f7289d554ea2790252aa63554a2187f7223e40fc8d99145229a35ac25e54558e9e3edc7048aa7292e228c7ab9029244738243a78fb7292e42342a18aa711463d5c22286090a060df47999215092a175c6e8945123e13d867b09490a5271e749494f619ec21ef439891609ec33d849118c9928aa513c29985cf1bd15156a2a8d3d0e2e382c980943f247a378e6f192d6a87f3ecc928831107aa1ffc0058c851e2e3dfa9cccae317de37a2a2acd3d0e2e3ecc7058d33227232da72dcd191f55398e69e8717238a44c4847c0e9211d474664d91d0a04b409473153a7a04a4e9aa91d0252a463b6a6aed4f51ab9432e64d90caa8fb51f48128e5aa2ab409471f91550e2e47148988db328aa4e6488f9443287e1fdc8a24cdba04a336a836d06d1aa94e2681293889cab3954652547fa04a51fa8d8d0251c7e46c2791d0251e4651f2939d4f51c7e49ca9d9d3b31aa95226a44947ca94f3954a539204a4eb326c93a50d3a9ea434a9b5d0251c7e4daa80ed01d19364462967d025259d3b0e64d8ec29a7b40948aa5165a2ca35528e5d4f52395513e812944e9bd3407464d8de89ba33744a3e4f0d993640744e78f0ca2d340946aa91550e2e47148b24f61a9223d8491191690f7a1cc48b05169a04a3ecc8008e0b1c3a32648aa87171a6637747c591691a6e34f469f9267291a409464d901d1c163ecc70e8da721d2538492893dd247a513c0748f80a91b523481294f5259e382c7d993cb1a6638744178ee71ab24bcc86980071146461400594e124a2534491e95511e56454c65085d31b72474aa46d44f291a002c7008f40a4cf40948008e0b1f6632648aa87171a6644e4a2192671e42326c80e8e0b1f6634cc6cc923d139e22c46f44f21a89e3ecc6998f209e1b22c46f4548da04a326c80e944f24a248f466d8f809e8334dc00588951e82342495d8d771cd2491a748cf8b1f66382c6998e1d1f8e39dc7168e90a2d3409480091550e2e45a4a468f0d204a513c84b9161204a513c7c58fb31c1634cc70e8fc51d2238b473a93fd24a2333491e5169a00245a49334ccd99b6423a748c8a31d2236f284bd4e100164614a14923d01d2423aa46cfb31c163874a4693dd1b4e43a4a704f619ec252443de873122c13d869119491204a326c80e8e0b1c3a32648aa87171f6634cc6ee8f8b1ec2425c5538b4d0496513c7a08ccd24a248f40748f80999b409464d901d1932455438b913928861b843fb8de8a12f53d48128c9b203a3d8469b8f8b1932382c7d98d331c3a4f2c84b9025193640747058fb31932387466694f51ec234dc7058fb31a6638746cc8ee721a64dfc8f194ab1f66382c882882f0b0a43e49794ccda89e33346d390e924a248f4074816f1bd133368128c9b203a32648aa87171f6634cc89c94430fee1b846f45097a59e) (ReplayFast.packedGroup 6 0x1d3c704900b22fa536ca2786091bb65562a01cd4d20022a9c91f890b289d38fe6bd8d7d1f6e31148129147114649742819185142e111489791d70e9e38246618f35201634f438b8e3f162a180ca168dd11eba388ca818f912aa647ba71fcd7b1afa3edc6229025228e228c92e8503088a44bc3a78e09201645f4a27860929b6376ca81911eaaa7348c9cb930919f63f8c167542d87e6338457e942ca23f3e448f74ddb8a0644bc6228cc31e6a40149cb8cfb09e60b3c7528ddb2505536e69e8717238a44c4812911f29b53e4647b898728ad451e3a78e09188a5194a4b917d289d336669e8717238a4592824d0d920914e469c88b4d18c240a29c8d00b23c63d8469e8f231c4638249678d7d1af61c5c9c888a324ba140c7049391230a285c222912f23ae228c7db874f188a37441f9849523c233648a38ce124c63e4457e8d3723b6554c58a924499ab4eac66a9464a757478c6aa94dba9b6510aa1fd43f22d24eac71f94911e3a500a71fcf1d27563d84a1f94911a7a4ebc8e48e3f26d244c271fd1691c7e2d3463090289c7f4b3c8f191691c2634f438b8e3f1a7a1c5c8b4954f1f6e4b3c6d391e31c26441441785f30d361614979921b2a6e11147ed8dad1b5e475ca078f051ba1553ea2792cf23c6384caa7914d247a2814a1488a3230a42bc78d88a1002252ec823948b21a64e84664554fa2d2478c69e8717281e374469c954e9c7f47bca8f83950dba4234a148e3f247a4534a074e3f9c7e4e448138d2f1b0142f6709904d122642f29f1cf5d27ae53c6a78933e9a873edc7098fd125e54d9e7098fd125e54b8e54792e29ac335849b390b0a807500c5a68c612051500e7b094031a8644c469e87172389350e7098fd51a7a3d849d791c928d6350c7db914d247a2814a1488a3230a3c6c50b88a129764f8c79b4d439a8634f438b940f1ba240147db82f1204e228c22291851e36285c45090c11a2a3f64a4092cd28324cfc7f1814f198a4f5c992918121a63e4c66488b72131430691e8a05208e434c9eb933f155e43049f18d311991350e6a191eea807500c9b49130a80742e47099403211a0e549619403230a22842229285225e228c78d90b91b4e3edc7098f8b1a7a4ebc8e490051a464b7c7368e691c723a349b2945d1f3e426482a898b239a0bc447a8fe326ee4c24a5d8f671e6e0e9491e52dfa80642bc0089185114211148eb908d114642e46d38c991c2634f49d791c91a8a351c96f8f37076e545ca2b8d031fb64dec77b9199239620bc5028fd315724334a27923d161203a46f44d039a8a4b7c79b8d23200a3edc69e871726ee340c69e87171d0238a46e890d304ae46b2681d0291a06434c86193d7249e3742961d51f23dd493e12b933ea5bf348c96f51ada7ae4cfaa01cc991f6e384ca1492f3247a20bca2780e902de37a29bbcfb7261650649b0923d1e6e2814a149185142e22849f14d439a7a1c5c7b093af2392503c6e89027211a0e546a18e691cce491a6a1cd3d0e2e3d849d791c9281e3744813918d1a86409c8c288a1088a475c84688a319324ddc8e8904724c6500c86194569a8748f4a40933f1a8634c466293d71e4e4cdc8148cc9235a434a79bcd3119914f8e1d2877327c54f167ed914d284e48f28a6d48125c54eae9d59490a10b44c464c90851f5251f29d5d43f1b0632648b493ab23c63ce48a6949d289e2a9c69e8d63287e478c8b48fb71ec24ebc8e48d2128d63fac9e28d371e6e353c92792c32972455c9bf90d31f923bcc45091851c8a4aea9e2cd3d0e2e471489890b923c64f147f881d5166e051411f91cb282e356caac8dd11ce647549db514da2d245345a68c6120514536a1f8c991a7a1c5c8a68d3d0e2e4bac8e29130a5d750fc64c91692756478c79c8d3d1ec24ebc8e490cb25d64f128a6d44f229a4714898514da29a432aa4ec7f71df71b846f44e819c123edc7c59027114646144508e80a82f38bc7ab88a3282e55626c1cc991a7a1c5ca2191391b063bea8a6c7f70dc237a2a5ccf371d394bae85c91e322d234f438b81d5028a08fc8f791cb1ce6508c8ea92eb276f48f4a548725276e4cfa9e2cd2119323edc69e8717278a348464c82f1204e228c78d94b920ba32b48a68f351bd14f166e894a9267e418c2728de9195a41729d5cfb7193234f47b093af23921c5c9d593c5154e513ca4e91c522614f167db8c991a7a4ebc8e48717238a44c4865947d25b23fc40ea814523964f149b653ab9a62326469e8f610e2e4eac6b191c5226251f4aa78b4d18c240a29d5d3ab169a318481453ab993234f47b093af23921c5c9d58c991a7a3d849d791c926824b3c73b8fc71c5e38247db8f571fce1e74949949b279e3324966923ca683513c9a0944f1c123edc6ab88a31fa24bca9a0cde9268234f438b88a31e3644e43709442a683409ca3e936922614eae8e29131219651f49d59027211a0e548c288a11a7a1c5c8e29131259e508c8f790291e121b9c2eb87ff21a6332496e898d259a34b493493572682510a9d5d44f1aaa1b846f44d5ba03e3edc8f895590bae38549a5901b1ab640640a390e327553ce664c8d3d0e2e330c65f8f391b39421664c8d3d275e472489890cb28fa5274a27918d204e228c8468f1b072a52e49fd91cb210a32fc6a681d527c142168f7878500ea465296cccbf1a2a4ccc99f906309ca))) (q (ReplayFast.packedGroup 6 0x4c26a488d3d0e2e3ee467d900b287e3d9468d91c5226233ac67c8f6128d64c247d6943f1f72346c67c8d3d1ec251ac9848c45198645fa7d6d33f198a45fa984cfb919f6402ca1f8f651a364c2469e87171c4637447d691c522623f8c9d98fdb19d64b3c9c1814f20de3f44800845d289e4394a1f8fb919f6402c7b28d1b26124e0c837845d289e3f449678d3d0e2e47148988fe327663f6c67c8f6128d63114200839b194e4934688902b253e1ffc41593b1288632e42818edb142e072c59682c7255a4acc96391db269e3c4c7f691f11bf209644ce86daa0573ee4a1f8cfb20163d9468d9309270631145f7840120de1174a278fd1259e34f438b91c522624b747f1902b271a49a44cf8ef11c1a125444c8c8b225e517c8ed91e11da943967ab933f236a48f41638d830ffe3834a4285f321ca226400890db210e44bc78b9201246e47c465c90672aaa3a8c24c91e125193ee67b08f2299f7524464c8cfb1f7233fc95f9133217234f4a1f8f61275e4724a3593bf200252dc70687ff07aa411c7ed94851e323dfa823c5f307aa411c86992930ffe34f438b91c52262346c7b28cf9260e4f5c99f924319e6095c6e88cb3198645fa659cde9196635146a3902922ea216c78489a723964a2c10c54b788ba513a9dfcc9919fe34f4a1f8f61275e4724a358d1b19f23d947808de9198645fa899cc99287e360c1cd82851bd14afe67d8d3d0e2e471489892dd287e378c91e4fb999fe326469e8717238a44c4a1f8f6119f64ebc8e48d1b19f251ac7dc8cff1a7a50fc7b093af239251ac68d8cf9198645fa7dccde903ee32b46a48d4522fe416c6628aaf267d3dfe7dc8f7ea08f1ffc8238341257d3dfe7bf913311424efa67fcd31193250fc67f9491287e52dc299944e99ff37a42e7944f292252de67d8c99287e34f47b093af23921c5c9ad8d831c1a4b3c68d8f6519f251ac2f994b71a3633e4653917ea96f37a45718f011fa248f480090e51f721ffc9499139222e387c8dd917f296e33fc96791e31bd22b8c91e9293222e46ec3ff8cad03ee34f438b91c52262346c7b28d4520b62abc242933f1ba23c547848cc91142436c7d254b7aab252dca79934b1cdd4d6e142839b1bd1403669e87170c06403294fc8e7259e369c8f18d3d0e2e4ecc7118fdb1ba24c149ad929e99f750fc6228cfb1a7a346c67c8f6128d6329c8bf502ba0563baa67dcf611e4550fe69e8f6128d650fc67d9169283e4c2ca488d3d0e2e47148988e131f164ebc8e4900b1f6e350c7db8e132016345499c923d140a35cc74c9445015e500c9b64d43a172369c6a188a3088a461484690af23ae44bc50b83a10022464c6918f67247a2814a458fc905e24f6475492351b5a36bc8508afd247148d692d8d9f243e436458c92351f7a33a27e4ce131f6e34f49d791c91a86228c846844523ae44bc80591931a463d9c91e8a051d323f6c85c90af0022522c8c283a1142e1c5c8e291311f1637447ae93e3261e434c7f18fc902ee3e147b990a122a637c492d8d9f21b202947529234a617507c64c8d3d1ec233ec9d791c922d250fc805946b1b063ce46908d3d0e2e471489891b5293a4c34985944f1eb23d747f18dd1197a34848da930d1e8e3d649858d8525b24cfc7a48021295d32f670482f1292e228c65e84449b43281474c94289ecf42e47db8d3d0e2e4714898900b1ece4b8c9878fe31b423d9c69e8717238a44c4971930f05e22cec6e893e304ae1adc869933f277254cc69d8e2924c536866d0925b1b564d1c8a98dd104ae1adc99f93b92a66406c88f5193888a44bc8eb88a31a7a1c5c8e291311c263d5c91e8a051d323f6c986930b1eba3f8c6e882f127b13d5e7b392e32619350e6a180af1eae348c9b64f57815e402ca0195589ae734547ed930d1b0a3d1c99f8cc522fd32f68eb912f27b34d1c6d0925aa95f053c926541f9a7a3d8467d93af239245a4a1f900b0e2e478c68a8e23283e34f49d791c928d63edca57900b1f6e478c7118d151c124b3c69e8717238a374489882f1236a4f646c2930d261648f499f8f471fc6053c5a3813f197a3d24926905d1ae63f4463b953320be513c4518445230a2a9c3ff8f57225e285c850919324c6496c7308ec4a95f52bc6c1541fa38a44c46e88fa9295e360c8da8d85261a4c2c99f814f027e32f47a493631ae6507a71fd07b140a3a668c290af2322285c0088d60a95f4b3c6d3900b23c6388c68a8e091f1634f438b91c51ba244c41789339247a41ec50288a3088a4614857919123ae44bc50b80111ac23f6c9858fe3268e496c6cf8ec523c23a94a2b8fbd1d3252ba67dd43f19f638fc66c4cfb9afa35eca1f900b1ec234f438b91e3259e33ec9c882c3133e369c88c8f231c4637447d4948323f6228c8c290af24ba0e8400885cd20914e469c8949099f734f438b91c522c938fe7b08e3f29214e5e6918d4d272e242c67d90b5200613ca71fcd3d28d63c8c71f82c31c2640946be8d7b0e9e267c9c588a3088a42bc92e912f0022332c6228f35198634548bf4ccba172540c66593151a6e374c6eb9263250e39846f64e3f9e4631148128fb719863cd46be8d7b201634f438b8e090e9e451c4518445230a49748eb912f142e140c71f931b29b62c54301942d1ba23d7471195532ab1536e7db8c45204a451c4518e3f263635ec6be925d088a) (q (ReplayFast.packedGroup 6 0x2a48b052499a7a4ebc8e4924922124f3469e93af2392509c9249117279a402c9678d3d275e472470e8faf1c223e2c68c94ab1b4e20bc8dd8b3b1ffe5054a3388a30176101c24591cb24be47c445f8d110fa642d2a55cd1924924f348058c991a7a4ebc8e48e1d1f5e38447c593092012360ca558d3d0e2e47148988faf197642b471c8fff11464ae48f8885920c654b499f54ab9bd252ac7138c23215a38e47ff88a3230a423495c8a1723e221646748d111a8a42d2a13d559037a02a48b05109a89e445c64c92cf1f5e384477d8d831b4e442477d8d831f5e38448dd8b3b01d248f450283111d3241ea884cde902de48f4502831122123a64a138e671cba3a5a731cd3d0e2e471489894d31f5e384473188a3112a49049d1944f211e48f4188907b08de448a920cc991b06490469e8717238a44c4a698f391b0600cc7188e1d1f5e38447c59311006638c470e8faf1c223e2c64c905d24b23f6ca1b8e411146461473a915928ad4c46a8d93112596334c59b952d1c4e46f499f88a317e24be473a94bca4834cf4a2753a380664e8a731ce3120164ae497c95591a3233246a295009a2f345c8058d4d03aa351485a54d39932534ca27933d1b065344731923ca9a33ebc7089251062228140058c8520d6436c78b8d60a67b1b843fb8de8a2274c246accd1912162f5ca4f54d39f5e3844a698d59105e5564354855325e64614846800b072a4bfc4c291949ab3534c6c18d590066326469e8717238a44c48c69113267a273c4588de89ab355643548e1d1c223e2c8c691131c764ba4a2e9262a9a734f438b91c52262534c88b8d191a9a3ebc7089309201246346ac91bb1ffe461400593df25fe3f6c2c2905d29a247c49a98aa30e96472c85a84c72481417668c8c991b063ce40ea905d1b1a1b3499f90631bd1534e0198e311c223ebc6998e1d1f164634889933d24b220bc9798fcba30a002c99794571ceb39d47e58e2ca4b332647868d82a67b525499e9259006638c470e8faf1c2248f4a1b94d3230a002c9ef932f16be515c7638e751f9635b274bd263191533a66748e2d24b63a5c8508aeb266952ae6c188b1247942b68dd9116a49334f49d791c924924f3464c8d3d275e472485692cf006639dc718900b0e2e47148988e1d1f5e38447c59309295638bc8dd54ab9c8252ac8de8c23114611148c2908d257250746748e2d1f9e475c50b92cb21da496c7c990d31d463aa46d690a1195e30cc9af8dd0a493513c9678e7719323bec6c18da7221248f4074816f1bd144267d78e111f16281418891091d32509a77dcc990fee3bea988ce2f237542b6967879d006639dc7188faf1c2217cc6d3882f25e6228c8569259257250747e7931111554f369678c991a7a4ebc8e48e1d1c223e2c9e6944f24924014aac8e451bd238ec8a48da723da3d6a8a4cc99279a513c7228de90dc2360a71dcfaf1c220bf481991f91c76444a8fccb3b256139169678d3d275e47249e6944f24924014aac8e731c3a3ebc7088f8b1c8a20546d391f9229247b459d90af256139169e6944f0fee360a802d44f2492445c9678e1d1f5e38447c59309201232648028e451ec6228c8c2908d0016072499792ff20ae18e471c94571cf2497c6d38d830fee1b846f44f63a492326469e87171c223ebc6999139259e3d8c9248d3d0e2e38447d78d3322724b3c70e87f72886369c8fc8f8b23da3f4472e4f639bd21b84a218da71ec63d6e928816f24793d8e70e8faf1c223e2c8f68fd11cb947e692880e9247939167088faf259e38747c58c99222646ec71c8e4520664614a2b800b1cf24bfc31c925f1b4e360c3fb86e11bd149269848d3d0e2e49246e891f926124b3c73b8e111f5e34cc70e8f8b1ec639347258e2d25fe228c2378fd126a93d8e71791bb17ae3d8c9678e771c223ebc6998e1d1f1640248898e2d1f9e3d6c7e590d31cf6161c312932f22f6002c21c9213200e24b48c293bd1caa4bc49658a99244147e68fc841726d947e69678e771c223ebc6998e1d1f1640248898e2d1f9e3f2c73d91f926d9444e7d78e111146225488952499c3a3ebc70892491c964f2a9e6cd3d275e47247088faf1a661c5c8e29131259e4f347d78e11006652cc71892cf11464614846941d00164cbc87654b3a5e646f441794b2a79b52546e893cd222e34f49d791c91c223ebc69992cf1c3a3e2c98491bb1c7207a459d8fff2066228c8c290af28ae285c0058e7925fe33a4716944121a23e8c7e694ab1b5a3b2c8698c23248a47c46198aa326bd4f36aac8e7328461aa41ca949327994d7e72a954b26bd525692482f1292a002a9e4c79d006617cc41793c89b174f548694ed3837a02a467251479f5e54d48a34fb99f7234f438b91c51e4640948988ed322c954c630d84f52a613b4e769944f2a6a31146c58ed31fda513a6c5d0bb0fee510a7f6cc451f5e03a4831953528864ec489a92689da71d3c7d78e0b259e35f46bd86092406228c2229185211a4954856925924ba44bc00581cf0a06452c8f094d51ba63ccca378ed31fda39dc3ce80331f9e507498890ed04fa3a946c54fb99a7a1c5c8e28f2322ca55043a791851fa24d52984cd312612478c69e87171f7233ec805943f1eca346c8e2913119d633e47b0946b1f5a4cfc662917e9f5b50fc7dc930923c631146618d1b19f234f47b0946b22fd) (ReplayFast.packedGroup 6 0x44bca2e9397025e47bc81d910d20514e5e85c952b289e1d3c8f18c4519863cd47099397258a47ba715d14d2172478c9848c991c56453485c93092a06402c097858d00560794a99901f23de3cdc70a8ed1274e45f2a81cf1d2a0538ae6c18e091c56402c097858d00560794a99901f23de3cdc76892b11a7a1c5c8e28dd1226252a499f91b5293a4f5ca2790d30d52508c99083410dba2b7c65892629e734fd47685503988a3cd48a6950323c63ce47b88d2322fd540e8f78e15188a35f46bd90b923c634f438b91c5274e44c43a7917d11461114846925d225e0e542819503235e3cdc7689227164a3ada8d7d3091e1e46bc7bc517d9c2a3114a32917d289e1aa4a3b4fd5a47a3ed47ea5321882e4c827eace131faa28148e88e5d217945368a690412252384c7ea930922da3da464c918d2672402c097858d0056407c8f78f371a2a3e2c69e8717238a44c47f18c9b26e53f8e91e92e3260e503c7f18dd11f520bc495888a3088a42bc78d91d7225e4c949a38f931f1e496c7168ec51ce240b28a6d0412252384c984916d259e4ce4805812f0b1a00ac80f953323de3cdc76892b11a7a1c5c8e28dd12262503c6d38e13229a4f1491e8c8b29fa3ed48fc9262a5633ea41789027256242f620b9028a5e739cc6d38e131f1620bc354942325e642f41ca8f9525214ce67098d1526123da469e87171c464c346e88fdb238a3ea41789131267238fc91e5041988a3cd468a8f7122524104661917ea0830b0c984916d259e1d3c4cf8da7208204bc015901f23de40ec8869028a08334549848f691a7a1c5c711930d1ba23f6c7d49040a2533264894944f19aa4cf46c14cd59a2a3dc46228f3519aa3ce48bf4cd5988a44a4984916d259e382466a8c45289e34549848f691a7a1c5c0978efb1c464c34a218fdb227247146e893a922624eaa66accd520161634015901f2a6647bc79b8ed128ca4094a278d55288603a49344ed193da39cc451908d072a3b446e192091cae498a66acc451a2a4c247b48d3d0e2e388c9868fdb238a37448988cd4a2534c248b68fe5193234f438b91291a2a3dc46228f3529de330c8bf51299b0638ac805812f0056407c8f786a92252471484251298d523f949678e0928460e548469129204e48f4a3e8725213a44c2715d3091a7a1c5c71591c5226153be984916d259e1d3ca77812f0b1a00ac80f91ef1e6e39cc354900b230553be3a78e090c1235f46bd8d1526123da48048d3d0e2e466c711930d1fc63f6c6e88fa929de228c22290af24ba475c9428503092a3384799928724223ab44d9931ca49334c49244d4fa016353c56493811a32518472d923f1e6e29447ba95309cb740245648e5a9c7738ec8f751878016436c8c3551baa363cda80fd521203d4de69bc8e3b2ab1492692491e1249249ac7919541230a451a935cd3d0e2e47148b251e1a2d234f49d791c92172478c8f0926b1b42382c7d78d3d0e2e471489894372746445c4178f8b1ffe17cc6d3900b1c3a382c98488a3215e517400892b9290a487c8f88fdb062202ec3a58f2d247a472c99f80a7069e342a7ffcfff23753686aac81bd01524582935d44f24d6360c7d78e0b1f16368464c80e902de37a26d0d23d062228146d08e9926aa49ec7a88da71c3a382c73b8e4d1c9638b48918c8b18ae449293dce5d2376445a8f0cc991a7a4ebc8e490b923c64784a27927b29a248f4074816f1bd149ee8f190b91a7a4ebc8e491e1289e4c246c1927b23c642e469e93af23924784a278d3323c6360c17693091a4a2f5ca4f4d339a66105c9b64d339f163ebc6998e0b1fa24bca93dd11724f60bb46928bd7293d49eeaac927b05fa46ea93dd5591ce6382c93d88a3211a0e5489f92471cd2498a93dd1172ab23ebc70591f9237536867d783111b4149ae805930924d655640de80a922c1541e9b693c9837a02a48b0526b97ae49aa9d1c82f0be6369c71780330f3a4e8c9e49507088a42bc517927b00224f0c98b54379c16360ca1b8d83201635340ea8d251a8a42d2a1bd5591ce61aa40c781bd286e42348578395205a43aaa1bcc991e1a50da699ce311c1634cc70e8fcaa3c33ebc7c591e10be620bca9a9117265e3ffc8dd51e19c16326469e8717238a44c46c191e11b0632647d78e0b261235340ea8d251e1a48f46119535239e32646c18d251e1a48f49848b5f23e22a8c6a29500a39f4f7c0058c85239e461478b92f31ffe43748008f3f21a641c49f89532a3c355643549423072a42348f09436a65f369c70e8e0b1146461484690af28ba002c00892ff265e487c8768b41295947864e788b11bd154d67058faf1a6638747c58e3100664bcc7e5cfcb11455506aa0933100163ebc7088c451afa35ec812914711461114a9a874f226a073c281912f253245f489191e11d4a513c6e98ed30c124a0a8a3d025228d492669e92491e463ee469e8717238a40948b294d320163ebc7088f8b1c3a31146be8d7b231a54d43a79147114611148c292e924ba002ca2e81cf226a4be4891917d1ba6513c304946f23964eecaac54d3a04a55048c29146a4934ebc8b491c92492534c73191171a2e444c8058faf1c22442441793bb2376472c0f48e5d098e2b1c451908d24a6150c81a9107231a066c7df5109aab206f40549160a227513c8899559037a02a48b04d17a9a6360c68b9559037a)))) (q (q (ReplayFast.packedGroup 6 0x3db4944942b1a1234f49d791c91e4a42ec8059309249240248ad948926da347c2998fab17de513c664950d24794a266f494891e02347c9b64d099e4650ac6848c45285642ec80592492612402464c928922b6409470b8d130a6652249b6944f27323eac664950d2ab63baa70bcd3d0e2e3114a1591c52262385c85d900b21724574998920d21b641aca92925125ce513aa15cf232856311492493f321763f7476d93b1217249248059029031e3ac48128c9ea7e714cca274fdd988a49247ee900b2612402469e87171c164fcca218fd12272140c70286df1b0e41a430189d50872517c9b691bb277a4b2a7eec533289d38169249025193d42ee9248c991a7a42ec70290bb1a123f72702d3af239238146f494c3193238146f48de322dd530e2e7944e9bc7492457193c92052483c91e4e05a49238146f1916e9c0b14cca27542197de48f26f1d249279240a4812920f1bc648f2907c5531c2e483c9288e05284145be792924929124db468f8d4d1a8a45ba792d249261232648f18d1329123c9492494890a66530ca274f259e4a37a2a44d2492612032c9b654c3a59e478c9248c991a7a1c5c9cc94c3291248f2684cc45249214cca278f2320524f244cf85530e42386c684816d230e405a684d33121b63424a7b8e0520b13f7685d92891fba492498490bb25123c8c9b680cb1c2e326469e8717249247148988fdf273241b47d390cf2492344c9848f6d20de0be4622899f0a66513c390915b1afa35ec005889521b649747218cc92a024db2867d0cf281a0c449c64fdd9e46385c85c8c4524924c246be8d7b1eda4db40658d1f0a663534837944f22de3f74a9290031132322c86d912f25314a266228d7d1af649249678e0d0a66513ca92889904664a24835936d2492478c9848fdf1a7a1c5c065906d1e4605b4a0650bba1763d5476d93b11e46357c6b28dc0a17742ec6c1542b9b0642ee9248c99050a0e6c6f44dc19b8231149249025217214cca279029031e3ac464f53b19e4634f438b9249238a44c462290250a66513c8c68c4524924c247e8839b196e327c9d890bb2856361c7fc94f52a8940a648e8a3320513b6e6228d3d0e2e49248f191c52262344caad8edb196d3d567aa8c4524923c8c806952328964c249248f6d1a264db40658d4d20de0be48b75523a1723114a91944b26da34f438b91c52262311481292492612032c68f839b193e35347e88cab2762361c91f823f1ab93d566c193f3a4923264142839b1bd1439e7808de8a01b14cca27544b9a7a1c5c8e29131188a40949248fdf2612478c299944f28964db480680cb0736327c8368fd12762439c6c393f30802140c21c8bb11ea940369248c450a66513c9678d3d0e2e4714898902520520e6c64f8e770f3a3f449d8900d21ce471c964544b988a49241cd8c9f2762439ca258438aa4749248f78cb72492347caad9522a49334c492450eb9f1639b473490eb072a423477c9290a1fb1aa459d90fd27ed492698492491ed23f9480491f9229a478c85c8e2b1c2645c4986910d233651144518445230a423485791911e36285c0a483a100223aac6b18f389d573aac84f91cb1f6a28146b090d91fb6367c9878ddf21423fe46bc8a051f6a0e5478d8e73102a384c7c59423274638f48958ce89af3513c12e8cc91aa2342c6bc901ea13f51148578011230a05248b888a31e36453485c9309261a44348cd8e2b1a7a1c5c8e291311fca427a8fccd3d0e2e47148b25445a6124c34886919b22e238ac709944526124c34886919b1932453471590b923f24fd4979944f01d205bc6f451f9a6124c34886919b1a7a1c5c8e29131229a45c471590b923c63da48fc8d3d0e2e471489886a91b4e409c8f892e31ba147e6847944ea88b48f47da8a05288a47e420b9028a33745348b88e2b2336464c691936ca32734f438b91c522623d5c8c98fb52479466e986914d22e238ac8f1919b1a464db28cdcd3d0e2e471489893091ed2466c6758f57267e48f49da907b203e0bc435b8dd0a74739dc709803327461e748bb4da79cee369c7098f8b105e17cc01993a30f3a41347ca8f9b21de4b947a9823324154c368a691711c56384c85c9309261a402c097858d005607948f78f372a663b449798fd5289d4c368a691711c5642e48f18fe51a7a1c5c8e29131261a47bc74c8f372562228c2229185215e3c6c50b8149002252ec75591cb0d7e427c7da8a0521b2367c6ef90a11ff2342c915834f17e24cfa958d14d23c64c2474c8f371c5645c498691ef1ed234f438b91c52262384c9588dd125c648f47da8a05288a47e485e4fd5993234f438b91c522623f5464c80e902de37a284fd23d213e423c76c882f289d4b8e9718f2729e13a668a690b91c5645c498691ef1c263a648468395244e387c8468ed1164a43b274cce1f229a38ac8b8930d23de34f438b91c52262384c85c91e32562374474c8e13082e50a491e92e327c6434c990930317562c946724e99a0522cec17e8fd120994c3669e8717238a44c470991e326123da46918d4d261a3d5c7ed923d1f6a281474c9367200235148b75171a29a42e47158d3d0e2e47144cf9309226245c462291e32a56513c074938d204a3bac7878f1d2a99443601581e5203d40ee161903b221a3a5c86c554d8e9e0b0c85c8da71c263e2c79b85cd2a9a394c44c8c8b1f2a) (q (ReplayFast.packedGroup 6 0x51fea3f8dce9a9732646d991bb259e478c6228d3d0e2e3cec7ef8d4b1c3e445c73b879d23b65244065906d1fa23eba8edc79d1cee3ecc8ed8fc710d622546de92e12a761cc49464dcf9d6249ca7d7cfaf193236cc9678da91c163cec86d950b2a4a373c6e5947524e53ebe005940da81a03943f992729e773cec8b4912719323ebcaab88a31c1249dc7e88e5ca4ef36d46db8c9924ee555c4518e2100164a94858928f1c6636d46db8c991c123ebcaab88a3254a4a3c71093551c223f4497a4e33a17238cc7368f3f20be39b479f91bb1c123ebcaae9497006652442878e292296448c97f90d325963f6c80595070ba62a6c9ed505fa89e417c64c8faf1c42002ca9d8c6119ca1cc4748505fa922417ca83900b12162f5c6a290f2a0bf32647048faf2aae228c710800b25fe3f44287905ea24f32648d89126a4ef36d46db8c99259e478c704955711464a94858928f1f5e4d547198fd11cb9498e8358f971bf53cee7918f3b24c6326479d9277188a497c66d8d3d0e2e471266dd13119b632648c69203114649546d19185001611143048c4519861d3ca3692771a7a1c5c9808ecb1c7207a495c92812396468471d93fb26f24f5435f90d32a5a510c6f386bf069e35440538121292a342c8f78b49203d379e93487f31bcd4de6a8d9378a7f733749a6944327f63f6c9ef92f92ab13b2e64c9203230a228c3048c4519861d3ca3692771f5e34f438b93012376524476594351aee326493b8d191a9a4ef46db8db5230a3ebc7058e312a2a353c88b53bda5961d2c9de90429aef4db46bb9345239649d435f94952a5a4cb293acdb71b6a382ca8d9515259550d664c8cdd188a1d3c8dd927729223b2ca36934d2886273c9ab4cdba89e336ca1a8e390fee3264a3692771f5e382c69e87172602510c93a92691afa528a92fcc991e76497ca2792cf28e251b46228d3d0e2e4c0407492690fee510a931d1e3217232646229263289e51b469e8717260251c407492690fee510a931cc991f7651c46d4946d24ee3e2c7058c451a7a1c5c304920311464234a2e8543072a4ae49318e2f03d20df49fb92151ff255648d591c5226146ae69e8717260246ac6928f29292232aca43874b277a04846e68cf11a15349693494431a4a07546559487277a535c4bd8cf51a1546ae66e934d26ae273ca215263a376524493192cb006638a46c54d7d993235f43f991aa9afb3ed48c2842f0016285c4518d7d1af63e2c70e913521923e0c9e987f3274a51d45ec9045223a3dcc7e69456a86b46eca4894351c3e445ca1d8d5926d94a066d9928120ee0ba432d946f2516539c432935ca92b34f438b8f29014e04846e69495281246faa4ac661292a3742765cc990fe63e0c7658de71b164b2a71dcebb281638ea92fcc99259e49dc7058d3d0e2e182492f90fd217e3aec8e2936d193244c490181e92066402ca6a8fdb1c724ae4304837d211a150c90a8ff91c5e1114a38874f28da49dc6228d3d0e2e4c049c38e2f188a37246559486a70f510c9c392691e523dbc8418cab1fae33c4a43946f1a161f4c8e550bfa4be4b3c69e8717217e471489850bf9932337485f8c991c724ae479b86091c1643f48f781e906fa480c8468543242a4614217844520ee51c43a792771fe21f4c9e350bf8c12382c87e91ef24ee38e495c8f37277a07a41be9203211a150c90a8ff9088a41dca38946d1a7a1c5c9808dc928864d3493481211a163ff41a791cb0c5e0ba432d90bea78f4f1c8e5834105d2196c945946f217e21948c754d5993238e495c81e90c120df4901908d0a8648548c2842f088a228ca38874f24ee53546b489850b0a463c84d85131e6540ce64c8fbb230a002c6d48faf1f16382c81993e725fe371c31c94c69b9333746228cbb1b924d5c42c952ca573480c45192b91d9d372669e87172602457c7864f3b9a7a1c5c8e291649c2336d464c8fbb1f5e38447c5800b05e211bc79d91231b8e372490b95111cce394479f53559932555c45187531fa24d52719cc991f7636a47088edd2a22399c79f4e319c62228c8c292b91c654e1e66e8c99226245949a6946d2885497e7dd8c992406228c7c58e11259e36a4a2e92631cee1e7492f93870c72372ca6a4db39b66326266eccdd193136d66da8c989f773eec64c4db79b6e326664c930924923db47928d1b21ce4d6c9248f251a363dc49848f6d19f2326469e8717194e37a4780837f2912387c8e2913125ba32b48f190b91b06402c2c68cc922fe386c66292d69b0732b48f18d3d0e2e4c249248f251a363db48e291311b063dc467c8ceb267e33148bf50e7a89e246429990e6995b49247928d1b1932329c6f481f7195a3d0c7668aaf1a92351482d4ecd9a7a1c5c8e291311b0649247928d1b1ee233e499f8cc522fd3d0e64c8d832492329c6f48ae3247a3c947e88d3d0e2e4c2468d8f6d1e020dfc8e291311c3e5224800935b259e3d0c99f8ecd1992386c5928bab22c1386e70d83d529161dcc8bc801129fa24749544d83988a329e9248f251a363dc467c8ca722fd4d6e9248c9926b63c9462292491a363dc467c8ca722fd4d6e9ad8d829e4b492464c8f251bd242ec64c8f251bd250ac6848d3d275e47246f19288a177173ca274f25a4923c9469e942b1a124ebc8e49289249242ec8059029241e5082792c533289d4a2664c93092492) (ReplayFast.packedGroup 6 0x330c79a91ef1a4645faa32cc991f763dc466e8f231fca4594a329185142e3e2c65d90b91b523824451945d0e9e509458a8fb5226231148f18cc31e6a3cdc28494a7227e341c67e8d211a463d14a2191ef269a0d54846900b1f22551c685922b19ee1fe49878f6926c544fe7b88cbb23c631146618f3522fd42368468395227e4cdc79f4cbb9ee23c8c65d8c451a2a3cd4661917e997733747b88f23259e34547f28c451a7a1c5c79a91c52262459465d8c9928ca42341ca8f8b1c12228c222874f284a2c546968c991e462abca329185142e1d3c7049425162a3ed468a8f831a7a1c5c87e9307209934b678e8fbb19323c8c5578d151a7a1c5c79b904d28a234b41aa8e7f1ba2402cab38639080e20ac98994a099774d34a218cbb22fd4c1e9838f691eba3aec7bd8dd0a60f3c8c64c8ceb260e44347ed8cdf1d7541367918f3723de26346964fe59ee23c8c6228fd11fca478c6618d3d0e2e4c0479a91c522ca4134791874f188a478c66190b91e6a03a4a278e9d21fa3c748f7504da4d2510c690917ea1fb32647048da91ce643f4354818f209a43ac4518445211a3cfc1ca941d1bb24a327f2cc451a7a1c5c9808fe51fa253b466e8f231a7a1c5c980915f29023c34a21934d238a44c2a76d26928861fdc8e28cdd1e46513c8c68c4519863454898916526ae1d3ca768aaf266615ec0ad94cb114611147f891cb24aa41dca3782e902a2368c7eb8eff1ffa492a7f2ccdd1fca36cc7918d691fb6503c6228d3d0e2e4c04893926928861fdca27936b195632a47e892cf238a37448989165283638949ab88a3230a4234a669257209e05242a183951e963da487890fb275a35c489b90d29ad3311469e87172602449c93494430fee32ac6548fd1238a36cc66e8c991e46513c622936b259e44c48b28e2526ae53b4a6688a3211a3d2c7b48d69072a434c87d8d71226d449e6228d3d0e2e47fc8e29130a3ff3c8c66e89cf23fd3dc67b88f229fcb3f94791cc991e46449c9398e210ec2002c50b8fd126e149ce64c92731e46555c64591271e76382c9f390b91a2640746d280e51f66449466e8f231e7634f438b930117de3782892d1251e0e3f445b08ef7289e154c26391cb26a6556280ecf3b2a7a3cec892901d1e0d44967918f3b1bd22b8c91e53e799323c8c8938e0b2aae322c79d93e701ca4494a428f06a24b3c8c8928de9247a2b8c79d54859fa22d84a42944ea7cf449479d93e7203a3c1a9f3cdb71b6a3c8c77a8f3b247a24dc9a1501d926e2b8c80e4fb399323c8c710800b224e3ecc8dd93e6a24b33747918f3b1a7a1c5c9808bef1bc149ce64c8f231c42002c50b8761224e49cc7e89370a4e736d46db8db31f7632649678da91e46449c70591e32aae322c710800b254a3cec93980e51fa23bdc8928585080e448c7cb8f991ea623b49934f239e46311479d8dcf1fbe14cca274dcf9e7631146e78533289d3f7e64c8cdd188a382c69e87171fbe38bc85c903720124db498287f31f063ec40d58e891d3e51d46428f1721ba4dbc80790d31ff230cc7eb8cb72a5e39548e2906d1ba244c4316934d13363b245ac892d26c54c1664c90371c5e42e46228e0b1a7a1c5c7ef8fd12a7a36940729305280e08cc836906b2286400497e9559130a154c8ca536da7924db2804cc99206e382c62290091f66502c6fd91a32a7940de64c8e2f217234f438b8fdf206e32647058fb32376468c7d991bb1bf654f46225037a06e1fcc7c181ab28ea41b40659490a06f32646228d3d0e2e3f7c7e8953d1b4a0394a03906d019652428d1c7f30356337c8d18e9e9bf732646d280e50e424c1481b8dfa9c5f32647058c451c5e54947988e2f1f560df470590090ebe502c9654f319e6254f46224e2f99323eac7178c451c1637147e88ca91956347c3f98fb11e225014869948727aa3fea68fcc451f5637146558bef1a3e38bc7058d3d0e2e4c04a9e926929f23b048059487199e032ca8953d5a7aa544a6e2cfab06fa382c3af91bb25974b2c0d587ff1b8a150c90a52cb988a53e4a9e51bba012544a7d5cc991c1631147d5952523764db40c792cb1932063c73991bb17323e1c8ad8fb307ce11e437392d4a2b752448ad911720524c0a965d0d31fa254f47d8940525964f54a48940b08f23ac2798c7f303563c448698f31001a3feca0593d52a353fee64c8fb11f061fcc6d48e9f1ff61fcc83f4ffb912a321499d8f171ff635bc9b755259932382c62280e52a4a53e4645940b2a3635a46c55303a6063b82a9ecd3d0e2e4c045f7953c9f5731147058fab1a6246ec70f91da9f5732648dd8d1f1a7a1c5c980949101963eac7e88bef25963b049348fb12809476e8ed91169d8332644998cb71f423b02a7ccfbb193236a4705952529f2322c119926328b9373e6e790511fd553e664c8e0b01ca5494645823320d637eca7c8f9b29fe515a7f5cdb31fd64b3c79d936d031e24749e4947ea0a332646d991e31a7a1c5c79d8fdf20a25244065906d281a36cc64c8d3d0e2e3cec7ef91e320a25244065906d1f4e3f449678e0b0016321486d8f172a4a49cc3f98f831a1d41468288c991b66373c3af8fb31c72382c79d8d4b1b664b3c79d800b112a321486d92012a4a42243ff92729a9737ec74f92729b9f311479d8dcf1a964db46d992cf031e3fac79d9507205251fa6e7c533289d))) (q (q (ReplayFast.packedGroup 5 0x32ea77bcef70206513a8a8ccdd22a14e269c48ef4a19733748655557aaae547a7b2cf231eca346c6754f719ee233e468d917ea99b3d94a668f22a57b32ec95e8f22993322a47914f019976346c7b28f009b4b369464c4ef79b6e3bda710c9751931437e86f8e210df536ce2978c98aaaf555c36e4db7aaae322a77accdd1b6e3bd2aabccdd2aae3262710ccdd1c42326266ecf1d1a3633e47b88c4519ba3c8c7b28d1b197634f438b8db327663f6c67591c52262388c9368dd099bb478c661917e9b6732ec7918c99188a36cc8f78533289e337439092cf0be6402c9b29361145604bc1248f3726c614bc4ba85d72126422c86f90150df60a8c57b90192576480490e8e0299bb346c7b28f2319ba32ec6228db30a66513c9678d3d0e2e4714898953d269a3c8c64c900b26c23f929a6cceb269a32da6d9cc451b6633e47b88d1b23c6330c8bf553daa7a32ea6d9cdb31a363d947918cbb1a7a1c5c8e291312766388c6758fdb1ba249b665d8cdd193231149a68bef196e49b49ab4db39b6632647918cbb188a34f438b91c52262383c7dd8fdb1b960e6c95e917317de354a7ddcc991f76383c80592cf1ce636a46228d3d0e2e4714898918d102a39641199143241239a443085451dba39228c6ccdd19763c8c64c918d201639cc6d48d3d0e2e4c048ff8cb7269a49a495e83551f063cdc4ba9329282250e499d932725360a3436e950b1c9e359a967cd1b19f23dc462292cf198645fa68dccbb1a363c8a7b2ccbb1eca3c8a67cccf9197732ec8b48cbb1a7a1c5c6da8c991a7a1c5c65d8f0b238a45926dacdb51e3a32647dd8f2319ba1d3c1618f35259e52648f18d3d0e2e47148988f8b133e38346d28f3728a23744a4188a328ba40ec82692cd26ad36d68e29164a2d345a478e8db71b6a32647b88f231f763834aab8c8b1f6a48f48a8907b290242e436e88a3254a369469e8717238a44c479b908f289e17cc87d8f5719fa34046828d231e8a49bc8f7507b9e463264a4090b91b4a0edc2978fd11ded454666e91509f6b3264aab88a31c42285c3b08fb520f60e5c50282f126b13cd678e8c991f763c8c7b88c4519863cd44cf8da51a2a46348cf903b23de348c8bf4d15a1723dc47918c4519863cd468a917e997732ec8b48db719ba382477a93a72712457c7868de09c1336dc6da8cdd1e46326469e87171c12555c4518ef5274e47148af913126864cfca548dd105e23f4481851519a7a454499f53899b6a4e2476187172602457a994cc991f064ca27f2d4391e6d32ee65d90b91fca311469e8717238a45943a78b1521fa34f438b91c51e3a519287ed44f21fa3c747918f7123c6) (ReplayFast.packedGroup 2 0x4d8c1db8e211b66175c86f51e3a99a478c9c48cbf1ee153368a894cd271238348a894cd271236947b292bd19323f6c66193a71e6e457c6f48f011dee117465d4ef79fa23bda661ccc322a24af47ed8d3d0e2e4714898902522be53348658f6519323372661d1e319863dc266ece0d1b4a3cdc7e88ef70a66)) (q (ReplayFast.packedGroup 1 0x45447b2900b274e457c6f48f012002555c8f78f3726c23c8a79bcf370a2e32ea79bcf3714563c8a79bcf37025e3c8a79bcf3704923c8a79bcf37289e) (ReplayFast.packedGroup 0 0xf1d299a478c70690b91986)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080000000000000000840000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080000000000000000840000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7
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
  have b53 : plus l z d 53 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j7.mpr trivial)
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
  exact peel_all [9,34,58,66,102,107,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b87,b93]) rfl
