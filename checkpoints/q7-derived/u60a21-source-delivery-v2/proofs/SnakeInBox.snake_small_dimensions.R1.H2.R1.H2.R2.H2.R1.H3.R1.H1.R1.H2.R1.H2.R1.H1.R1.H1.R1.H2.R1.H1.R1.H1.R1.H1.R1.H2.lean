import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4276579)) (.fork (leaf 16516663028424859803) (leaf 58384705))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4440541)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 901291679798411096616602468428)) (leaf 35736342732817)) (.fork (.fork (leaf 132506789404841) (leaf 625)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 39192829977)) (.fork (leaf 91818818592899) (leaf 4407779))) (.fork (.fork (leaf 4227361) (leaf 55237185)) (leaf 4325755))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 467671458581)) (leaf 139103322218701)) (.fork (.fork (leaf 69823216672815) (leaf 68727732084829)) (leaf 127008828055651))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 138004481728683)) (.fork (leaf 583) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 57056031) (leaf 43891023967)) (leaf 58383297))) (.fork (.fork (.fork (leaf 460020114175) (leaf 99513654517813)) (leaf 4506061)) (.fork (.fork (leaf 58384725) (leaf 44535522664463)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 734096635537178628)) (leaf 68727329169461)) (.fork (.fork (leaf 623) (leaf 55630449)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 57285435) (leaf 43433863553039)) (leaf 43432789811215)) (.fork (.fork (leaf 4456905) (leaf 4268551)) (leaf 54172095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 42414448713)) (.fork (leaf 16079734143533146123) (leaf 4276569))) (.fork (.fork (leaf 47832447049751) (leaf 54368727)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 132506789404873)) (leaf 135805189939383)) (.fork (.fork (leaf 4530727) (leaf 673482905652448238364382052364)) (leaf 4391281)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 70925010083873)) (leaf 665)) (.fork (.fork (leaf 7194383321030331514884) (leaf 45099130993)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 62127843434569)) (leaf 69823350956063)) (.fork (.fork (leaf 25840603750407) (leaf 62125695688749)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4407751)) (.fork (leaf 58384761) (leaf 30239724199943))) (.fork (.fork (leaf 44535523156041) (leaf 55531042054213)) (leaf 4596271))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 58384719)) (leaf 4210987)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 112706183602251)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 24740957921293)) (leaf 4424161)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 87421577420827)) (leaf 4358451))) (.fork (.fork (.fork (leaf 476933612333) (leaf 29139004497941)) (leaf 4292939)) (.fork (.fork (leaf 52212482138) (leaf 53332555702301)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58384695)) (.fork (leaf 100617059360903) (leaf 633))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 70926620958809)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 154) (leaf 1242968575345848894931856703606)) (leaf 35737416605737)) (.fork (.fork (leaf 4587981) (leaf 62126769446957)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1193447346517305449837751713954)) (leaf 85214231748619)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243717)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 1208304440340565946931072008296)) (leaf 105015105675311)) (.fork (.fork (leaf 4235779) (leaf 53025075)) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 931005867666333557036501631032)) (.fork (leaf 48856629288) (leaf 458677773053))) (.fork (.fork (leaf 57729796874309) (leaf 78624276406403)) (leaf 55958169))) (.fork (.fork (.fork (leaf 4522401) (leaf 133606166782051)) (leaf 4587977)) (.fork (.fork (leaf 134706081079523) (leaf 123708011454617)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 58384657)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 21441483431939) (leaf 123705863954585)) (leaf 53582199))) (.fork (.fork (.fork (leaf 56367819) (leaf 68725987057749)) (leaf 4530727)) (.fork (.fork (leaf 4358441) (leaf 66524279119897)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 141303956119745)) (.fork (leaf 112711552868493) (leaf 87421711769627))) (.fork (.fork (leaf 134702591025205) (leaf 48934106603545)) (leaf 4358463))) (.fork (.fork (.fork (leaf 4506095) (leaf 4538829)) (leaf 457066963705)) (.fork (.fork (leaf 48051224604) (leaf 58219437)) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 136904298930389)) (leaf 455456154355)) (.fork (.fork (leaf 134704738771141) (leaf 1257824460501553204927940493436)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 42145980485) (leaf 945862961526514563876414799934)) (leaf 4555181)) (.fork (.fork (leaf 57613155) (leaf 4366867)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 35738221977645)) (.fork (leaf 55530505150469) (leaf 109410601984131))) (.fork (.fork (leaf 135805190037703) (leaf 26)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 69825498701903)) (leaf 95111849811981)) (.fork (.fork (leaf 35737416622125) (leaf 4358443)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 53328528777233)) (leaf 4210967)) (.fork (.fork (leaf 113811198697607) (leaf 58384671)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4407775) (leaf 137997233135739)) (leaf 114908697059469)) (.fork (.fork (leaf 4227405) (leaf 29139004465157)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 114909770817679)) (.fork (leaf 132505178595533) (leaf 70927023824991))) (.fork (.fork (leaf 129207851573347) (leaf 67627683438643)) (leaf 629))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 56335047)) (leaf 122606352326811)) (.fork (.fork (leaf 647) (leaf 67627817787491)) (leaf 4268551)))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 466194883345)) (.fork (leaf 48934106505241) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 132503030849709) (leaf 35736342749209)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 26941189365801)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 44535523123217) (leaf 134705544192197)) (leaf 140204578398331))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 133)) (.fork (leaf 59928820162629) (leaf 70926889590881))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 57809787)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 112705109844037)) (leaf 68725718556749)) (.fork (.fork (leaf 4522451) (leaf 30239724216359)) (leaf 122609976631447)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 54548973)) (leaf 106114751783085)) (.fork (.fork (leaf 53330676293661) (leaf 970595771292620742025836265480)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1138976170883411369896697168012)) (leaf 114912455172233)) (.fork (.fork (leaf 29138736029701) (leaf 66528037642313)) (leaf 475322802985))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 130305886822477)) (.fork (leaf 136901614297269) (leaf 89619258433539))) (.fork (.fork (leaf 55531042021381) (leaf 4456951)) (leaf 4473241))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 43354087511)) (leaf 62129453998121)) (.fork (.fork (leaf 140203907735727) (leaf 4538831)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 470624609051)) (leaf 473846227747)) (.fork (.fork (leaf 58384665) (leaf 4489633)) (leaf 56138415))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4571565)) (leaf 53331750412361)) (.fork (.fork (leaf 439213826761) (leaf 812149115899509319876720754696)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 55990941)) (.fork (leaf 95111849844781) (leaf 473711993635))) (.fork (.fork (leaf 96210421899303) (leaf 51133264076869)) (leaf 56892171))) (.fork (.fork (.fork (leaf 455724622579) (leaf 50467438656)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4374789) (leaf 46734412161093)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 767577834835439091427274178582)) (leaf 58384647)) (.fork (.fork (leaf 124802288099427) (leaf 79724190736521)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 88520417992841)) (leaf 133605897429091)) (.fork (.fork (leaf 110511187435657) (leaf 4506057)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4440517)) (.fork (leaf 122609976533143) (leaf 66528305913909))) (.fork (.fork (leaf 139105067229307) (leaf 138004750229731)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 4391291) (leaf 4260121)) (leaf 139100905971885)) (.fork (.fork (leaf 57662313) (leaf 16084304263614980227)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 139105066262651)) (leaf 136905372803273)) (.fork (.fork (leaf 120407060602907) (leaf 70926621089889)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4563499) (leaf 34638307647519)) (leaf 56171187)) (.fork (.fork (leaf 66527500738601) (leaf 132507192107217)) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 478410187567)) (.fork (leaf 55073325) (leaf 33538661785629))) (.fork (.fork (leaf 44964896879) (leaf 466060649233)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 132506252353681)) (leaf 54430456635395)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 141303956119769)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1119166712108022117865006071876)) (leaf 4309265)) (.fork (.fork (leaf 62125695672361) (leaf 107212249784323)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4587983) (leaf 4424137)) (leaf 4456961)) (.fork (.fork (leaf 130303739076653) (leaf 69827109511223)) (leaf 4506087))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 18143888236557)) (.fork (leaf 1030033819615609698666218127392) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 109411004637315) (leaf 132506789388489)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123708011454621)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4292907) (leaf 4342041)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 817101480593356630685620125706)) (leaf 123710025162959)) (.fork (.fork (leaf 453979579121) (leaf 66528037642341)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53689057392)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 99509359501333) (leaf 4260135)) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4260175)) (.fork (leaf 4325725) (leaf 47832447000599))) (.fork (.fork (leaf 42682916941) (leaf 688339999733990172990103502854)) (leaf 250))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 432904823479)) (leaf 55253571)) (.fork (.fork (leaf 119309428072601) (leaf 58384737)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 12645390409731)) (leaf 4522421)) (.fork (.fork (leaf 58203051) (leaf 43435608825863)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4571523) (leaf 4391293)) (leaf 72022507970563)) (.fork (.fork (leaf 141303956250817) (leaf 737863646672391243276268879882)) (leaf 4588013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4358465)) (.fork (leaf 53331750035473) (leaf 141304224768237))) (.fork (.fork (leaf 48453926946) (leaf 53385567)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 54860307) (leaf 812149115899473287231209766920)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 457201197817) (leaf 53221707)) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 91818415939715)) (.fork (leaf 1223161534459014884902752075886) (leaf 55089711))) (.fork (.fork (leaf 88521357598865) (leaf 109411541508227)) (leaf 4555235))) (.fork (.fork (.fork (leaf 4424193) (leaf 131404458745903)) (leaf 52822711)) (.fork (.fork (leaf 443643552467) (leaf 125908377215173)) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 56498907)) (.fork (leaf 83022322917507) (leaf 7129))) (.fork (.fork (leaf 131403384938639) (leaf 441898509007)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 673) (leaf 17044242358287)) (leaf 138005018599603)) (.fork (.fork (leaf 140204578660475) (leaf 649)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4456929)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 92918464454791) (leaf 5218508)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 42951385169)) (leaf 639)) (.fork (.fork (leaf 120406926319643) (leaf 693292363247137775041065943048)) (leaf 62128917192783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 110512261177481)) (.fork (leaf 119307280507029) (leaf 99517815234611))) (.fork (.fork (leaf 4391269) (leaf 931005867666333557035696324664)) (leaf 16228362279233740827))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 55810695)) (leaf 58186665)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 123709622460577)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 64328208916533)) (leaf 4440461)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1143928535577249675704961974350)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 58384681) (leaf 4571553)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 31339638497305) (leaf 86322064891931)) (leaf 88521357615255))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 136904835899593)) (.fork (leaf 4555177) (leaf 4473333))) (.fork (.fork (leaf 4424097) (leaf 990405230067978467210733617168)) (leaf 4489675))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 140204578791547)) (leaf 137997233119347)) (.fork (.fork (leaf 4571549) (leaf 1109271653573455062323789299776)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 69825364353055)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 46574649350)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4292929)) (leaf 120407194820635)) (.fork (.fork (leaf 631) (leaf 99509896421429)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1158778375661147563935220793428)) (.fork (leaf 96218744217647) (leaf 437468783299))) (.fork (.fork (leaf 122) (leaf 136904298930391)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 476665144109)) (leaf 16516627844052246619)) (.fork (.fork (leaf 136905641205941) (leaf 128107668906181)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 451160662759)) (leaf 16079778123998781467)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 66526963769429)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 138001528610971)) (leaf 57730333810761)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4260209)) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4522487)) (.fork (leaf 133605897822307) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 136901614280873) (leaf 4506059)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 4506029) (leaf 54893079)) (leaf 464718308107)) (.fork (.fork (leaf 55269957) (leaf 577)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243757)) (leaf 132507057627309)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1267728283084220674327277469824)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4407683)) (leaf 106114751766673)) (.fork (.fork (leaf 137997098901619) (leaf 53762445)) (leaf 57731139051561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 136903762043081)) (.fork (leaf 131405532717255) (leaf 4260113))) (.fork (.fork (leaf 4325685) (leaf 85214097530899)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 4276485) (leaf 827006209981051255601953849358)) (leaf 4456887)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 96211495673871)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1129071441200555326253214793800)) (leaf 635)) (.fork (.fork (leaf 47834058006599) (leaf 4522453)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 118210990497927)) (leaf 4587989)) (.fork (.fork (leaf 53332555767837) (leaf 141302345474265)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 442032743119)) (.fork (leaf 4506001) (leaf 112705378295877))) (.fork (.fork (leaf 17043571204103) (leaf 119311441764563)) (leaf 4456953))) (.fork (.fork (.fork (leaf 53598585) (leaf 123709890863261)) (leaf 70926889607285)) (.fork (.fork (leaf 68727060930605) (leaf 1247920940039705221737177874552)) (leaf 51132458688525)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 822053845287203942044074016780)) (leaf 55401045)) (.fork (.fork (leaf 44535388905489) (leaf 4358445)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 95118829920301)) (leaf 114912724066449)) (.fork (.fork (leaf 4506031) (leaf 47380054034)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4374825)) (.fork (leaf 62127843385361) (leaf 135805726941411))) (.fork (.fork (leaf 4374827) (leaf 648721082183211673325238550535)) (leaf 110512261111943))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 54319569)) (leaf 66526426767385)) (.fork (.fork (leaf 53795217) (leaf 469148033815)) (leaf 4506085)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4243813)) (.fork (leaf 1163737994057491022556762914902) (leaf 4473257))) (.fork (.fork (leaf 123709622493337) (leaf 112705378295821)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 4292893) (leaf 119311039013063)) (leaf 57088803)) (.fork (.fork (leaf 124805644050563) (leaf 5021876)) (leaf 18144022437911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 131405532487823)) (.fork (leaf 30238247673863) (leaf 136904835899561))) (.fork (.fork (leaf 70926889525313) (leaf 762606125262424593148619816980)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 47782756376)) (leaf 4497955)) (.fork (.fork (leaf 117111747322053) (leaf 69826975031351)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 132506252353743)) (leaf 123709622493385)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1138976170440675999679115264076)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 123708011454623)) (leaf 4342049)) (.fork (.fork (leaf 4325697) (leaf 43433863536647)) (leaf 34637770711055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1228113899115955196763739390064)) (.fork (leaf 655) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4538769) (leaf 478275953455)) (leaf 673482905652376172523805573128))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 440556167885)) (leaf 136905372803303)) (.fork (.fork (leaf 99515801968661) (leaf 1242968575382764907675556167798)) (leaf 4243821)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1267728283084220669928156954752)) (leaf 52883652708)) (.fork (.fork (leaf 130303739125805) (leaf 76424849481731)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 55450203) (leaf 96210421899279)) (leaf 58006419)) (.fork (.fork (leaf 4588017) (leaf 1010224360840251973481320742936)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 871577492225609515379708264480)) (.fork (leaf 4555201) (leaf 585))) (.fork (.fork (leaf 53017886822) (leaf 1049828770395719859609753681960)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 42817151055) (leaf 116008879808643)) (leaf 98)) (.fork (.fork (leaf 66526426865689) (leaf 990414902064898750246649167888)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 84122371432583)) (leaf 138004481663099)) (.fork (.fork (leaf 70927023349823) (leaf 123709085556937)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4309289)) (leaf 4260161)) (.fork (.fork (leaf 713101823203226734181224742928) (leaf 120406926254107)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 128108608643239)) (.fork (leaf 85214097530891) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 673482904471784551806394269704)) (leaf 851768033450251791294591041608))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 66527500509225)) (leaf 4407759)) (.fork (.fork (leaf 575) (leaf 4424089)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4456873)) (leaf 101716973658265)) (.fork (.fork (leaf 4374801) (leaf 136904835670185)) (leaf 4210991))) (.fork (.fork (.fork (leaf 54696447) (leaf 54155709)) (leaf 4260193)) (.fork (.fork (leaf 4473319) (leaf 53332287234073)) (leaf 65424633258007))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 135804653068439)) (.fork (leaf 4497955) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 141302345490653) (leaf 1109252612881106658073752371264)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 1247918824308831417896466317432)) (leaf 114909770817677)) (.fork (.fork (leaf 53008689) (leaf 34636696870927)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4440549)) (leaf 80814775779332)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4211019)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 102814740275227)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 70927023825015) (leaf 123705863938201)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 16512158879041675419)) (.fork (leaf 99517816021045) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 4407791) (leaf 55974555)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 51132995575837)) (leaf 53778831)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 48933166964805)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 463107498759)) (leaf 437603017411)) (.fork (.fork (leaf 4571573) (leaf 127008828350631)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 1005271996146404661023355322390)) (leaf 62129454227497)) (.fork (.fork (leaf 4432411) (leaf 124806046703747)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1030033819615609698666218192928)) (.fork (leaf 4276533) (leaf 4276581))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4588003)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 911196409186092210184164016176)) (leaf 53332690001951)) (.fork (.fork (leaf 138001260109979) (leaf 138005018534011)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 26941055115281)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4276505) (leaf 454113813233)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4440523) (leaf 135805324288227)) (leaf 4358525)) (.fork (.fork (leaf 76425118900227) (leaf 137997098901595)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 47245819920)) (.fork (leaf 4538777) (leaf 130304812884013))) (.fork (.fork (leaf 59930162520133) (leaf 92919001391241)) (leaf 47833655336967))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 16512123694669062235)) (leaf 4309361)) (.fork (.fork (leaf 4473239) (leaf 92919001325703)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 134702322065461)) (.fork (leaf 4342047) (leaf 4456849))) (.fork (.fork (leaf 4424177) (leaf 40266702889)) (leaf 4596271))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4342021)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 113809185431687) (leaf 48934106112023)) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4571545)) (.fork (leaf 101716972740661) (leaf 127005338427527))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 95118293082253)) (leaf 4399639))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 4505987)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 44) (leaf 4571575)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 792339658304644129070137147424)) (leaf 4342093)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 43431850270727)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4407727) (leaf 1084492905179650891422031331382)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 16228415060087103611) (leaf 4211031)) (leaf 4210983))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4522461)) (.fork (leaf 132506789388457) (leaf 141303419248833))) (.fork (.fork (leaf 4571585) (leaf 123709085573325)) (leaf 4342043))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4456855)) (leaf 99517413531813)) (.fork (.fork (leaf 34636696870935) (leaf 4260159)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1138976170883411369896294056012)) (leaf 35738356211759)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 35738356146207)) (leaf 15935627749403353115))) (.fork (.fork (.fork (leaf 4358521) (leaf 136905775440055)) (leaf 443509318355)) (.fork (.fork (leaf 641) (leaf 4473303)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 57730333745223)) (.fork (leaf 130) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4588021) (leaf 133605898084451)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 226)) (leaf 132505178546321)) (.fork (.fork (leaf 112707257344069) (leaf 56875785)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4555189)) (leaf 54532587)) (.fork (.fork (leaf 461496689413) (leaf 14844950634499)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4211043)) (leaf 4440557)) (.fork (.fork (leaf 95117218521101) (leaf 4588033)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 72022508003331)) (.fork (leaf 58399683) (leaf 110512261243017))) (.fork (.fork (leaf 58384741) (leaf 141303956250849)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 125906229502117)) (leaf 68726792233005)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4292891)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4424081)) (leaf 4506055)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 131403384938543)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 460154348287)) (leaf 123710025179351)) (.fork (.fork (leaf 96214716899371) (leaf 35736342732825)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 62128917192721)) (.fork (leaf 46734143692805) (leaf 106115288703129))) (.fork (.fork (leaf 136905372803241) (leaf 708149458509379421723259224078)) (leaf 4210959))) (.fork (.fork (.fork (leaf 475054334761) (leaf 114909770817673)) (leaf 132507192058031)) (.fork (.fork (leaf 99516339658901) (leaf 861672762837914890463374573596)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 138004481400955)) (leaf 69826572574767)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 97318390276241)) (leaf 4260129))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 123709622395033)) (leaf 123705863954577)) (.fork (.fork (leaf 123709085556881) (leaf 4456841)) (leaf 693292364427729395758477246472))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 757673105447744466510940487698)) (.fork (leaf 53959077) (leaf 56515293))) (.fork (.fork (leaf 40132468775) (leaf 70927023743041)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 467537224469) (leaf 66528440148023)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 127008828317795) (leaf 53332287348821)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 89619526868995)) (leaf 4391263)) (.fork (.fork (leaf 51407077454) (leaf 61027123585067)) (leaf 4505997))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 693292364427837482149534138376)) (leaf 4440573)) (.fork (.fork (leaf 132503030833297) (leaf 46173003905)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 112711552966797)) (.fork (leaf 4473315) (leaf 4292895))) (.fork (.fork (leaf 55614063) (leaf 139105067032699)) (leaf 55056939))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4972590)) (leaf 4440531)) (.fork (.fork (leaf 4407767) (leaf 137996964618331)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4334095)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4489679) (leaf 72019286745091)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 72019286777859)) (leaf 4276521)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4309347)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54729219)) (.fork (leaf 931005867408065628105368862776) (leaf 4473285))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53332555735117)) (leaf 4210999))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 5014111)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4571529) (leaf 141303419347177)) (leaf 4325655)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4456897)) (.fork (leaf 4432411) (leaf 4555257))) (.fork (.fork (leaf 67626206978075) (leaf 911196409186092210183895384112)) (leaf 599))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 70926084087873)) (leaf 4522397)) (.fork (.fork (leaf 136905775308983) (leaf 4440501)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 1188499817268455153417690808416)) (.fork (leaf 56908557) (leaf 85218258296859))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 39058595863)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 54139323) (leaf 59930430972003)) (leaf 99509627953173)) (.fork (.fork (leaf 70926889607261) (leaf 131405666967751)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 732911281978507899821858521096)) (leaf 4243763)) (.fork (.fork (leaf 4358513) (leaf 438945358537)) (leaf 5218380))) (.fork (.fork (.fork (leaf 4309357) (leaf 4555249)) (leaf 439079592649)) (.fork (.fork (leaf 4243811) (leaf 119311441272983)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 66528306044981)) (.fork (leaf 70925010214945) (leaf 51129505521691))) (.fork (.fork (leaf 4506083) (leaf 127004935774343)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 52828443) (leaf 1183547452611514839356069363806)) (leaf 54494462076)) (.fork (.fork (leaf 464852542219) (leaf 53331750395921)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 97318524526737)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 72022507954179) (leaf 57990033)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4465183)) (leaf 136905775440087)) (.fork (.fork (leaf 123709890896077) (leaf 1208304440598833875863278780520)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 106115288703145)) (.fork (leaf 4587985) (leaf 4243805))) (.fork (.fork (leaf 4440533) (leaf 4473337)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 128108474425541)) (leaf 58384717)) (.fork (.fork (leaf 131403384741935) (leaf 133606435217507)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1178595087880760525202285363292)) (leaf 72019286728707)) (.fork (.fork (leaf 42686259806) (leaf 4227369)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 54712833)) (leaf 46843117578)) (.fork (.fork (leaf 437334549187) (leaf 51132458688581)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 47834057990151)) (.fork (leaf 70927023611969) (leaf 4292941))) (.fork (.fork (leaf 95111044505613) (leaf 4522393)) (leaf 4456879))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 1124119076801887445271303995462)) (leaf 5014110)) (.fork (.fork (leaf 68725718556701) (leaf 53332287299657)) (leaf 110510650499207)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4522489)) (leaf 44531361898509)) (.fork (.fork (leaf 56548065) (leaf 57730333745221)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 96216999387271)) (leaf 138001394393243)) (.fork (.fork (leaf 53823291506) (leaf 88521357615247)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 66526963769431)) (.fork (leaf 935920755438411884356153589818) (leaf 4587999))) (.fork (.fork (leaf 35738356211743) (leaf 47830836387863)) (leaf 53942691))) (.fork (.fork (.fork (leaf 4538837) (leaf 4211027)) (leaf 129208120270947)) (.fork (.fork (leaf 53332689936415) (leaf 4563499)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 51272843340)) (leaf 124802288083011)) (.fork (.fork (leaf 4210971) (leaf 4243741)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4489709)) (leaf 136904298930377)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 138005287166179)) (leaf 1005262323854377006304043515926))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 128107668906121)) (.fork (leaf 473577759523) (leaf 54499815))) (.fork (.fork (leaf 112706183635021) (leaf 84122774184073)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 472235418401)) (leaf 4505993)) (.fork (.fork (leaf 137997233119323) (leaf 15971647750865510403)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 102814874558491)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 42334217707533) (leaf 53286355050)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 48934106505287)) (leaf 127008023060679)) (.fork (.fork (leaf 136904298930329) (leaf 53331750412305)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4440565)) (.fork (leaf 593) (leaf 4489665))) (.fork (.fork (leaf 31339772813353) (leaf 124807791796355)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 4506097) (leaf 53328528793617)) (leaf 134702322458677)) (.fork (.fork (leaf 56187573) (leaf 72018481422339)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1064700371882249584611865968686)) (leaf 615)) (.fork (.fork (leaf 96214716899367) (leaf 4555237)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 48930482233367)) (leaf 130304007577645)) (.fork (.fork (leaf 123709622509721) (leaf 132506252353737)) (leaf 102814740209691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 133606032564323)) (.fork (leaf 1188499817268455153417153937504) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 55530505183301) (leaf 713101823203226734181090525200)) (leaf 663578176264681548157429039108))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 1010224359954776731096469012504)) (leaf 132507192074449)) (.fork (.fork (leaf 4522423) (leaf 130306155323469)) (leaf 4309293)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 44535388872717)) (.fork (leaf 105015105871919) (leaf 140204577906811))) (.fork (.fork (leaf 57465681) (leaf 52642485)) (leaf 4571537))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 48933972287513)) (leaf 35736342749201)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4243781)) (leaf 172))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4227345)) (.fork (leaf 4210975) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 1238016210762704572061983604852)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1134023806189564056888371396682)) (leaf 57645927)) (.fork (.fork (leaf 95115071037453) (leaf 85221748859011)) (leaf 61027123585039)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4505999)) (leaf 57449295)) (.fork (.fork (leaf 53205321) (leaf 66524279136309)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 66524816023605)) (leaf 35737953542169)) (.fork (.fork (leaf 464449839883) (leaf 118211393151111)) (leaf 124805778268291))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53401953)) (.fork (leaf 458543538941) (leaf 119311441666201))) (.fork (.fork (leaf 49796268086) (leaf 53331750363153)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 601) (leaf 4473271)) (leaf 4227353)) (.fork (.fork (leaf 59929625469003) (leaf 445120127705)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 1228113899115955198964373520496)) (leaf 141302345244833)) (.fork (.fork (leaf 123709085573265) (leaf 62127843434573)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 475188568873)) (leaf 70926621139049)) (.fork (.fork (leaf 128106594902153) (leaf 128107668906183)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 88520954929289)) (.fork (leaf 140204713140347) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4424109) (leaf 451026428647)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 124808731320451)) (leaf 48934106603603)) (.fork (.fork (leaf 57105189) (leaf 64328745918563)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 41743278143)) (leaf 114912858284177)) (.fork (.fork (leaf 106115691372719) (leaf 4538849)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4374809) (leaf 127008962797667)) (leaf 45631544647683)) (.fork (.fork (leaf 4489693) (leaf 18144022454287)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 70927023825007)) (.fork (leaf 53332287348809) (leaf 112713163448397))) (.fork (.fork (leaf 4571561) (leaf 16223858129850556443)) (leaf 141303419347153))) (.fork (.fork (.fork (leaf 4407763) (leaf 96210421866511)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 106113677861009) (leaf 4292973)) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 95110776053773)) (leaf 48933703852101)) (.fork (.fork (leaf 130307497500845) (leaf 1163730740281207899548793618518)) (leaf 4227333))) (.fork (.fork (.fork (leaf 4227393) (leaf 679)) (leaf 119307280490633)) (.fork (.fork (leaf 127007083520135) (leaf 112707257475149)) (leaf 4424117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 127005875364007)) (.fork (leaf 123709085196433) (leaf 657))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 51132727140421)) (leaf 653))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4243755)) (leaf 46732801122309)) (.fork (.fork (leaf 14844279480323) (leaf 99509359386645)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4260119)) (leaf 56531679)) (.fork (.fork (leaf 141304224751841) (leaf 119311307448473)) (leaf 4456945))) (.fork (.fork (.fork (leaf 54352341) (leaf 4342045)) (leaf 53332555767885)) (.fork (.fork (leaf 58384693) (leaf 4440525)) (leaf 4211015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 80823165411331)) (.fork (leaf 4211023) (leaf 1105924))) (.fork (.fork (leaf 138003407790235) (leaf 16084238292916330507)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 139104933028021)) (leaf 645)) (.fork (.fork (leaf 54909465) (leaf 70927023808609)) (leaf 124801348558915)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 62129856700463)) (leaf 35737953558581)) (.fork (.fork (leaf 4473237) (leaf 127007486189767)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 435992208065) (leaf 66527500738633)) (leaf 69827243532351)) (.fork (.fork (leaf 4522497) (leaf 443777786579)) (leaf 44532435656717))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 131406606491851)) (.fork (leaf 101716973494325) (leaf 56924943))) (.fork (.fork (leaf 53332690051161) (leaf 4358523)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 4325665) (leaf 4407687)) (leaf 124808194449539)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 1049843277800703140339202981928)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 57252663)) (leaf 24740152582149)) (.fork (.fork (leaf 100617059377319) (leaf 114912724066501)) (leaf 4522465))) (.fork (.fork (.fork (leaf 57793401) (leaf 1158785629216065251710269030484)) (leaf 58384685)) (.fork (.fork (leaf 4227417) (leaf 125909316690019)) (leaf 16223910910703919227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132505178579089)) (.fork (leaf 4473335) (leaf 118207768879239))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 4489647)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 58384713) (leaf 62127843418185)) (leaf 141304358772929)) (.fork (.fork (leaf 55528894341157) (leaf 851768033450251791294591041560)) (leaf 4522389)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 55530236715013)) (.fork (leaf 70926889525345) (leaf 58384767))) (.fork (.fork (leaf 107211712913411) (leaf 57072417)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 62129722662957)) (leaf 4309253)) (.fork (.fork (leaf 58022805) (leaf 4505991)) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 114912858316945)) (.fork (leaf 4424129) (leaf 101715631349911))) (.fork (.fork (leaf 15940131898786537499) (leaf 4473305)) (leaf 88520954929301))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 54430590853123)) (leaf 52229017165851)) (.fork (.fork (leaf 50601672770) (leaf 827006209981051255601953849414)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 136905775554793)) (leaf 80823433846787)) (.fork (.fork (leaf 469013799703) (leaf 4489713)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 4456857) (leaf 132504104607917)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 129207986053219) (leaf 643)) (leaf 122610110881943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4555183)) (.fork (leaf 4522463) (leaf 132507057823917))) (.fork (.fork (leaf 55220799) (leaf 131403384971407)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 29140078338053)) (leaf 4407703)) (.fork (.fork (leaf 64328477483107) (leaf 127005338443943)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4276531)) (leaf 131407143526567)) (.fork (.fork (leaf 4292909) (leaf 4489645)) (leaf 671))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 122610110881991)) (leaf 107211175518211)) (.fork (.fork (leaf 88521223381137) (leaf 106115557138605)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 44025258081)) (.fork (leaf 4358501) (leaf 138003542139035))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 58384753)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 134702322327605)) (leaf 140204578857083)) (.fork (.fork (leaf 141304358969569) (leaf 55040553)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 53188935)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 141302345474209) (leaf 141303956299993)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 43756789853) (leaf 132506252353741)) (leaf 4588001)) (.fork (.fork (leaf 68727597867061) (leaf 464584073995)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 100615582834823)) (.fork (leaf 70926621089897) (leaf 4571567))) (.fork (.fork (leaf 4292987) (leaf 1188499817268455151218130681952)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 54628696190)) (leaf 53331750395977)) (.fork (.fork (leaf 99509896388629) (leaf 461630923525)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 58384765)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 56154801)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4260137) (leaf 1143923699357457876775989264462)) (leaf 45501833335)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 141304358904033)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 70926889590897)) (.fork (leaf 4424105) (leaf 53975463))) (.fork (.fork (leaf 442301211343) (leaf 881482221023039860632889884708)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 128105521160329)) (leaf 54876693)) (.fork (.fork (leaf 53330676293663) (leaf 4407755)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 55417431)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4473321) (leaf 1218209169838954549289179250796)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 56695539)) (leaf 4325661)) (.fork (.fork (leaf 4424133) (leaf 57629541)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4276553)) (.fork (leaf 861672762837928402911926845516) (leaf 123709085573321))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 101717107974297)) (leaf 4407799))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 38521659407)) (leaf 29140078370853)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 136904835915945)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4342033)) (leaf 121509793341517)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 118209782145159)) (leaf 4440493))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 455858856691)) (leaf 4407783)) (.fork (.fork (leaf 4374813) (leaf 58039191)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 57826173)) (.fork (leaf 138003407855771) (leaf 55531042086981))) (.fork (.fork (leaf 53565813) (leaf 85222151577731)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 470893077275) (leaf 112706183602245)) (leaf 40669405231)) (.fork (.fork (leaf 45636067449) (leaf 97318389293101)) (leaf 54431396159491)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4587991)) (leaf 434515632827)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 42334217674757)) (leaf 4301323))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 42280214599)) (leaf 121510330736837)) (.fork (.fork (leaf 18143888236565) (leaf 836910939368709853920291733522)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a47558043063205fc36c8ead0a8e112c254855507363a141f04eab951e1c8c58689811d553ad662f803b0ebe3ace3be8cc906613ac664b8c9d186e3a445728075150e25e4757c4ff0bd53ab60e0858d0f4e1864755c4ad1c4209b2754c2c900ed3a9e5c68dbc9d4b1e6c6dec90b0a353a8e7518cc919a20cc46de8bf49d471df46dd8dc30662332c5fa4ea19cea39f474fc52b1ab6247a74ecd5d1ac23a6e2958e73123d3a6674c8e3315753a661cd8d5d157639dc2954e97977e3a565988e93988a104a748c8490de53a3e36086789d1b301433c4e8b8cf2234c10a4e898cf213b410a4e878cf2022410a4e858cf22df410a4e838cf21e2410a4e818cf20d1410a4e7f8cf2259410a4e7d8cf215bc10a4e7b8cf2045410a4e798cf229cc10a4e778cf219ec10a4e758cf2086410a4e738cf2119c10a4e718cf215144b14e6f8cf203a44b14e6d8cf22f6c4b14e6b8cf21f9c4b14e698dda1e1a733c2970f0d399626a87869cc701b43c34e61985e1e1a72fc963108219e272ec963143219e272dc9630c4e19e272ccabd12c5395e36289629cab09c44b14e53895e258a728c05112c5393e60689629c9b20744b14e4b93fa258a724c60512c5391e5c489629c8b1e444b14e4386a2258a720c96b12c538fe08f89629c7b22444b14e3b92c611542b64e3992c6298c2b64e3792c619c42b64e3592c608242b64e3392c62dac2b64e3192c61e042b64e2f92c60ccc2b64e2d92c625442b64e2b92c6156c2b64e2992c604042b64e2792c62fdc2b64e2592c6201c2b64e2392c60f3c2b64e2192c6279c2b64e1f8cf208dc0884e1d8cf211fc0884e1b8cf200740884e198cf231bc0884e1792c6259c2314e1592c615dc2314e1392c6046c2314e1192c629ec2314e0f975e1e1a706c1110f7219e2705c11106fa19e2704c111132a19e2703c1110b3619e2702c3b30f0d380e4e787869c0317543c34dff83021e1a6fecad30f0d37ee36d87869bf30a243c34df791561e1a6fac4c90f0d37ce03287869be312ac3c34def8f0e011c1a14ded8f0e300c1a14deb8f0e0f641a14de98f0e27d41a14de78f0e17ec1a14de58f0e1c141a14de38f0e0ab41a14de188c603344b14ddf88c62ef44b14ddd88c61f1c4b14ddb88c60e344b14dd98a1204426ebcb9b022137563d281109ba7044407b8a709ba304445f68a709b9f04443fd8a709b9b04441e28a709b9704444ee8a709b9304442f28a709b8f04440c88a709b8b04445708a709b8704443778a709b83044414c8a709b7f044445d8a709b7b04440378a709b7704446188a709b7304444b684629b6f044409084629b6b044453f84629b6721cc3c34db188621e1a6d7ca430f0d36b62318659022136ae2318b47022136a6231875d0221369e09484629b4b2a142314da38d1e118a6d0c23908c5367e24084629b3b007c2314d9b98e2118a6ccc88508c5365e22284629b2b29442314d9388c6062c0004d9188c62b640004d8f88c61b940004d8d88c60a3c0004d8b88c622cc0004d8988c6133c0004d8788c6019c0004d8588c630a40004d8388c620dc0004d8188c60ff40004d7f8b6e08526bec15d042935ee02582149af3302410a4d77902e08526bac3dd042935ce04682149ae32e0410a4d6f869608526b6c575042935ae10a8c870cf135a610a88990cf1359e22d82149acb08545b986789ac7085419d86789ac308542b286789abf08545fe86789abb08541ea86789ab708544f886789ab30854504856c9aaf0854309856c9aab08540de856c9aa70854584856c9aa3144c1a14d4f816e0d0a6a6c7b10685352e1ba83429a93263c1a14d47840615b26a2cb670ad9350e3bd856c9a830cbc2b64d3f929615b269ec56d0bd2258a69dc56d0de2258a69cc29f0ad934de2b684db12c534d62b6873712c534ce2b682e912c534c610a818314e134be10a86dd14e134b610a828b14e134ae2b6877f000134a62b6894f0001349e2b685590001349662c83429a47071c1a14d2196220d0a68fc7290685347616c83429a3723f41a14d198a220d0a68bcba1068534563d683429a270dc41a14d1193120d0a687c34301161e1a686c34316fe1e1a685c78b068534261a183470f0d341e1a185710f0d34161a1867d0f0d340e1a1821b0f0d34061a184690f0d33fe1a180090f0d33f61a188970f0d33ee1a181070f0d33e629f834299ef198c5384cf583f629c2679cb5d14e133c63b98a7099df0c8c5384ced928a29c2675c54f14e133a60798a7099cf2f9c5384ce58fe629c2671cc2b14e1338641c8a7099bf0ffc5384cdd94e202d40884cdb94e22e940884cd98f5e29c266bca71027a044266aca710d420442669ca7109220442668ca7100520442667ca7118960442666ca71083a0442665ca71146a0442664ca710c960442663ca710bce0002662ca7103260002661ca7115c60002660c34307c61e1a65fc1af068532f657f834299771c4c1a14cb985760d0a65bc8e1068532d627b8342996700043ca8a70996300041ab8a70995f0b440004cad91f20002655c023000132a600085af08c5329e0008aad08c5329600086bd08c5328e000804508c53286000881308c5327e00089f308c5327600085f908c5326e0008af308c53266000870308c5325e00082ab08c5325600084eb08c5324e000808708c532460008b7b08c5) (ReplayFast.packedGroup 6 0x19cc2af819d00fa1cec1c28ea3160a30dc6e58dcf1d5e3fa2819cfe717e940c654086730abe067403e873b070a10cc5ea892d10ea3ae2817cd810bd540b6368892d066140ae32d8ec91d863ae2814cb270b46196c7648ec31d713fce7f98c8ca04f3eec1a68ad71eb6069a808c4652022082a812d00d159d408e5ad8930a043347c7cd850105c9407e06e848b08bd4076236819915cd3b167c18a6c9d5f327c7578ec4a0373cfc1af898b09bd3a8e2198827097a1b445ea892d10ea3a8a80cc74314d9405e407820aa02b2b146de50139b0e3634767501196b608b2807cdb11cd216041e989c899ff3c0c68a89731b7a2b1467f8cbf1a4a336c380808502860a444bf8efaa01b117464650019bee36c470a8e1116da4004566500b93562f5a804c893200f122c28e50058d9636f2801cb5b08d940065eb89ab19053ffe33086869ffb214c1724ffb901e27227fcc9731b793fde4d5826a9feb1fd47f9c45d00293fc623a85d1001d3fbe646845d18f53b666c88d8d17ea327c6688ec50bd63b6427f8ea3160a21d47f688269dbb3324665877d17ea21d476e4fed97aa1b427f5c14b08663b0c496865b10ea1b442d1877d040a33446c28fe997ea3b3c7f3cc15058d3f966c28d8b1d9d3f8e256826d161a04ca74ccabb1c6639dc73f8e991fa6247c6ad8d611fc13a6643f85ad05f21d141c784a91d313f86295839b1d263f7e1c784a89fbb3f4c48f4fdb9c4e38bc75e4fd985f20e3c2548547098e1b645ef8abb18d239dc7ebc5ad0e8a14aa7eac27301b228f454f890918662fbc33487231dc21634225855509ae1ccc2cc8869124a05a41a78d351d553f4e62288589d273a4c0f04e959d2a033a764ca451d913b0e0728ec29d8f2b2c7634dbd85d636f27e8c0c317653f3e3de837e9f9b265c2cf4fcb828a2a827e4c6af04b13f1e25080369f8b315c4374fc3885a29027e0c65703dd3efe5a2875a9f7b0c244944fbb8a6e03827dccbcf0fbd3ede1d189c49f6b17140b64fb3896a01627d8cc1110413ebe1f289fe9f5b18240d84fab96021c527d4c2c111cd3e9e27d809c9f4b049c5414fa38d1608ca7d0c47b00313e7e63688809f3b11045254f9b96aa1daa7ccc31d127d3e5e32e8ea69f2b1d8c7534f93862a3a9a7c8c9371d4d3e3e42488d89f1b21242794f8b9d4e14643c34f899d4e02fc3c34e0f9c1e3a9a7c3c6ab1d4d3e1612a8ea69f0712747534f8180663a9a7bfcc531d4d3df64358ea69ef710a47534f79947e3a9a7bbc6551d4d3dd60f58ea69ee70d647534f719d4e25bc7524f6f9d4e15ec7524f6d9d4e048c7524f6b9d4e1a247524f699d4e08c47524f679d4e11dc7524f659d4e005c7524f639d4e10f47524f619d4e244c3c34f5f9d4e148c3c34f5d9092025a7adc7931d4d3d661a98ea69eaf212462e4f5590922b227a9c8490d9d3d4642484ba9e9f21242ee84629e9b22947524f4b89823a927a4c05f1d493d1e60c8ea49e8b20ac7524f4387de3a927a0cea500720d0a692cd251d493cfe752887106853cf65e88ea49e771f847524f39874a3a9279bc9c71d493cd62e38ea49e6705bc7524f31958e3a92797c6cd1d493cb613d8ea49e5712dc7524f299d4e220c7524f279d4e110c7524f25949a3a92791cea50cbe3a9a790cea516ae3a9a78fcea50eda3a9a78ecea5063e3a9a78dcea512823a9a78ccea70a963a9278bcea501de3a9a78acea517ca3a9a789cea50fda3a9a788cea507723a9a787cea5184a3a9a786cea5061e0d0a785cea5125e0d0a67cccf91d493c26752832d1d4d3c1e2ab8ea49e0b03ec7524f0397e23a92780c7ff1d493bfe1e48ea49dfb27847524efb9092090a77ccbcf0fbe042a77bc7dd0ca21aa448482e3153e06ac51e8ad70a62024277aceb502e93ade56089bf124a0d3c4348d350b323adc26b87329de73a9c501849d14ca1ed4778c0151ddb11743144e979d2e3a4c62280430d760e3c1cd82f903c2216474e4ea993163a946928d211d513b662198d911b1a361c76b892d17ea1b4464f8ec5104e3b642f54eef9c6a2aec3fe86691dc238e47178e270db2151c7778e93188a3a5c71c8e2f05f2078474d885907c23a742aa839b08961aec2c6831902fe3bb2777c38f008612a418c839b02fe34cc75ec4ad1d7a09b2776c61904d93b865478e2f1dc13bae18489291c26385c54b4ee9848238c4773c2cf04d93b967188ee3951e3b86586826c9dbf325c64e8ca11946230274dce93188a358c6af82f903c2216474d4edd97aa3b6e3688c149db32c1427f4ed79d8610cc072892d10ea1b443be8c151b8a3b561638ece9da71c8c36c85471a66010c2548319073605fc716861904d93b465aa876b06693b3e5c88ecf1922324c57285eb01421612767ce91150e04ac4bc80a115ca32642f54ecd9d26311417c81e110b23a82765c3311b761df2764c7e31d8709fc763ca05058e2e447628ec7192632647614ec79d8e0d744778a0507d60b1c5fa80a11b1217aa763c12b0b0a2a1c7488c9115ca36046c185eb17ea1e841f588ee9d8b325464d8ec3986e3a445728ec192f22a1a75fc38f0952151a75ec61913013ade7498c451d2e3adc2aa838f08960be40f08ead10b205fc75083190d760e6a75dcc97193a23041024eb99b7e371c7594eb58a7a2a04339855f1b7e371c0ce807d0e76267475a4eb78ffa)) (q (ReplayFast.packedGroup 6 0xbe43e4513d83d228ac5bb513b8b1a438c715826ca273383c3bc819514b944de7088e13052543ee57690fa9f173e2c2c08e69156144d61de8c811c7944ce7ce89bc9ddf075c5db4eb787c2423c14d81d106f600c43ab8eb6a10f3eac7078a5d094e19b27edc45d14d53ade4df8eb71fb60d3a75bc3e1211e0a6c0e8837b00621d5c5608eb7124a3bbc8434ebf9ce639f473f852b1d7e0e6a84fcc971926427a898c4d9225f23cc1e6504ba09629aa896c34d224230b48518a1aa1f32d447d58e0f184643e487e512b9f56383c31780b1065219b460e9129a092003a893c5a31d921df2820d0411ee542867768c7a9d0b00b43c78c2c9da734cc74c4e259da6389287dcfab1c1e187c2c090faa0a7414c6ad8fd8a1d707a48754e899d122aec74286d92142151a849c55f21261142892cb1d2247122c06e50a19d024282890cf5b15ae1ed2850d0a11ab6357448f839b1fa641ae25482f9071d4286850906aa19339ec7438e8b21913b9e7738240a23f16b42928745145a3a7a88ecfb30529436e45482ce9cbf3a0c72f90daa23724240a051199d5619a288bc3910016359a88aca8f0cd1444e4e18226a087410c2d64ff98d963fe272fc38f123e3f4c17c50f39cf643cc86d50279f2a409a72ece5d1cbe1c92888ce111c2622d2877c777081243ba872ce651371438603f90e0a0a73a842a384c70db22f7c8298abb21ca0e6a826c78f2099443e718858d21c609b2886cfbb1911442e5478ee311ee38ac863510998d203aa883cd391ace200437f821ea20b198411150ef9c22384c70a8ead21de1692870cdf31ebe1ddc35290e100c1440e7708668a11b42341a751019f9a244287fc73313260aca84dd09b157543f66118b510c6543ee31990f9a03a1de2841c6671bf2420a87bc0d50a563a4c3e450f580f2129c61c50f38a563a4c1c7504d9f26219482650f191c63dca841cab71242420c03450efa00e1f92876c7330b3221a4182809101b2314446d8a3d153e2c7c83c81ab0d860d342a680e71d5943ae1cb8068a1d31b0c22e80e6a1cf3b9433450e598d239fc867c5ad123e28b42924ea18c820be41c7887f095216b41cd85250e8a28b47504e258b1a3b3439184ad1c4638948674ead8b9e37bc0bc4d579f76355a74bce970ecd3a6674c8eaca11f423c1954ecd9d9a1e9a871ce990c314386812833e9fc738a47188fe2a187430c5554fdb9d3234cc7ed4ed997be31a41cd50719c4e38d471c84ad15760e6c0998c6911ee2f7c454506984e61c442bc845912aa27ac271863720d241c41c288df0da21b1c1a790131fce3b62866d0cd1859437e1a790dd8d8e237a86dce871d16433a86cc45d0d85435e50d90d58ba2000a869cd8b1b0a3b3c1638d8f045e2dbc0828dc70df23b7461d890d029543467e2886d1af2095a867c39b157612a484d50cd8aa2413c5bb50cb9fa21b7a864c52b07362aec3a288a90b5a31a45ef508d89ae4232863c8a915753af674c8e291c623af2862ca3d0a61430e48f90c1945a24526abcd531aae001285fc0f5217b066423250bb878e1aa442280bca173381c7068df0a16f303c6dccfb91b7141a654086730abe41a285ac57f0e7209e2859c45d0fe942866b08e791d023a24295891f21422aea858c91517be2aac5244e9d8c8214943a28a2d1d3942be19087caa09b3d84826509f9f6622e2852cb85214936a622e8ba29eaf36a47ab4fd99fb20e6c73a90530db2427c29550ad927626e2855c38510e942a60d580910c560c142cc8868a0d73a14835839aa14f18ac2cc50a59ec23e5c51c904ca05326ac462507d90d241f2818ca810ce6157c0ce807d20623b1c814894ca1470c845f450a19fa61b6484fc7450a8e16b443f509d915223da84dc5470db13ae654086730abe067403e8cc9164e052c76b88751d7142662aa9086a12f3e2c55850299d8a40a42284ec59ebe3b1284ac48b06e5424e0ce807d164d3a967d38ea4a1233ef40ab4ea797de30ca752c4fd11d23a940c38ea6a11f31dc1b38ecd83823a6674c83191d2f010c74b8ecd071d42262bc845912aa27ac27181d7176e317c844507981b228f483c8a9ea11b1ccc0b48599211721a449250898a7a1d7c01d8eb8a10f21a426b90858e661662841c0612103412c3fa507f9dc62964027507d860a024274ac4a91d2a035283dcb5b139541e63998b1f0b3206ac4349075060a0d3404850778cc2210a83acc071ee22052839c95513d541c65ea857908b225544f584e30c6e0e142198875125a3ae2837c55f033a01f2836c48b038541ae73c8e890a563afe55d8e931d7e1b62834c19d00fa40a26dccdb91c2e3874737821ca0cf04cc5b15065921a041437c8c3aa0c726043344e99850e05fc74c8546a0c3070c82fc48b089d41761338df0a09b0254616904d11b9416e72e8484a0b333241178b6f020a371c37c877d18763b2448685a2a0af3f2c2c45055986e2b92829ce331575414654f8a3ca09f198410b504d93560f02825c45d159d41262e8817aa08f01846f7820aa02f36c480b50459ebe0842821ce7b1d0614ac48f8fd30e894106471819902b53fa681a8c9520621b446e58dcf1fd140fe6b484eea07b2a2c68283609b8715e444a82269daf3b0c76b887517ea370c3be503b8cee366419f5039996a3e6c206903783a6339c1725035a0621b4475a81751502) (q (ReplayFast.packedGroup 6 0x16b26c6cd8d21ba3b026c6cd8d194e0d3a760cec11b023fa2760cd8b04093a467608e909947328c64ecc97193a328426e4ca7992e327403a4e999a6a3a6281ad035194e45e27f3d0351fce329c6499088a06b327c8858bf4a11330dc76751759dbe364c1a74e9f9b263a7a885d10b22ea044458c8462a2eb45d45388a37022145d60008b3b08c5442e885917500021d44231517594e21084088510b8222073423150599a223e9467c8b491e5a1bea773cabb073631a45ef88a910fe151c36c8dd31b8e36fc7738b6313be30cc4848a9f147a036413987110af211644aa89eb09c6075c82c8ca91b263a7c75788df0da2442c1f08ccf19aa0814198877d176e45d282cc9df1866242454f8a3d01b2374c6e78dcb20b209cc3888eb52112237c3638ebb069d41660ba8ca3069e1b1c77488df1c7a1a145ad87711e9e416427a820509621f7432886a9017a21141e383e1199e335481a50599b0a081482c915ea2eb00ec4964ca39942328c8ba8eb09d7732846518eba9dd321fc2a38e8b1d0e374c7748dc71b7e364c76f834f1c62363c6c58ccf19aa335c86483310efa2fd4773916716c61cec4ef807d18660674484855f153e19cc51e8a8101b24372774d0d315760f8427a86d909623ba43ee88a90ca22f7c3548c69017a0e6c4228d331fc53fae7e383bb13a626426e6cfcf06793abe80982c71b2236344138c15160a3abc5fa4e259f8e2eaa802c35f1a3e137c5518cf712e6389480251999f561de27fdce151c223fea712c97b165600d289dcfbb1c2e38440c48f9513ed455e4cd874322ad3b4e2c68ed32276389455d51579f4a3d7c7cd915714c93a8e6c28d8b1d9e0b1c6c78bf5182a377475a8ea30b961144762894c9d7f38147cd8015159e1e0c1b580609acb35946b18d5f1d7d3b0e7618330a06b40d48cc8dbf06613ade1f0908f053607441bd80310eae3adc4df8abb1c6a0d3a76ecf9f05c1462669d8f0b1e364622818cf3f028e344c15150699b0e30dc64b834f0d8e237c7cf8d85040a41a48188b0308a137460a584330a7a05d46e88edd1b0a08146e88dcd1b9237042d18feb1d923aca76ecedd1da93b9612f877ca2e7134c2c4512fa25e140a887cd931dbe0d3c88781691abe358c49291731dca3a7475e5173a2e621a28bbcddd1bb6094c7c28676a2e3364c76f834f1b1636147678d8f0d8e45c446f89691d6a38040ba91771005426684c8924a333325454086730abe067403e873b1b8e372c6e7877d22ce2fd28cbcdb11cca3814407820b07e6465683d822c9fab357c7ea519399b60a427eacdd31cbe3f541f04e5f9aba356c72f51919c32387c4e44eab920e3d9c5d64ee195823b844928d3510d23aac8b9518f9e66424a8c6cd311a5a35343378614a317305438e516995da45a446e89ab0f1e0f048b5518994be3c641128efb0c860da28c3cbc111aa342a8c2c0a523071bfc2f950bb8be61bfc4f250719f4e1c5a8bad1751609442e02a86c722161f741a7865120e22d8c85d4fe3878e3f8c5b1518192122a7a8bfccf905493a5674a839aa2fb212413e505181b22424828517b9f6a384c70a8386a18f16e478c87d2a2ab3e948aa4ffb9cca3fea885c0550fba194435480bd108a0f1c5b18d35221619a45f78c3312122a7c51e80d90d8e0d3c7178e35218e3b9a872c93b21c945e654086730abe067403e873b199a334c6df8dc70662459c3be517780b6183c0db8eaf22eb12f45fa50239be2272481185b09dc31c8c2c6844b01f20a6c0e8837b00621d5c56089bf124a0d3c4348ee122e7166433487330ffa135a6decf0d034a084c52f84710d9630f46de8d1112e53b5e0958585150e2b946488e909d3b34cc75fcfd91d7e3f72771cd1714de069478685bd054a0bec2c4510f9b2638c476f910f069e112c0b4892510d2166439984d70ffa155433483e11d123b8a750ce9d1d413ae647984d89d472a04339855f033a01f475a81751b162c9c0a58ea3160a3abc6df8a810ce6157c0ce807d1b0a362c76782c71b1e2fd460a86d117aa3ae45938ed7066145c61398afd1fd23ad410281751b26434c1a7916f8d8e0ae28b6cd3b1f4a3c2c61e819f17822a444468efb1e46297a837d06f0e7545ae7d88c2d1b361ba2858c52b123e28b48584ecb88662f5449688751d9545a67b0878f0129459e7618875133a0e1401d892d0da230541638ecf1b0a0812864cd651ac6357c7418fdd219145966a5848f025d458e7078fab14b93f7e7e488b701593a6e6b28e9b1fbe0e6a74fcd871fd20812774cd931dbe3ba41a78b6309620f1c3ee88450ca202f435450d3a1a6457a76dcd151ff13b766e88dcd1b9237042198ea31dba2c141988eaf125a3b6c5fa4fd381023c6c5124e939d0239e417c8e931fa63a7a8b0cf9b02d625ec50e515f845e2dbc0828dbf0df20cc461d890d1dad3ff6691897b1ff945768368892a2b7174423a4ed79d86196c0a585a31d4608145828d851b16363c7578feb19ba3b5a8acccb70f4628728abcff314d945565018ec4a2a715a47b48b74a2973eac79f914aa2a326cc3c6815ea29f003c190817b1f96399419480b1183945367e58e6506522e7c60e514b95123cd437a51499ebe29b47f98ed0a0bf417c28e5147a26e3fd476851459f3e057a814d02904d540564b99014a2873e6c68a86c903a5450657e8968a27f) (ReplayFast.packedGroup 6 0x4bbe3418c1ea5db122c2df8164a5d7122c4bb8ca4a5d3122c31f52e7891608f2972c48b03e14b8e2458116a5c3122c5af52df8916218296ec48b0a5d4b6e3e889e31a7146ce3e88447236533663e882db19b14b663e8803ca5af1f445e152d58fa210da969c7d115b94b463e887d6a59f1f4427852cd8fa2194a965c7d112b54b263e8860aa58f1f4434e52c58fa21f0a961c709079634e2960c70900363c9295fc70915b6464a95ec70915223bea95dc70918d54ae63848b86a56f253418683a8a56b253429e85caa56725345ea8ec6a05f2fd440184bd036d462e5fa8803231640ba958c9ab002638f2957c9ab17163dca956c9ab0d7e37c2955c9ab0fe23d3a954c9ab14014a9e4d58572a54b26ac0fe52a3935620628d5cc8f23554a864fc903ea53f227c81f529d8232359a94dc21f1acd4a663408d66a52f08d4792529587ae3c92949c2af1a154a462fb8d0aa51f31cc8d9528d804246ca945c48323654a2657891b2a50f06348c952858bbe464a941c9d723254a063739192a4ff1c048c9527d9626336293dc62319b146d627491b4a4f3260c77d52778d2e3bea93ac0851df549ce53e8e3ca4e31e5c7b9526f89f23dca936caaf1be149ae04f8ca4a4d31dc47a7526794922f7a932c24116c5498e51e80d8a4c315e422c525f950219ca92ec14b0865496e29e8174a18343040a981f69d23183c7484fb5960a3a4627f8e909d7f3f2c75f516d9f7641040d351479f62451a8c4d18922d943867d290e0a1f73f1487d4fe39f4a3f8a823c6fd1c0a3e6c7e58777018e411a87ecfc521f93a167d88e84a0033e6c800504d9f6234ec733904ca2a33e7c8a851599f36456281bcf9b206d36f67d28d4b1a7616f47a48dbca2cb3f2c8b250f59f8a43d2890cf9f224143be7da90eea4b33eec00252579f96307292acfcb114d494e7e5882ca4a33f2c262524f9f8a01e2926cfc5080d492e7da8386a4933ed42d252479f6a267a922cfb51549490e7cf8bc4a4833e8443e523f9f362db291ecf9b0f0548ee7cd8a64a473343c56f52379f6e083a91acfc70f6548ce6608606a4633f1c1bb522f9f420fb2916cfa1140d48ae7df861ca4533efc58752279f7e0b52912cf9b1439488e7d08040a4433ef4012521f9f3e26ca90ecfcf0c753e267c4823ea4373f3c4ae52199f7627da90bcfbb034d48567dd83daa4273f1442552119f8a287a907cf9f0a2d48367cf80baa4173f1431952099f8a30e2903cfbd152d48167de848ca4073ef409c52019f7a092a8ffcfb109a147f67d88c2ca3f73ec414951f99f6201a28fbcf9f0f6947d67d886e8994b32942c151f39f9e31028f8cfa7036547be7e78784a3db3f3c08651eb9f42319a8f4cfa10871479e7df876ea3cb3f1462a51e39f3e057a8f0cf9f0729477e7e28256a3bb3f1435651db9f8a127a8eccfcf0815475e7e78850a3ab3ec405c51d39f622ea28e8cfb105b9473e7948a46a39b3ed42a151cb9f9604ba8e4cfcb0d25471e7e88ad4a38b3f4445651c39f8a21b28e0cfc5006946fe7cd82e4a37b3ec448251bb9f9625f28dccd3b14bd46de7cd8b20a36b329450651b399ba294a8d8cf9b0c5946be7cd8734a35b3e6c0e951ab9ad626c28d4cfb50ec1469e7da8b4ea34b3ed418951a39f6a24d28d0cf610129467e7d888b4a33b3f2c030519b9f36082a864cf3f219146667079198a2eb386c7e1892aa0633eac81851939a4a464a8bfcfa522fd44467d89110a26f3ec489b51399f5644e2762cfa51d893aa67d58ea8a0eb3eec83a51539f9e454a755cf9f1d553d766da8f5c9df73c2c77d503f9e8240fa7e9cfcf1fa5431e7cf90c6a07b3f2c81e50399a4640e28aacdfd22a93ba67749174a1e7397c879510ba216137275ecebd233604442008678a337466c10a85150cf1466e538849502213af675e919b14e200ac088519b842a240c33c4ebd822220f433c4ed59f62147c1038ba89d93383c7bf91989d673f2c1f94fe399f23ce461e50af83562c7c54f4f8b9ad23854708900f1f1642bc2a051678ba21cf2864cfab00ee0bb437a4cd79f8e264289dcf5b22753b2e75786d11b263b2c1c282049d633e9c4e1515f9c0a203c6d88ed0a2f33e9c2e14ca19c0a3e6c283836b0f0540667af8fa5058a4062889c579112a382c8894d819cca2b3275bc45d124d434e5518d1322953b064ba8eac9d27180454f88bd12113b4e096813702bd3b5e7a7848b13a941567da814ca1733d841888683135242e264cccbd1ff140be3d0835d0b0a40bc64c8c9320a940be8178ed69ddf25544f584e31ddd423e14d908f01f2112c769838f1d2616347608722a05740ac1178b6f020a1be461d890d029610cc29e90d2a05708141178b6f020a1be461d890d0b4640aa770c44b0aa9329e65380c90f82075c27189eb12aa11642bc8711221e081284cc8451d3302f47f4c6a91d6b194464ec7dd21bb437427a8c9d00aa237c75a90d382ea434a653ca211192202c19b8c8506aa06b46538fe91d32112c84c8ac09fd33fa47708d651582249443485990e66135c3fe8eb70cd1329e7f48ee11d8335941f04fe99d123b8264ec20521ba13d41178b6f020a1be461d890d0b4640aa86ec05511be12c486e4ebb9d76237c3638d91193a0d3a75dcebb1b063fa275dcd8f0409437686e8ebb192e30dc7f450dd9d3e0d3a750c87f1d42)))) (q (q (ReplayFast.packedGroup 6 0x18f48e4511f8c82447aa09ce311c525046699940fa6aa419aa06cfd71ac23f729fccd851fce4fe464a8c9b26f9502e9a88e3126a950269328e311c6e436aa03cebd21314ffe00a8eed11264b747ac8dbb1dba4fd49ff5405a02a01747fc54039e5648cc2518197259247c270ece6f1c39481e4da9206a8033e5c047868d242d4ffe7ac91f6a7fb3abc9fc92b0a7f742b48358e739ce63f826c4cdb51b6e3b726c1d13f21ee39ce7398fdca7f3363c9fc518ba316360c4018827036d360e6c18d891d9d4fe68198fe4a7ef3df49c453f597964f129f9cf7d1be60bdc17393f1a7123fbc8b14ecb99aa333c76553ef9b62213c768512d9f622b5c89650cd9f623d7c86650059f563f1480250839f963ec48414ef39bfa3e7c77953ed8e3e3e6c68f914b226228728a4cdfd1f4a45228b4ce671a7645a29f5cfcb21c143e67018fc521f1429669d8e6121493ed603a85eb15ca2fd425e8fb49d2301d42f58ae51006016c74852339e7e3eac25186f4a2573f2c6fc912aa1d718347d890eaa04332dc8104cb1996223cc02b9232a3733c3437f8c7d23713c3e78786ff115e20ca8e7ce6b08ba31948e74cfb99f603fc1068bf8a7d33c345d8846f23714f9e7878bb10dc220ca9f2ccfb17622dc45fc4f8999b61a0c1b28f88a7c733ec3e8856117f14f867868709111a46e29efcf0f0e12132c41953dd99f61c244ab8bf8a12f35a44d585b3212d4f6e73589ab10f6473a91cce5b1356178c91c53d99e1a08948dc53d79e1a084c8dc53d599f60ce45fc53d39ad21f2c84b53d19cd6098c8e753cf9cd600fc8e753cd9cb6276c91c53cb9cb61fe491c53c999b6162c7c44ee79d163b9a8a6c9ef1bf245328c6c90f197a4632808cdfd1f4a3e146d88f5f1f3620942fa8a9d20220cfa89ecf5f1f4a183489e53c79b6e3e741cf51339b6e44ca9e2cdb71f3a059a9e1cdb71f3a1f6a9e0ce6d1f9a1d02880ce6d22014efe7368fcd03b94ef67d78e1305fd4eee7d78e1312354ee667c8fa509c94ede67c8fa511954ed667c8fa51879406e6908fab20354ece7e18e1b01c54ec66598f990a65349e6938fad02394476698911ca75f34b47e08b52a75b34b47e0843ea75735547e68c629a533ebc694826e9f533ea406253a99f82386438c4cc39f3a330c53c53a79e7e3eac46153a59e7e3eac03b53a39e7e3eac26f53a199f23e9461e539f99f23e9437d539d9e7e3eac151539b9e7e3eac37a53999cda3f3459653979f461ad270ecfb91c3a19fa9cace131f5e1d3a9c9cfab1c1e19b29c8cfab1c1e2d929c7cfab1c1e080282dcfc920b54e367e18e1b0a714e2e7cc8dab0c694e267af8fa514d941167d29044a70f3d7c7d28b76a0773e947af903aa70b3e947af833ea7073e947af8676a02f38147cd9016a7033f0470c82c2a6ff38647e088ea9f6738547d98e1f128d331e70a8fb31c3e0c92695cd2b1f72331c5ff4f57998217443598f569ebb3c2422e82b71eb94df603a85eb15ca209c7da537b998226ac2528f56a6f33c243878f5ca2ef3e946ff91769df334ac6638ef89f1f3eb47088f8e9f1b3eb47088f8ca13f34c484f53779a1e23cc0e58900a6eb343c384872d12014dce6878b171201468669d819915f646829b8cd3b0ba21c348d0536f9a7626ac46e91a0a0e7114483984e30c6d42ae10290ab0ef9449e89382049ddf3bbc102536d840a0e14219536b840a168c32d5369844e2a045335367866225343af85ca9d8f0cc44a6892d1d8d4d96198875f02e944261cd9109137141ae835839aa6c70e6c21d83b09dc312b4027898114b13b3625683e11d9a3b82831d0630959419e83384ac9d330f843008e9917de01c28b7c3e10b1a3b82753cea707c1426684c83c707c13fa67f482e30355429e0d5908f214d446e159911b1d6940ae1a7896922de40aa845c34f211605a29b0c77d029621d2653c03b0ef93b966538ee4a18314ac06a891f21820ec29afc52b01aa1d144d350c3a18614aa89fd13f01a94d7645e8600a6b7236c04890dd18a214c29acc8db18a2036264ecc9d084e236a862c091218a437286dcabb21b609b274bcabb13723a5c36c509da13a2aea9abcabb00c602aa9aacb0d04d9438e871826ca6a7013c2c68888a6a3013c5478a589a7323cc5f98d389a1723cc3838d0a9df723cc2c78efaa69f23cc281534d91e627b29a5c6ff100234e2792c6ff08fa3c929a4c6ff026a3bea9a3c6ff18414d1637f883ea6871bfc04953418dfe0bf271ec1990d0a38f2878c19921e137c60cc85b11be14cfe0cc87eaa67b0664645533b83321d6299cc199105d4cde2e887d902c94cd62e8822b1c794cce2e881551be132962e88b8f19493d3e2e889431e9d4cc62e88130a65f1744397532d8ba22952995c5d109254ca62e8804ca64f17441fa53258ba2231a991c5d10a754c862e88540a63f11741ce8164a63b11742398e3c9ee7117404c8f72a63711743cf8ca4a63311740788f4ea62f1174207531588ba0b7a989c45d149d4c4622e8c0aa61f1174181519381fe0efc8c9530d81fe2032985c0ff03cd4c2607f829c9acf2ec453b8d66a60f2ec407e8d38a60b2ec457a8d0aa07f2ec42fe903ea6072ec416553019762068a97fcbb110094bf65d883d0a5f71a0c15e8f72a5f31a0c4d48df0a5ef1a0c0fc8f4ea5eb1a0c4d252f38d060c2a978c6831685) (q (ReplayFast.packedGroup 6 0x38e46d693f528223b646df8e9f1d5e45046e38e7b1d06511460094bb299238e46d693f528223b64a5d8c0122063efc70b8e11297a044c9019075156a4c84a5f90151ff236c43f48ffb1fae42b4a608fdca993329ca64902c9fc3536c7f054e39d5e3fb46c994dea9c33af46e98ea6a9bf42ac6649458a9bb43dc89f94db9ab63f72a6ccc5f26ce4ad4a6bccc9194d53568e39392a9a734447f154d1a95e3f1c6d693f51c2a38446d885f51ff644dc4e490ad104a343c83994cf9a3a4722a66cea723023efc7578e171c2a384495a902d026e2e7477e9203291641d455a9321299632742fa8eaca99732fc5f0927ea993531c9d193a71a06344c78c927f17c23fe2a63d4bb1802531ca5d8b79180232fc5f0927f23823c8c78c8d7f274a3f746828e631fad531e7fc8d13028e4e947ee8f1b1e3253167eb94c381da49fc684929ea983168480d54bf9a262a8c9d154bda9762de460091c10f3233dc7ee93a3274e3f5c6828f1b253d52ee34f841b29733f747eb54b7a14647d274ece351cde426c7508c011b5a38bc7138d2121924e941268e9d21c63b82a5acf7b07163e546e654979c5e389ca4b54b39c2a384473289c8a96320948fd54af9c2638448ff85c923e952b67098e11104a2a748ff54ab9a9a22dc82b5461a06e46bc65c816b1ff1401680a8cd31972347c79f9005202a334c6688cb91a3e3cfc6798cf504ea4e8c1508197079a4bfc78593e31a161eeca545005a36e211c45f8c3526124bfc06093a5200a3c5c5cb9460a9532e5c8e054a7a17e4e12a52ca9d2199528e73293eaa9433a9c828d05104e539b67368ff9197240daa4fce151c2239944f789c8a93b36448098d87293740bc64a8c9b193e3a42a4cccb919a6334446891b104ea0a8477f8e5aa92f34cca4ad0e320c5524e85193231c2638446c391371eab47d41d38f54a4073fa4738cebd1d4d39b668a816b235d39ae68a816b236d50466d68e2f1c4e5042737cdad1c5e4d549a84dc59a3a14a48e44dad9d7a426272dc66f24e9479e5448f351e02478a9fad2651c5e38d486d5395a4864d044f253bd85ee4e0a9b8ce67011e4dc29dccf3927713bce7109062a5bf3c0490f4e638fd21a7c94f4e8d9f0a4e0a747d459256a2f747c453cb98c247c2989cb2f270537b671690e2a7ff128c9ce4e3f9bde379c7c18a031da200547768d891bce3e0c5018def1da2005480693851c7e3ffc2f7931519064aa48ab914905ee4ffc449901515262cbc34c8ddd1bda385498993cb1c7e3a3c7468e6324160eec4e98e24a7974f2c58586a525be3e6c9bf8f5b00923bca96fce8325ca401c96f8dc727794c4e7418e15200e384c70b8e111bce3e0c80693851c7e4c4c8598eed25d24b9484a92df25ba4e546e393f51dba39ec9e582532732385c70a82530d4a479a9cad00724924ba4972909525be4b7475591fb1b8e38fc9c693c5272a4e641298e7b247137b66f38f83201a4e1471f85ef26263bb495492e5212a401c96f92dd1bda37ac72d92ab226a36b46e28e6f1cd639b473a8e7d1ce23dcc9e58f5b1616094c352937f277a479c75593c5272a4e3420c9248a72b41549ca9202a3cf3d6c21291e7292626bc924938ca92741549ca9220a77b482c92683fb27664ef4924504ba3da412c75954919bf21ddc8ce548f8eee495aa46c2c516064ad48c5548ba18a46046e98ea6a9133a2c743944528f934ae65a8c75206d489e8869259244e159c1fb92cb1a55521e9b48e091c1650e4a42c81f1d61489e88692590ace489aa41cdbf1b8e52068558ec29def1a34576834d23f641d4854c9b51b713ad675a86a912120b8c0a081ab05662a542eb89710d59423e8478229111e42a286ecef721b9435e6f987431f062c0c9c490d71db951fe799939ea8073e7440f940326d151f676c909ca8f7460488d8161218951e67df920ca8ef3ae4912547593a60a34a39d0af218951c67d98eaca8df3cd48f1546da5d6117aa35c6c91f6951a69129467922e5196799939ea8c707cc9cf5461a02a3fe49f180a7230d517e6689225248632d40ff8fb4a8bb37746c28bd3113a4e249c183a71ea5516e806926ca8b34db481654579a9a4a42a2ad01f22ed514e80a8d1518022344a28d225166a4e8aa27cdc71b7e50362c38501288d397e7418e7b1cbe5034879544da10a498c9ac944d283e42baa26d08524c64d6400890aea89707cc8da54499b8e36fc6658cd1288f329c81654459d0639ec88f54439b8e36fc6c2942da6da50b2a20cf85207550fe6e3943d9b7e50ee893936b19923b0aa1cd25f20de4db46e38dbf285b3b1ca1692b2a2033a0c7058e091f0e1fbc8fc83971b4e26d46d2920d1d623dc4880921aa86f371c6df8ca31dde50d692d8c5f194e33249b25433992a326c61b937ca86350a48c58c95186d50be92f906f26da371c6df8fed205a50b666490aaa853373c7678dcb1dea50a464a902ea853373c7678dcb206a3bd47488c9b205d50ae7438e831cf63a2ca158e871d063a2c6ad8d5d1fba427483590aca85750ac7eb8fdd1ac23f84a14542b9d1621fc856909ca85342b484e50999ba64262a13cab927ad50966e38ca6a07f1da481f5423a4be3fb4849925d1b7e371c8168cc926c150867a693d6a83f32f47839274a83b24f465f8504a837460488d8c9d04c24312a0cc0c7247d505e247929ea82b) (ReplayFast.packedGroup 6 0x37c44984f5595a2491c0ec82f325e74bcc8598f5523f5546670a8e111d5a3272a12cf332741541660088d11a3e32e49128cf302d654149cd90151a563a2678c9274a95b385470894acaa13234465c922502d6541480a8d2b283d53eea7d94af2a1246bc7448cc92a2e509492d55179c7236b49fa94af1db2527468f94b511a25112a8ad2ff199e3bf479a92bf274a43246b78d669d1336fca7d94af235e317ca848e391b5a4fd476c8eaf205a51144689365293a347c6e39461194d53b671c8dad27ea3b64a7f86a5153a53b479b94dc9acb35947448ea6aa27428c05951af9b263af477792610e22374c87982732206543e93195119d4e4602a84ce391b5a4fd46df94fb295e3b646c9944511a25424139871124c23bbca85949d21e6440ca709511296a348c7048e0d29ea42b46818d151ff240546868ccd1996384c6c88e151b0e3e6467f8fb51586543c88d55119b7e3abc816950904e61c44a7d94af21e6440ca708d9324c23bbca85949d1d3e450471c8dad27ea3b64a2288d11c2638546818f991c1238346e395111a2a371c6df91bf235e32dc0b59446aa2353d4653901528c217046fa8d23223642b4a87c7770812543692480ad26734ce4594550b98be496c9b28cc928495426931918129c252bc8799102aa0f1a94a7f5505996636446c38cd104ea3ed2a81c77724915406324848f1532360aa7fce131c22529c8ff54fd916e472a681d1af1a0646c2a57ce352822426c72f887ea96b32dc8df54fb9c6a53ec84d8e5f10fd53de073920321b241d2a74c7692961539e3b285d329b152b67569358a9933abc6c9936d29c60a1495a54fb9b7e440ca0894fb220638e46d693f528223b646df8fbf1d3e3abc6c98fc5299238647e08dc71d7a538c753906f2302498c139871124c23bbc7048e7b1d065124a228b79297a4504700831729b204dc5ce80af2406522ca60902d194e52b46698e011c7236b49fa94111db2498c1398711288a06941548eaf1b26498477794491d0639ec7038e0d1c123f0470b8e111e72444ca6d9015280a36c4a7294e71fa24e4c7b28f671ed24be4a7454e796f20aa48e0879919e23f749218fd71e46539aa56d0731efa2094a568e131c22003c44590a3255247ec2fa9380a95b4e4c7e891c10f323f7489f94ad153a529aa7dce6f08ae1d940fa85d329e653ba7a5c5491e964a7aa77d4e320de3af471c8dad27ea3b6474f8eaf1b26374c7068e071cf63a0ca228ea71802460493182730e2245049308eef29b23cd4a7794f529f63cd4753918124c609cc3888e391b5a4fd476c8fbf1c2e384428689870912480c74c9075156a056c990933d29f24e94a768fd129ee344c86492331fba370ca5a913ea9ef53dc80a54fba91653ec753918124c609cc388926120de52bc6898d1929f2405483983111b6239947af92f8a95f3cd4753918124c609cc3888fbf1c2e38449d290c91fa23f747eb8027227e1264a5783c101ea3fdc83d933d20ea3acc8a992031cca28c480a8e9924660e2c6e154fba9da348485654f99b5a4fd46898d21202a42b4a7bcdb1296553d67418e7b299953b671c8dad27ea53b476c54f38ba6538c75e81f50eca115c71c8dad27ea3b647df8e9f1d5e364c70c8fc105de3a9c8c0926304e61c448a092611dde536479a8e0d1c0e39ec7419445180253c4a45898724061a3480a8c9d21a6329c81694b19dfa32fc93f54f1a9de49847098e1129e23d94a5894ef24c238e46d693f51db253cc7ee8d5b2192079468c90f71f0a41caa79cf6524c241bc71c8dad27ea3b648358fd7049a009c856913f09323dec7c294af1b8641cc2a88d19246653aaa58d3a51a263464a7590730aa252c2a78ce391b5a4fd476c94f11c7236b49fa8ed91ebe209489b8551209e4e1454e86a529d6344c9d290c91fba41ac89f813b215953c68398d19274a43247ee906b1fae093401390ad227e1264a5783c101ea4aa483d933d1d6647b47328f9526fd53be71c8dad27ea3b646868e0529db4e948648fdd20d63f5c12690aca9d74054a028db125f153a62da9218a9cf354494f54e59c2e3844007888b26663fdc7b68f6f2431536e79c81a51b5a38bc7138d11273e07cc9aa82a120ce3bfc65e847124e9444e7578d9324c609cc38892611dde512479c8e131c223fe464e8d1129a617d47e391f50aa24bc49cf911303e6536a889cd111e7238249cf924320b23e8c7ce8dc31eea444aa6dceff054153060d28d9324c609cc38892611dde36446c38cc9199a3bf4653927f2996496c6818cc119763fe464e8fb50bea5304700926120de3ce479790731b86209417b9137217e4fdaa60d4c728c641caa63ce01104a44dc2a88fff209e466c34c93f6a97b3004a5d94bd194e40b4a6393a3274e340ca6acf1924fd5326a64827324c646048818ebd1ba63a9aa68ce811cf253367f0906aa993504471c94c920d639ec7418fe0a993364c38892611dde38e46d693f528223b648818dbf1f7e3abc70b8e111ba63af4a648e0102fa0c5ca6c8137015e480c83a85b5220a382473d8e83288a53347e893931f025372a66ce011b2649847778c5f1f8a3efc7578e171c22069453794cd26da329c66493671c1204dc5ce9203291641d455a85b502b64c848519105267e52bc7e394d1202a534c8398f7d295a1a94a6a54c99ba6364c38892611dde))) (q (ReplayFast.packedGroup 6 0x336c66794fb1f7e46bc6d693f51d5e38e476c950b298e50148798e6f163607b4a458e7904e61c449308dd51ff2344c6fb90e1288a30046e38e7b1d064e947938f331e6a41cca6c8a0329d94386a918cdb1b8e538a6eace7904e61c449309523199e531c6e98ea729f650148798e6f1636522c06f81ed2a1638e46d693f51db2336c7db91af1d5e1cfc35b911b1baa511460094cb2962371ca7a8f1929b242b49d281731a26346480a90731cca3e0c8704dd59f7e384c70a94e3299237546ec8dd7188e491c74c82f31b523baa73cd523199e531ca7d940521e639bc58d948b03da1ff426b90852a1638e46d693f51db2336c7db8fbf235e3abc7098e171c2a384493191811d4e372470c8e791d02534488f8c01295a385c7088f191e0a4e94a7c90aea95b532ca5690ed01ce04dc85994d902e647eaa02d4c72a163eaca918cdb29f63edc3b285d329e653baa63d0f32205539e8d794e71d5d542e71c8dad27ea3b64a918cdb199653ec6c8901321e6542c81794c72a46333ca028e391b5a4fd476c90f329f6514c6e98ea719b609cc388950b2052522c66590131b2240bc9308fb71f7e364ca869523199e501471c8dad27ea3b6487994fb28a6374c7538cdb2a1640a4a458ccb202636448178fab1f6e3efc0ed814f22363d54a7194f5215a54a4a49815124455436a33936d2a1a538aa63ce6f03da037ca6a9444a8cf460464e8cb71c263844a2288d1034a541ca8c80e725e642cca3391faaa0f3f04346927f1e0a3fa2a33cff91a3e304c912946720e554367539181193a3efc7578dd51bb22b4495a949325e602cca8c8eeb0d1a3a645188fe8aa5351140d288d1199e374c753814f22363edc13987111c1a382468f92611c2638547088df90eee41e492481d905e64bbc859872523f63e8c609946520e541e665b8f9924493d567098e151c22361c6ec8dd71ea940a6a918ccb29f63644809902f1a3e5424a22550ba35e542a927d07b24ad514e3fe84d71c7236b49fa8ed91992332c6678fbf235e3644809926323023a9c6e48e191c3639e474094d1194e447c92d902f1a3e54248898e6f03da037ca6a5113996e347c60088d1210a3edc8898cb724c63edc6d693f51c2e076c0a790ad21fe514c11d94d524fe3f44782924f205241e2a29c77722f6401c270924f1fa2514a889cff9295a402c462924f1fa25142a84ccb711a233346658d911b0e125c17a92251ff21b247da8f0324e950168799102a9ab300468f8cb729aa4e92979ce131c22361c9795425a84a41caa91cebd29f636fc8d78c5f26ca548c7578d9328b241bc86c94052a12444c6df91af18be4d94a9190d92a12440c0fa9528a22739bc58d91031c7236b49fa8ed9288a0694154902d1f6e3efc74f948b2226542488194e0a227460493182730e224504930817d062e329c9b38cd119a6382470694f5222638048c0926304e61c449308e391b5a4fd486c8ed9288a3edc7098e150e7e1adc856911b2a1a38047be88252a0d543683994db018e1ddca8651139ff232748898db1298e41caa84d0f321b338d486c54059d7a374c87991031d5e364c6df94591c7236b49fa8ed9288a30047d591af18be4d94a9194fb1f6e3a9c8c0926304e61c4493095291cde2c6c0f6948b280a53ec0f691af18be36fc9b295231d5e40b47db8fbf02e60a1489b8ca70aa252fc7ff90151ff236c435b8df72a12446aa02d3671e6a4e946868d131a3240548398e0d1c0e371ca778db11ebe4904a02933302a15426063919aaa5346bc62f8dbf26ca548ca7d8fb70eca174ca7994eea1d3402c46254f9a9f243a483a51af9c6a46bca088e5f10fe426aa91ce3521b23abc6c994fb2a4652746df9459205a3edc7df8dad27ea3a7c71c8ed9235e511446890f3220654a4879910324c653848c0552984e6374c75e871122823a9c8c0952924c2440c71c8dad27ea3b64a2291af293a53ec7db8fbf1c2e38440ed82f51656522c73789cd16a2129c6539493001e2ad470494f5215a380c9c98f671ed23df490c90731fd2346ca845529993a54a46fa949d1ff234548c08c9d24c238e46d693f51db251140d282a911a246bca7d8fb71f7e3abc6c88e171c22361c4e68b51094e329ca6c8cd302d63824a7a92251982517c7fc8fb71b5a4fd42ca840d29a642b48398e651ebe546aa2fd48b2926003c55a93931ece3da4793921928be3c047f455299cde289c5dd88532916446c6e394f5194e42b4a93949302a247aa86cd4112136397c43f55279cca3a0c73d8e0b1b8e38246fa8ff91a2a385c70a8e112a4e4584660951b159a3db47b780e72642436441192192751549e7bf87771bea3fe47098e2f1c2e38547088ead21de0c443f280e70d3244149789007212a4b9497490b3272645ec8fd83f922ea219c9008eb1273154966d693f51c72384c70a8e191c365344a5690ad0fca1ddc803924aa5e70c4497980e6aa4738d4a9194112136397c43f5523a35e317ca918dbf26c9548e7578d931b7e516481690f32206548c879910324c653848c0552384e6374c75e87111d4e46046e392611c7236b49fa8ed9293a46bca7d8fb7194e53d4a8f552198264382a8fce831cf6511460088d11a3e36b49fa95051ff232740b58aa3297e48949cd8cc11e6641cc7af8df32a3639948568a332a3b0934a5c551b9c0e383470a8e11159a) (q (ReplayFast.packedGroup 6 0x7d4a7091af205a174c65390d3202a39947028db11d7a115c15495231c2a38446e98e0d1c0e3a9c8c0926304e61c4493090ef1a3241cc7af90230d1a479c90150ef9c7236b49fa90d91db2511460082a9229633bc86354678726342a738ce712235547e41294a6a497065c97f87bb23ca470c3cc87e9222d549e881949721e5540e7098e15018e540a870d1db19ee4e9a804ce051c2638540638777233640249244dd99a263cd49d24d819b623854708880f1b013a066e38e8119b633246678dd91ff24384a9191af1b5a4fd47578e39194e496ca4e90d9196e345476c944511a20aa4a5a8fb72a4e37647fc91af1d023324653925b293a345471c8dad27ea436476c944511a252d487090f3196e333c9258b511cde2eec4298dd31d4e460488d94f5193a42b4a8f9224a49737647fc91af1d023324653925b293a345471c8dad27ea436476c944511a252d47db90e121e6336c66794e1249637647fc91af1d023324653925b293a34546c98eaf1fda42ac71c8dad27ea436476c944511a252d47db8cb7199e43843989467199e46046e98ea6a8cf498c64e82731ba61c4475392612a0e519ca7a948b081a0e2491290ad22363e64877524ba3d239bc0a88bbb2642459c9258e7b1d065464a5d8fc129a9549ea6c8efd23c649fca378f271f8253846fa95272302374c7535527aa320c4488292f51c1247ae84391eaaa3f32dc6668ccb1ff23e6436490ef05423f04a57cf0324fd3a066e38dd91ff253b4a4e8d152a4646bc6d693f51d5e38e46df902d194e43640b58ed9288a3a047578dbf1c7236b49fa90d91db2511446890e121e646bc8168ca71d7a52bc6ec8ff929da527468a8e151c222d44737951f1f6e289c5dd88531ba6522c753918122363a0ca7a8c9d215a39943bb9527184e45846608acd0fca401c972917522f53a06a6394d8aa3f38e46d693f521b23b64a2288d11ff23454a3054c799a6334446882a9298e4892a57cdc7295e4384a7094ed235e3abc6c98dbf28b240b475e8ca7293a38e46d693f521b23b647db90e11ba63a9c8c0926304e61c4493094f52a3d3bae73d8e832975375e732948eaa2f309c8ba54af9b8e37647fc94ed293a34548d78dad27ea3abc71c8dbf205a52bc6538ed9288a2344a304dd99b8e3762656cf05127a49fa6eccdd9197e336c6668cc9199643848d78dad27ea3abc71c8ca724b6527486c8ed921e651144688cad1bb233246c98eaf1fda42ac71c8dad27ea436476c9445055246bc653925b293a336c87095232a2e375c66782f5291643648798b2b1cde076c71c8dad27ea3b64a228731222654a4a7a90ac9baf536477e946e995b53846568b2b1cde2d44a6c8efd2962295c11d9275202a0a8468a8dd6995b3abc71c8dad27ea436476c9445055223448d78cbf19b633346659523296a343468a9015195a38e46d693f521b23b64a228b7921e6548c5a88f7f1cde532c5f08f05238643447e88dd32406382473d8e8327263f744458fd71fee31247754cada9b23bf4a58897f218e340c93a8cac9baf1b248ac4cad995a0a82775d13b227d444e66787fd09ae38e493191811d4e386470d94d1222537666e390e129da527465c9523235e36b49fa8eaf1c7237645958eeb29da52748d78dad27ea3abc71c90d91db251146df902d2a0a329a775d4e11b7e40b465390d919a2334c76c90f3288a39bc46882a916a253648638ced03fe48941508d151dfe405463a9274a4971ff426b8e131c2a460487f8ea71c36491c426924a9bb34384a76949d1972548c8d78dad27ea3abc71c8dd91dd6374c75e8ea71bae504476c944511a22de46df902d194e3824a7a8e811efe5014a6c4e81a93a37d473590151b5a4fd47098e151ffa340c8568f9919ea17048f2911b1fa210243bb939320be4922775d523235e36b49fa8eaf1c72375ca088e6f1db22d4449c94d9205a329ca22940591a20aa4a024dd79c6a426c72f887e9bb34384a7094ed293a32e4a76949d1a3e36b49fa8e3921b23b64a2288d1237d538674f914104e6498ca709180a9db46bc62f8dbf26c94386881949721e5375687f85a920f939e679c91e29db73bf4a6552f383425422a49d10527253fbe6fa83f904a64e4c7f793bcaa131a94a53d4a72221414679d93a0a17f42fc8cf54f39dfe53ee65e8e5aa98307fc86354059a0633b486354c7a18e32d4a85c1ff0541548e74f9523199e542ca6394051b924364a609405298e548c66d94fb1f6e1d940fa85d329e653baa60ce391b5a4fd476c9405298e542ca918cdb1996333ca7d8fbf235e3a7c75794e3288a5304a02926329c24602a60c2731ba6450475390f3062e460473794d91636037ca60948a9b9337240be9050a80b440ca4b90f2a98f4364a9194fb298e371c71c8dad27ea3b64a2288d1199a332466591af1b22404c653925b205e32dc8798e6f01be2cac93f8ff91e06345415086c9244954963fe84d7210a3edc93191811d4e35947378b2b1776214ca9290fea98f531c71c8dad27ea3b64a85952319b633246658ccf29f63edc7df91af1d3e3abc6c88e171c22404ca028ca724b651148178cb72a12498ca709180aa1309cc6e991411d4e2d448c094d91dfa49fc7e095092916524c9798ab52a3241d449e8fe8aa130bd476d9508a80b37244e690519d4e41448a054c7a1e6440aa85d0d92a46) (ReplayFast.packedGroup 6 0x417e924905f233154e66fa8e151c2239945669537862224c4882907b2722261492b4dd5a10a375493150819c2638446fc8e65210154d68ad923aa49f37e4732880f1b024004498836b249d54ce68893b4aa633d149eb552f96565272a96c9c1236d54ae653925a9e031fa46a88c491e864a7aa5ad49d1a46076ca5a4e9f9c2a384474f8eaca1d336c44f78ffb21d24932a2fd49d05ea3d52656ccbf19593d56a4e8d152a193c8665f90151a26349460087691aa249fc7908f19252205649cd550da96a5272814d07314060bdc8a454259cca38148248eb31f8e094ca1254ada02a344c50190731e66514ea3280d1273545167c48310a1c32da48e953fb94de069482b82fb276d34be4ac8e051d3b274c6e4c3e9228d532670295032a3f031c0ec8fff247d33de67b906aa1031264759908123e93e268828f891ece466273ccd4902c6415a67bc50f0c3e3f826bdd39b166a4892944d39b1e2e4a429e4cdb312ea527c99093c89af335e46bd92889d3f43a490551e79efa4662a73d0592125531668a952782d64892740c6a513a653fa747ceaf1b2651649b692b51eb236cc4ba8e8f062252caa91cdad27ea38e4a918e812a4e336ca6290d91db2511415494e729c2479c77e91e32a4e333ca628e9f1c7236b49fa90d91db233dca7a90ad21e63a04a7394e103ea39bc8ed94a12a4651141548cdb23ce3bf473c90731efa3d7ca658ff91a2e38045378f1b1ce6374c8218ea709a6460464e8db12a3e549c7408cdb298a539ca7091e71dfa38e46d693f521b23b64a2290f303ea39bca658ccf1ba63a9c8c08c9d19ee53d485691db1e3639cc8218b792a463edc42791e512e239c2a8fd51b1a1e472c8dd863d1f8e547ca4551db8c92123c82154e79b5a4fd471c952721b23b64a2282a92a46539c77e946ea9cf33dc6d693f51c72549c86c94f5215a348476c9445180243cc66d8e8129ce39bc77591db1d524e8c7fc8f1b028e410c739c0ed1a964a7a8edd5271c7236b49fa90d91db23baca228b79180233dca9194cb17c23c8c78c91db1d524e9c9d290ad1afe34148358e631ce53a7ea628cf72a4e336c6678e812a4636b49fa8e9f29c653242e98dc91dfa3cd474e8d2f1ff24fec6ec89e5268251ba9fdce3513164fec74b94109a5f3bf4a658d2f1d4240264c590ac9d3b38d47378e9d1d2d5316881949721e533dea938ccf1d02548c6d693f51c7233dca628efd21b23b64a2282a92012438471c8dad27ea436476c94450552549ca628efd2a463cd48a250e1a9c24384a028f3d23c5438687091811ba63a9a804d5232a4e531477e8e391b5a4fd486c8ed9288a0aa467b90f31d02532c73781f528de5382697cf351dfa33245f08cbf2506464c95f92ff1a5e2ec43184d2f818212cc48c8dd9274e470c8ed91e11afe1adc6978c791f5134be7e18d2f057d5316a938cf719b63a046d693f51c72539c8f394e121b23b6487994451cde300477594c52a4e33dc66d8e812992479ca708e391b5a4fd486c8ed929ce43cc7378eeb288a2de46008ccf2942548ca658be11e32470c9d28fb70a3e1adc6898d19291640548398db1104a4024a7c54c59ff2344c9d293a31e363c640a38e7b1d063f74a6254f99ba639c267bd103292e43ca8f3d1af1d5e05f418b94d8aa4f3a04a9191af18be36b49fa8eaf1b2638e4a938dbf28b240b486c8ed921e651141548b7914de11848f38e6f19ee5384700817d062e3af465393672a1652848398f5f1efa53e46e98ea7230239ec74194f5215a43b4a29948b104a52b47fc8c9d1a2e36c42fa951b294e343c7e38a9d2376134c7ee8fd7227e3cf47a1921ca95b43b439f94aca8a718f48f28cf1218d43b6324848f297152b68f291c30f321fa4a5c54f9aa463abc6c98dbf28b238e46d693f521b23b64a2282a9235e40b4740952719ee53840be8ca718be0c5c9b3950b1d7a52848398cd319a25424a4594c119ba0a8477f91e31e7a50146e9951121c1501605881c507f25372a50d2610e22374ca50550b99a6334473c90c71dfe542aa84c5631c023df4a8450e19c12380464e8db1101e39946c0951b06223d94a494cdd99a6334415494c129e60a8267bceaf1b7e436487991e71cde40b4a918cf71d5e36fc81691af19ba371c6534cf79b8e38e46d693f521b23b64a228b79180246bc65394f51dd633da9fdcdad27ea38e420d898b0d3e4fea67bd0ad297e406c7fc8cf70e7e4792a84c8252a1133767d58eaf1b7e436487991e71cde38e46d693f51db251145bc8c011d02548c8d78c5f19ba4384a9390d921e6479c7378e391b5a4fd476c944516f23a04a918173280a53e468990151ff236c46e98eeb201252b473854f9a1b243cc8f38e6f1c7236b49fa8ed9288a2de4600952329f238e46d693f521b23b64a228c011dd652faa7cd0151ff23bac9d18cf723ca08ec8ed50e1a6ce490479a90d302a240549908db1101e52cc7e08eeb21c152b61ad86b723c9501686c90f323ce39bc71c8dad27ea3b64a228c011d02203c80a8eeb297d479e86c95271d0236b49fa8e3903ea53848f394051a4253d485654059b7e549c74085d32a463abc71c8dad27ea436476c94450552539c0fa94e1235e40b46538c01229633bc863551999a63344a6082a11dfe51ba8f3ceaf1b2636fca2c8e391b5a4fd486c8ed9288a300474094e72a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x175c7df94f71ff54de660094ad1c7236b49fa8ed92a8e5384689937929963c6477593a4a6f33004a568e391b5a4fd476c8dc72a51517e8ca8eb2aa533abc6df902d2a8e53848d78ca71dd652faa56ce391b5a4fd476c9445295a38e46d693f51db2551ca708c012a523534690945f2a8e54a4a708d211a9a300471c8dad27ea3b649bc94f1274a4e8c81f814720854de66008dbf1d5e40b46e390eea8bf405411d8a8d28be49fca789378a8bf36fc757902d1b8e551ca708d21180246bc65394f1274a4e8c78d85a1253e410a9bccf19274943beaa394e1235e329ca7894beaa5352b47db8dbf2a8e5384a9191af1b5a4fd47578e392a5252b47db8e391b5a4fd476c90ef21e653d473790ad26f2371ca2f90b52a8e333c6e394a129c2344c6008dbf2a4646bc7578f212086051caa490c9274641cc7938f351fa25564a6c545f9c7236b49fa8ed92a8e4de46568cc929c2344c4688dbf0ffa135c8d78eaf194e496ca4e945f2a963a0411d94b122265362740d547199e52846008dbf29c246bc7578f211bf2410caa490c920e63c9c79a8e8129b143be6df8dc729c554a680a823b2a5243cca7a8e6f215a43bc66494b11b8e5364653925b2a0a32b471c8dad27ea3b64aa387fd09ae0bd4889954aaa0b52746d88d2f2992552c13094f8a1df40546d693f51c72551ca7a90ad1cca30041548fb71db236fca7091af18be3abc816936521de371c8d78c5f1b7e4d94757902d2a8e5384a828ca6a1df52746e38e051d7a329ca5090ef1fa2284c5cf955f1a3241cc6e99022aa5336fc6e394e2a22751d48899528a6f33edc6df91af18be3abc816936526f252746e3954729c2344c6008dbf2a4646bc7578ebd194e528455190d3297e4e6ca6c8fd11e4e3ccc83990b52ab3280c7028e3f2ab2556c9c453799b8e46bc62f8dbf26ca3abc816954729c2541465354ad9c7236b49fa8ed9288a52b471c8dad27ea3b649bc90f31b8e40545378c012a8e53846908d4d1b7e46bc62f8dad1d5e38bc7138ebd29c65284a7893a3274a472c8e48f1b1e4e3ccc79a8d7d1f8e41cca6c904326aa37cc94f90670ed2029c0b193651966552caab949ca07f1da465f8f1b1e3240fc94155699e6a4e6a9bcd4ad1c7236b49fa8ed91b8e4de2ab3c5bd281d4de65378c012a8e53846908d4d1b7e3cfc8d78eaf29e252fc9d193a52396329c78b8ab3205a32fc94854f1849a28cc82154ad9c7236b49fa8ed9288a371ca5654ef927a3c1495f55519c263844aa855659fe64e22a56cc010552234471c8dad27ea3b646df954729c2548c8d78eaf1d7a538ca5090f329ea39bc85694ad202a27bc6fc95652a8e36fc75e94a129c638e46d693f51db252b46fc90151cca27bc75791af18020aa446894e12a46317c7088cc926ca558ca4e8db121de3f445098b9f2abe346483990231c32386c8c8831120163ffc4628ed12412280c4128fbf26ce3374aa55565994e496c8168cbf2a0e54646d894c9293e0c444988fff20f639ec768914d21d23f445099565197e3c6479b927f0ed243daab2d3a51a3241cc501882529b2552c77e94e928de143487b50e99b62527c80588c50fca4b944f790e9241650962c993b2aa33527468f950ca0473d7c6d88cc91b7e551ca709523235e317c7578e151c22383470390231be21a3411692031da2280c41293672a32552aaafd3a3274a1684aaf50efa02a548c8778e191c3643a2877d5471b7e3af4a5094e31bf2405460094e12a4653ac8398d191e664e946df94e31d5e46bcaa38ebd1d4e460493182730e223a0c73d8e071c1a317c66489ef18020aa471c8dad27ea3b64a7090ef20de3a0ca9189ef1b625324aa394a1180206947098e1720524e6c864825b20863f746e18027227e0eeca1280b3085e1bdc90893b300a65592877d3671e6a43bc7df94ef29e21a34aa59519240553ae73d8e0b1c0e383480a8db11cca27bc70a8e111c4e3d7c81194eb266649b46f8868d075a08b47598ed104a6280c4af93cf26f23dcaab2c38b240140a68378f271e563ccc8148dc2aac7551ca708d1f28c155867c18e80a95b42d4aa394e11a2636fca718ebd29423abc8d78c01034a2344a918df92aba329c92d902d1eaa3c844ac9043028e552486493a320e63c9c79b8f351fa25364a568e3f2ab24e141298e7b21ed557e79b8fdd227d541e70c8ea72a0d55766fc954729c2344c60081a511a236fca9191af18be3abc6648aa321a652fc9b2939b26ce3f44799907328c252744ac94ad1c7e55648aa955b95261a6492b9195247955666fc904f201a0eb400a8ebf1942495a760cdc12a223fe46d68e2f1c2a38447138ec115da288caa58e71116e39e4a075511993a3af4a884dc99b92552aaabca0327bb17d4a534fa98e7e262c6908d4d1c7236b49fa8ed9180229bc9d293a323963c6c6be8e63208532ce6908f3f11a2300453791b7274a4e8c8e58cb31e2e3cac6798d7d0e8e4a447d493dd164555564129146aaa709345199116aaa3274c8fd554fa6824782aa6c8b71cf2503a944d0151e7e234460091b7166a26b4944554b9d7a522aa8cc9872a313a066098e80aa93346479990c8aa8f440ca4b90f29fc33d946f8506ba0d607140588fe0aa8b0b9c8b15543a0d61eac3938fe0a96b3abc92d94b5205955066889050aa7f0d6c8e0553d92e24792a9dd3652939) (ReplayFast.packedGroup 6 0x76ca7a90aca9db3fe46fa8dbf1d7a538ca7a90ad081a552ca7688311d3e538c75e8d15034a3edc81491af1d5e32dc24d902d194e531c91a86f7293e386470d90f49d3f3a7ca838ead2642374ca4f4e9fa35e3abc81694c5194d53b6aa38fb71b7e3af48148df50552548c8d78eaf1c2a3844a768e9f29da36fc75791af1ff2234481694c5194d527e0079547294240a4a918ea723023824931916304e61c4495052359c2638bc7088e2721464cbc8fa9137074e48d2950d06f1efa3dd48398cf7a0b2370aa76cfb71b7e538c75e8eaf235e40a46fa8ff91a2a548c7098e11196e126c8168ca729da531c7e391f50aa2441470493909f1339b47aa902918463e22736cf551cda551ca6b949d2a22076c8148dad27ea38e467b92a09cdb43cc7374cf799ee308c8564f559b8e3d547fc8e391b5a4fd476c944529ae527468a91af1d5e2344a958dbf205a51846534f559eaa39b471c8dad27ea3b64a2294d7293a32e48148dad27ea38e4468949f19ee308c8568d23237d39b68798e6e9eab38e46d693f51db23d54a224cff91a252746658ccd2a1a340c67f8ac305413a7ea838ead1d3e0c447df89d3220a53648cc8efd1e4e478aa76cff911a253147fc816b19a633448148df52a8e52840d28fb72a46384c7088cb50542531c7049391001e428c8fa9137074e41cca9bc1f3276d531e66491af18be3abc7df89d3298e4d9a7c4cfb72a8e535ca4e9029235e3abc7c48e6511a23edca6b949d2a6e3edca6b949d029e374caa390291c06548c7388e092722003c824877724ad54de7fc8db31a2a05ac66092249f13329c8798e6f1f123af48168cb72a0e54dc11d82f52962552c95a8f7f1d83274c87c55379cca40a470195231c2a38447fc95371d5936ce81495232a723fe28a2cd1b28c141e6aa3840920f1527e71c8dad27ea3b64a4f94d7293a46bc75788d1228a29bc4688e391b5a4fd476c949f29ae52746d9897521e653d48568d231d8232e48df5145a9ea42b4691950d205a51846534ec1a052551ca918ec11bea451283cce710b82340aa4fd4452a8e3e2475e94a129c639944f790291c06535ca4e9523235e3abc468949f1ff232e483c954729ae52744f78f8911a2527c7fc8cb91d7a5284a718e652052380ca9194992a9653b400791991efa41cc68d8e6ca0f3329c816950d2a0e346c8398f7d233244ac007844f220a412497285ef24ae482c9268777284953b673289ef2052380c8248eb3237e1a9468d9072a933332446895472052380ca6b949d2a4646bc62f8eaf29324d9c6818ec90b82003c82492570eee374c738549fa9ae52748149523235e3abca95902d194e39ac6608cb92a713e268148e032a4636cc4ba8f890622527a950d4d7293a38e46d693f51db24a84a228fb711a2551ca8891af29da3324653925b293a053c6e990151a2a40a46fa95472a46384c70a8e710eee38249c8800f22ce41e492454eda9da52746df95472a2232e480a91af1d5e40b4a628ca6a543551ca888dad27ea38e40ed94f521595576110809b2519535e8d7925b29ae53b27aac8d12a8e544480a91af1d5e54aca76949d197239ac6538dbf205934c66968d31059954ae8d78cc92a563d52814ce35205235746b094112136410c43f5029a052557471c8dad27ea3b64aa394e125423fe468994451dd630049d293a31e363c640a394c3208540a66e39028a9ab0eb47595029aaba332471c8dad27ea3b64aa394e125423fe46898dbf1e7e46bca718ca724b643cca228e6f180240a4a4e8cb729aa551c950951129c2557471c8dad27ea3b646df94e3288a23448d78cc9194e496c81495191f6e38547088ccf293a32dca838ead20162314498907b0fca4b94a7a95231fa253c474f924d215a164c6fc8e65229a523c9d954d5a74a4e8ca6a8f17028e05649488d73208540a671c8dad27ea3b64a228c012a8e557466794a125425444a708ff91a26548c7578db107a640a471c954729ea36b49fa8ed9254254447fc94e12a463f44a78924f215940a66ec93a527464ad481481470e223f54821555d9c7236b49fa8ed925423fe4879944529ea3004aae8e6f1b8e54a2aaecdc72aba3edc7578dbf1b265164a228c0111a246bc62f9365205a551c950951129c23fe468995231b5a4fd475e8ca721de528455194bf215a4e6c7e88df91cca3ccc9279073293a3d7ca628cc12a35558e70c8e1b249954466e99510aabb3abc6df8d9328b246bc62f9365205a371ca228c0111a24a847fc954729c2548c8d78dad27ea3af465390ef294252fc8568fd12aba493cab1949ca54338d49508d5d1ac2504484d904310fd4a8695094ad2a8e53847d48b7918022344a568e391b5a4fd476c8dbf2a8e53848d78eaf26f240548028ccf1992532c5f094a11e463c6477e94f51dd6371c85693a5274e538c65394d91a0a343468c925b1cc641cca9790431f06280c6bf92f32382147caa552a19c7236b49fa94451db1464e65f8d13274a4e8c78d8f19028e464c94091171aa24a82a97d52f2a3140169bc8dbf235e317c6d693f51d5e38e4816936529ea42b46e39015295a551ca9191af194e40147db8b2b0d6e52746d894c929f14016aa394e11c7236b49fa8ed9295a3bac80a8b792a464014a4e8db1101e53246e994f69ff736c4a6454f79b62551c70b8e111ce20d6c8e091e51f82)) (q (ReplayFast.packedGroup 6 0x39b47008e391b5a4fd476c9523235e317c7578e2f1c4e33446648cd306b6036c66e93671efe47948ef8fd11f821fa48218f5525e635e40c78af91f3a468c9aa82a10eea0c9c5f5906722e641cca928a031bde3b749c28f7104a6425c87b51739a22533e3ea91889a5f3f147df869b1ba64aa47fb8e171c22480c83a8e7b270133fe79c8d1d0a524e82aa2cf752a893e2e68b8dad1c5e389c8e591c9116e4d54a7c906709ce058caa54cdd973a337283cd5471b7e538c8798e6f1c7253d475e94a114de06948148e6d1c0236b49fa8ed92a4646bc7578e151c2241e46d883d321de42b46a68f8b001e222c227910522b64c84993933125ca17bc91f8ed1201e031c67f8fd11062143c8c894dd29b234bcaa58825299d33fe1e990b51b62551c75e94a129c640a47008e0f2a4646bc7578e2f1c123834741905b11f63e8c67f83e91406552c83985291a3a4eda67fd4d9284a01749568f5f20e63474a854f8b9c72551ca7194f51b5a4fd48568e6d1d7a528453790291c023b64a918f8b1fa220c4287861f29ba38248b18f7d299d3e2eaa394a1205239b47008e391b5a4fd476c9523272246643178f691efa3e047c5907329ba347406991c90e96217c8215079aa8e36fca7190f31cde38e4a7a8ebd29423abc8d78a6f205239b47008dad27ea3b6480a8e9f215a353468b9079291e33fc00791052146459c2f78e7b1d0651248b990291cda3804a7195471d7a528487990151c7253d46d693f5215a3b64537948f19fe222ca9191050bde3a0c73d844f25ca31ec77692a91fee003c8b38d17034a384c70a923526fe482c92689d307f60eecaa593b329ba2f2406392491f92415a8b9d4d922e640b46538cd31e2e415c7e38fd529b6552ca9490729a5f3cf423082a91792143490e8f2323c5542e79c939ea84b482ca12924ca99f533c83954eb9a3a034c9d0519187d2280caa58dc520e543be73683d3216a36c4aa38ebd2942538c15490291c0238e46d693f51db2383ca9191af1d5e38547088d8718463994a6490ef001e31ec2279105229e456c990904926464cbc7768fdb25ca17bc874915f247e403c8c892571d661a34517920329d64ccc65690731eca3db47b7902d194e542c1e98db11c5e389c6978feb19ae483c9088dcd10ba4ecaa85d4d91ea2542c41d908106da5372877d5232052308c7008e09272154a641291109fab36b47178e2702c6503a78bce131c2a3f2445b94f9018e49228b9d5232ac6345c6a68a6f2a8e32b4a5894e924063f04821920b09a645cc45891cb083e537291ad0291efe39b471c8dad27ea3b64aa39523051a44ec7ad91f7246a5374501954b2a5641caa47cd171b5a38bc7138fd11062143c30f91c929ba453655c940e99ff40a4a918dad1c5e389c8cc8f271efa41cc771935520cd41e680a8d171b5a38bc7138109054e552ca7c88b71cf2503a74fd0152a8e538c8798ebd294206947368e391b5a4fd476c90292a4646bc757895918465264007888b18f6113c88291671dda3f6c97285ef2a063a7c8148c231cda256475791af034a38e46d693f51db2548c656907929b252c4a748fc12086482c9268d6b28493a7e8168ca719a2334cab18e7b1d063a7ca9189592052308c7418e7b255241e47dd937f21fa49341fd93b29d3f5364a6d90732a123df4aa58cdd1f7e261c286920329ba094c7ca91eca0f33fdc8148c2312b24054a71906f2a8e3af4a5095231efe5564839907924c609cc6e9871124063a0c1468f5b241e48449d9905900a6370a83cc7fd09ae385c7089181215e3a9c1468e1920e952667008e092721533e06994cea5e7036c472818f2399549650191550d3248eaa95cf3b123a4e82736cdc71c7236b49fa8ed9288a23448148e6d2a56551ca6b949d165637d47fc8d15177653e4a8888531f6e3f14a918dad27ea38e47098e151c2206946df8ebd2942549413994f50e2242b473287771c124bcc95094e2a5e7458c007932122ce2b349248cc11f324892a6bcdc729ad54ae6e3952aaa1b2e748f151459e0619bc7fecefb250952d63bb94f8a9db0ad474c552b9c7236b49fa8ed9235e3abca6b949d2a5638e46d693f51db25114a76954729ae527465c8e6d1c7236b49fa8ed9205246bc75788d11b7e3af4a7194a129ea37d4a5a94d7293a32e44688dad27ea3ff481495471d7a5284a7194d7293a23448a290731efa33246fa8eaf235e2de462f950d1fa2501478090430f323d548f2954b015e4bcc6099366aa1b399481495471d7a5284a7194d7293a23448a290731efa37d4a919199001e4124a868e6511a2535ca4e94991ba641e2a86d49f2a953ff67fe90aca96b329c81694b52a1a2f848568e9f1a3652c483992b519fe552c60992f2aa573fe468a8dbf2a5632dca22902d11a2518465355198c92123c88b4cff97c240a46fa8b7911a25274aa395231c26385467f8d031f3253e43bb840924920764882919929873f44a0295078f52470aa4fc1a10d4a3acaa63c7a923c93a7e8148f7d20e6346c8df54eda9ae527465c8e391b5a4fd476c90151b7e54aea6b949d235e3abca2288d12a5639aca234f898c92134c8e54f558f522cdc8f24e6d9b8e39b48798e6e9cdb38e46d693f51db25114736954729ae52747aa8fb7205236b49fa8e391c2a384446881a51f1253b47c494d7293a3d546d693f51c72) (q (ReplayFast.packedGroup 6 0x474a7f0c9b71ff7353c9eb552396d235442a485049cdb38d47368d5d1ac2504484d904310fd45ce1da927ea05336b47178e272acd534e67c81a5252209a49cf5191a7f641caa6dc269276d39b66e38e6c9b03280c9c250ef9a9e508283ccdad1c5e389caa3c7d5281d39b67368e391b5a4fd476c9547235e3abc7178e2720f23fe48778dbf1d7a538ca5090f3288a53d40d28a6f1b0242b4a6d954b232241cca6995472a2236c48148e012a4645caa69d4d329b145ce7bf83e922e53606aa395111b623fe48148e011c1e548c6c08e6512624c848008ffb082a3f82a69d56729a543be877954720f254447fc8e6d1c7236b49fa8ed91f6e203c42785f529f2552c879944529ea29bc85688b7234e476c81e50ef9cda551c83c95111b623fe48148e011c7236b49fa8ed92a4646bc7578e2f1c4e43bc6df8ebd29c65284879944529ea39bc0d28a6f1d3e551ca889029184636ca74fd0ad29b6552c74e94d9232241ccab394d2a323551ca888db120523804a918f7d104a45ce768915b1ff5536eaa38ebd2942538c81491af1d5e469ca6d8ffb1efa3dfc8398cff29b13fee00790291c02548c7049162a9b73fe468b95472a2236c48148e012a463854708915b2642459c91f8acd1e2e031c68794f91342415a877cdad1c5e38d47138fb707a6203c42785f51cde53e4aa5909b1d2e22dc7508d1714de39e48718ee0a0f339b471c8dad27ea3b6481495472a4646bc75790791f6e36fc75e94e3294243cca2294f521de39bc39f8a0b0a3e1adc856954b29f2542483994db2a8e41e487990ef1cde1adca7c8e3929ea36b49fa873f215a3edc8148e6d1c02548c7bf8ffb22ce540a7fdc00f1c12458aa6dd4d9296240b46538cd119a6536c7fd9014a1df38e46d693f51db236fca719445034a551ca7a90f31d7a528483c8fb7205239b47009523235e3abc87790ad121e2a9caa594f9296653648b9954720f238e4a7a8dad27ea43bc8568aa729f2243caa58fb7205239b47009523104a4644007915b1d3d46468148e6d1c023df4a918e0922c545ce8398dad1c5e389c68e95671fc552ce1f489d3226e15447ff8e9f818e48f2877ce391b5a4fd476c8dbf288a43bc74f5303aa324c0c8e551a79b5a38bc71394c382c6503a83cce391b5a4fd476c9445205239b47008e391b5a4fd476c95472a4646bc7578a6f20f236fc75e94e3294243cca7a94c3234e42b46a691db1b9240546d894b31cda551c71c8dad27ea3b6483c8eaf235e36fc75e94e321e653d48d390ad1b9240546d894a123b63534a618a6f16f240a4700952317c2532c8b994b123863c24a7c94d91f7e031c7bf919123ee3bc491f54b3a05a329ca59800f22b63b448c894d919ba453caa554b39cda551c71c8dad27ea3b6483c8eaf235e36fc75e94e321e653d48d390ad1b9240546d891db1a9a530ca508a6f16f240a47009523296639b48148e012a463dfc7049162a967536466e954b229e451c7df91c323ca1fa43cc9042a29f36b47178e27104a41cc68e9567239137266a68a6f1b5a38bc7138d171f12410c3f4941726aa3d2483351a7a98636fc83c8fc516f240a47368e011c7236b49fa8ed91c1e548c6c391a71b6239946e4800f1116453c8ad932120924c8c7fb92a922be52cc7e08e0d1cf64ccc9d48f5f29ca3efc86891c320863f447808eb329ba20ec89d8f509b9339b48d38db1298636fc83c8b792052380471c8dad27ea3b64aa39523235e3abc6e491a71cda36c4a61907916f240a4700952329923d547368fd11ba653da7aace0927213726653902d17c252c4a6c8ec91fa250148e18fbf0f5237228d3d4c32a8e36fc75e94a129c63abc8d7907916f2069473690292a4640548d390152986551c6df94e321e63af4a508eaf235e41e45bc8e6d2052317c6688cc919a63d54007915b2092428c8b3950329f20d6c88895471cda530c83c8dbf1d7a538c7aa800f22ce540ca7c8c7b1dda43548ad888b202a34bc9795111aa965424839911129b60fa49b35111a02a40a47009523226e3b4491e8fbf1bde0dac8f28fd124ad469e653902d199633345f094cb29623c6478194d905423dfc8d3800f1116428c88890291efe4054aa38ebd2942538ca918d2f23863f44aac90731a2207cc9cf5111aa9654241f4907322223f1ca9951a79c0238248b14f5599924054aa38b79205239b47008e391b5a4fd476c9523235e317c75794991fa2501478090430f3247947aa8fbf015e552c9b38f7f07d2458c89b85910aa23ffc91e54c39c72551c6df94f51d5e46bc83c8a6f16f225847368dad27ea3b64a61880f109e17d485694f92a96476c8b9902d194e0d6c8f291c10fd22d84821806b234e40f2a61ce392a8e36fca7194f521e63af475791af20f229bc5bc856b1cda36b49fa8ed91c5e389c80a94c31a9a476c7c554c3a15a1bf42b194f92a96530c007888b18f6456c86a8eed1a5e4bcc653902d17c232fc86890431aa21414103935520cd530eaa38e6d0ac6552c6df907916f240a47008e391b5a4fd476c9523235e3abca618cc916f240a47368e011c7236b49fa8ed92a8e548c8d78c5f1d5e1bf42b194f92a960d6c66e93671d923f44a639404a987329c8168be129625364a618ec8a34f218c8d35173a3b635345bc8be1299647047918971282e410a979d54721e652845bc89612052) (ReplayFast.packedGroup 6 0x37dc7938f332032424a6d6d2ad111546bea199032a31750cc8c5525b993a46046e98ebd1d4d53dea7b8dbf24b553dea7b8e6d1f4246bc6d693f51d5e38e4a4e9103292e43caa4ed4d72a2252746df8ebd29c65364a5090d921e653d49e48e391b5a4fd486c8ed9288a53d487994a12a2239b47d0858712f653847378df51efe47d4736858729c237d486c90f312f639bc71c8dad27ea3b64a2288d11ff23454a888fa11cca27bc61195332a723b24aa58cc1001e40dc8248389296a495a8fad0ad23ea39b42c394e11bea25ec7378ce519ce334c6688a6f11a23fe468a95111f42469c2069039206e0a84684948f20ae3b247e488b705f6003c88294f9236a459c2f78a230c06558c778917aa793329c8168ce111e2140473794e11bea3dfc9e48f7f1bea38e46d693f521b23b64a2281a51ff23454a888e6d1f4238547088e6513de308c8958ec9001e4c848248ead1d66495c2c08fc70eee53e44e095611c7236b49fa90d91db25114468953aaac3552c4e99561210241429e4d0ad23ea38e46d693f521b23b64a228a6f11a243cc7fc8d151c5e389c20691ad0c8e39e49aa9066aa770e248d651f5aa962bb48fa8551220a38248b151f593a638e46d693f521b23b64a2281a51ff234547368e131c5e3844713955123ea304c7e3907319f24e849db953b1e2a09a43db9355252233766a490669de312e474c553b834a23447fc8d1527f64edc6848917235953dea7b8dbf24b739b48d78eaf24b639b48d78c5f19921a44a9d525b994e496c81687a3293943864c390e0a9ef39b48d78eaf29ae5274a7b8ef129ae527465c8cdd1cda46bc6d693f51d5e3fb46c98e392792417c66e8ef129ae52749e48cb91b5a4fd471c90d929ea3b6485694451a46076c4689036a0bf329c85592b521b253d487990ad1a9a076c6df8ebd205a52846658ccd19be1404a708f7f20be552c4e98aed1efe38e46d693f521b23b64a228a6f11a2348c7368fa11c5e389c8d68df521f637247e8850f106247248a694dc9b933e644e98f7f1c7236b49fa90d91db2511453781a51cda3e847098e112332003c99390a3226e47d46098fc720e6415c7048e0d276e3f247d18724a9ef53dc7368e3512f639bc84d8e5f10fd53de65390d921e639bc4788dbf2059507e008941e9b67222c44e8f7f1c7236b49fa90d91db2511453790f31cda3e847648fd123923f1c8d390292a9641cc6099384a0bf38e46d693f521b23b64a228a6f11a2076c6918d4d21e632e47368fa11c2638548d391ad1cb6415c8e48f9905423f247e88ac329f237d4511905e9d1f3f448e453c99cda3e848d78dad27ea3abc7f68d931c7239944f793c913de39b47d091af1b5a4fd47578e3919aa33242c394a11d1e53847078c231c0643646df8ed929b2511476488d1001e113c88292e50bde38347418db32a6653dcaa553c9994e42ac95a90d91db251140d293c91d7a40b4a508ccb199a337c28094e11c1e308c7018ec9001e113c882904925ca17bc75992571f8e383473d8e831b66372471c8dad27ea436476c944511a232e417a91ad1cb60a8456194b49b93552cab0849920a341cc82894dca79339b47d093c89b6727bc732904924ae346c83987771ebe509425f93329de3440ca4b90f2a7933d649e44cdd9cda46bc7578cdd29ae52743d18691194e36fc816511192c2405457c91b505f6473266ed1af1d5e337480a911129ae527465c8ef11b5a4fd47578fed1b2638e46d9954b1b9244446d9954b202a535ca4e8d151de239b48d78eaf1bf243648799533194e34c46c98eaf1fda405468a8df92a6642ac71c8dad27ea436476c9445034a39b47d08e131c2255844e9952529c23dfc6119199001e428c8fa8fc709323af4a508e7b1d064bcc8394d319cde23c46df902c9b934364a7a8ed921e642b4a2281db11a2372480a8d15206d37268558dc91972076c71c8dad27ea436476c94450ad6353469894a114de43cc80a8d151cda3e847098e1113a65494a708df5291e3b2400790a32aa247d46098fc72321549673691af289e3aba7c5cd4f20cd54ce71c8dad27ea436476c9445034a43cc7368fa11c26384466a897b0b0e36fca508e6f29c2538cab08c2313a641cc764800f214647d473d8e831f8e1264979d05129b936ce80a94d7293a345465c8dad27ea38e417a8db32222535ca4e82f5202a345465c8ef11cda3e848d78dad27ea3abc71c8e131c2a37e486c8ed921e6511446894f7194e46b47cc89c129f21ddc92481d9220a4bcc7368eaf0a0236fc81652f3a9c23b246118dbf1cde23c48165111a206525c87954f799720bd481b4f55a1fe43464e091aca9cb3cec74a514f8d4a304ca534ef19de2525c87991029de3535ca4e901519723edc6d693f51c723bc4aa590d929ea3b648799445229e38e46d693f521b23b64a2288d1202a34547db807f29f227048d6514fa15a372471c8dad27ea436476c944511a2405468a8fb7187e53e44e091ac99bb36fca6c4dc99b9239ba778d0151a2a32e47db8dad27ea38e46d990151a2a32e47db8e6d235e36b49fa8eaf1c723bc480a8d1519723edc6d693f51c7238d481b88d11d42426ca0894451db13bc665390d921e63b64a2288d1235a2704a7c88cd1cde23c46df902c9b67436487994f51db242b4a228d4d234e234453790570c8e46b274fcb690d36)))) (q (q (ReplayFast.packedGroup 6 0x3a0c73d8e0b1d163834704925f24b63fe499693691c3a26640da8cb51c1237d47bf8fa119ca458c0078c7b21aa3bb47f5912120b22d247968fe915d6067c78392c9257a47c41148d5925853876a628e1d117e1d0c97e94e69c3b419492d8d8d1ba63a9c75d9035235e4224767948b265a4da40da8cb51ff205ac92f8df51efe383ca6288bf186a3ae497e9059212641a47af9433113a117c827900d21aa3fa4952900b254e4aa42a88be318f63c1c70e9163210e4e4c95e8fad23523694017864f23fe4abc0168a9d279d46a697290951ff22664a4581b51ba63a9c6c6901f22363ecc9c691a9240e557474c537384d24a429a1cd471ae60ed44298d2726864dca6e4cdf5281237746ef91bf1b92289c836940b089e421aa4fd49f215951462808c0111a232dc6668ff91a2a4ddca2850239d5636948fd555f903e10447359505a67649aa889cd97241d3a067508e8b21363b8281fccb71ff2345491291bf135a289ca974d7fa0920c1aa97cf031e16349495d92bf1a62461c731cd73275934168498feb0e864e9e22f9005a0da1c929bcc853177642b4a51911a9f533454a62946119821034872d0e526654dc68b190871f42502c5139460a07350246fa8d15196a40e481b9161215a3edc1c4940b2236421c611800f2092375a8a6d05b0e494cb60da8cb51bea3dfc7fc881f082239ac183853522464c84851932d2552113c58e818522c6421c9c98fa1298a30d46cd8fb3235248347848f5b257a4ea47d68ead0342471c6528da123fe1d4c4329334994b366c99893270e4a32941cb905aa353437456b87ef1e0e4ea48e392bd03423eb47564d9b82c20bc465255299b1a3aec86f9035285e46bc8448cb51d7a42649328ecf1ba63a9c7fc816b20ca3a1c7418e7b1c163a2c7068e0924be37d47bf8d152a5232d4753906524be40d46fa8f7f1c1e496c7fc8847117e30d497e8d791fd23d6ca19909320b24da440f84112ac20c1c29a912325e24c9c998844f163a061447f8c5b210e4e4c6cd8ea70392062474c91c72352446c178914c9b3748346cd8d950e4a4dc43bb8667238e4cd47ca8f61255d4dc688d938d23523a649028521266a416c7cb80a926e154a6912903720723e846748ce50712458c88d800f18f60bc486a93271d6e39ac9b48feb20b22d2479681a515d6067ca2292c91af247c47f48d591eb654a49ab8d99229a4422a94cdf51c123dfc8b18c7b1dda003c99390d50712446c1788cb51c1a3fe48fb8edd1b4641a439290591f4e067c1468d791fd13fae849874320d139ae40f95609f4f289c1c4840d26a2446c3bb942aa3534b549698ff902d60e2415a809b223a46a2a19cf5b206a50cc6fa8f7f1c1e3d7c3a18b03246a227422f904f201a4354836912325d22f8c63d8a1b290e421c9c98fa7255e3e5c7ca93fd238e0c042a987251b3a368490692ed03924f026bccf071a6144ae6df93649fab3fe468a925b1946437c815925f20de26747ea8e091b7e382c7438ebd24ba4264a459065225637749fc94091dd2513c81694451cbe329c600941302d62a8ca5f905f273653d47e893691e4e3ccc8498c131be63b1422f904f22460eb4758949f1f3a42b46bc94aca25736fc92e906524be41bc81a8ff91a2a3e6c75d8d8d285e520ca1991af0b0e2a8c8448ecf225632d40da90931f0637cc3a19235113a117c82792a71fee448c2a894871f4e417c1e68eb91cd63edc7f589d31dee3a14a944feb9be61d0c91a90d514364034554904f0aa22274954900b254a3e0c0da8e7b1b7e3a2c8f4912127523faaa56c24d20853faea94878f005a3ab48cf81611f6554a66f98743246a435450d904f000e154422f92e9224622747c18f5f036a3a1c7418e7b1c16381c7458ff927fa0e5c0f490eb2202309c9e793c124de4bb4212836b25d54026804940aa93f3994a4f501f82c20bc49754fd59946437c92f906f133a40d48158ff91a2a374c75d8d8d24b63f54651902b21be30dc65a8d8524be41bc7fc8d15287e520c832816b0b0e489487d88bf21264bfc7c18df30e86417c834901f290d3f567678ebd235e42647538e0d1c0e36fc743942f289e40b46ed94091dd2329ca228e5f02d623446009413244a5184a5f94f519823edc1c4840d1fa2446c8568e651bf2375c95686d6a49b37cc58187431d8948d65818ec4a12f114c93a519198264fda979cc371f6954967ad828d23ed34c622992bca29b1ddc392553b938254ea6e4d225237e3e645a0840d0e4a446c3bb90aca1f73fe468a912b166a0344912947f230601caa35c6c924494dde65b8ccb1ff23454468937728d6489282fcf2b24654dde7818f0b196e34947fc8d1511a249fc93a9225237e35bc229888f135a289c20693ad25224ddc23c556188223ac2840c8d11bc2376c7188ddd1b0a38a47d88df51efe383c92f903521264e0c82890811f6a450c7db8389081a446c6eb90aca1033ec48bd9081255e3c1cab050819f6245ec93a92af08a65582828cc2310623892ab0cfe90d1a0a347ca920b13de3892895ccb51e663fe468a939b079a4d3475c9468a2f73c247ad927508a63fa2778d2110756484a770d3510e464d547108ee0a91f0e5c97553dba7b64abaa5acd531ab24a529b5ce651d654976761925d26d640b49fc5539a73654ce450939ca3eb23b46fb8f8322ad4f2682c9368a93b) (q (ReplayFast.packedGroup 6 0x3aac7b68da31b4a4ab439291f91cce39249fe51a19cce1e3c8d055298d4e36948fc52b7a56e4acc65190df24be41bc4ce95291992336c85594d927f154a6a1c93f91b7e4d9a7eacff91b8e374c75d925b1faa333c6648ea72a523b7c9fc90df1fda4d849908e3b20ca333c84c8ef51dd2397ca0994f5288a30040d288d11d06382492f94091bc238c46ee8d851ba63a9c65b8ccb1ff2345475d850128d2417c810909326d23edc7c18df328a2522c6098ea326f2117c827940b22464ba42a883ad13a645e475880d7277e2a748fe834d1fd23c1493f831b2086051c9d18fd11466527a990d02b264237d47bf8e3b19924fe47f6936120ca333c84c8ef51dd2397ca0994f5288a06944688e831cf63824a048de11c6237746c28e29196e332c68a8f9b1f6237247d088f122c6502c007888b18f6113c88290d520924c8c9978eed1d6e3f6c97285ef21023e9482c952b22fa4da4a6e91791d620eec41880d723ee3bc47b893b323da288c6eb9230a643522c6fa8f7f1c7633249fc8fed26c2419466790991dea3ba472f941329ea51140d28e831c1250246f08e311bba38a465b8d251ff234549908fa111e2458ca05800f18f6113c8828aed13a643548248eb7262e4b942f79191284633e482c936922f23ac406b93bf10623bc49d98dd7215a4d5483385bd1a924dcc9db53219bea3dfc4688ddd1bbe36146679099196e33346658d251ff234548df92251f6e3e645a086c9135a446c7da8f0b1e0649d4948927f1f5a3f049a1940b13a62d44843800f220a4c8499385ef1d5a1c9443b9208aa53374c6678ea7196e33346648d251ff23454139871124c23aec6c6925b1c1238347458e0b1cf63a0c743943721be50bc8d7912721123b3c7858f032a523c0c785906524be374c6678ea7196e34947fc8d150a0243ec8498f831be61d0c5818feb113a117c85e900b20da448ca4384a320be065c1e685ed25923ae477d92bf244a46fc7d68fc11f322d0448b89ad1f6e3ab4392911b230e10d46b9926b1f3a303ca018ea51d3235645a69116aa5340ac7bf8df52a5237d47bf8d8d1d763334a1791af21123c0c8328ecf24be3a1c7418e7b1c163a2c7068e09199e42649328dd31d4e32dc6658ff91a2a3e9c46888bf186a4c2497e92bd1a6203047d6888f26ae3fa47ad943321264164a959369103e104473583070a6a448c9938ff7089e2c740c29163210e4e4c7d08e811fa24afc51380ed1f82444c7418e7b1f7e07240c491e51d3204948605113a41a485c6ca8f971f2a1c949fe8553238d3e9e6fa8f7f1e06419492f8e0b1c12333c84c8cb71ff23e9c0078c7b21aa3bb475b8feb1cd64da482c81a5033e4af4698888f1fd23d6c81f8fa111e23a04a92828d22253e9e6fa8f7f20ca497c7058e0d1c12333c84c8cb71ff234548b190871f4248948df8f991682245c4d68fb7144e10347d3911b26a250ac7328d052a5e067c82c93b726d23f1c7358d7f292154a6a4581b52a5206d46fa8f7f1e06419492f8e0b1c12333c84c8cb71f4223c48b1800f18f643548518eed1d6e3fac8908e6b1fd24da482c81a5033e4af47d682291d022bb44e99022aa5354a446888bf186a4bf495e92bf1f5a536c9ba8aed13a62d44843800f18f6428c7769022a6eb333c84c83b504523a02a6dd2b920ca497c7fc8d271fd2350c6a39433230e536c84955299b1a3aec66682730e224984a1b90df285e46bc76781b51bea3dfc8448f031e16419492f8e0b1c12333c84c8cb71a4a3fe468a9225237e3e645a089ad1f6e446ca3d955f26d254a400790d521463fac82c81a5033e4af495f91871f5a35cc6a3937523f6214c4e98e80aa533edc6fa8f7f1b1a3aec66682730e224984a1b90df285e46bc8448f031e163b3c92f8e871d0639ec7458e0d1c12333c84c8cb71a4a3fe468a9163210e4e4ca949059034a067c95e92bf230e35cc6a3937510a63a02a94c1b521263fac6828743113a117c82786670eee407c5f192b1238e00bc8264fd59ff2371c6e9925b2256328c7ea90df24be41bc4ce95291c764fe4a038ebd1c1236fc7418ee92892497481694451cbe4194653941329ea4cb40b581a511a241946e98d851d7a3a9ca0394091bb638c46ee8ddf1c52497c81a8df51efe383c68a8ebb1f6240e49b88fa902d623446e98d851d7a3a9ca038de11bb638c46ee925f206a37d47bf8e0f1a2a3aec81c8fb526e2003c4458c7b21aa3adc98b91791d62035c7ce8e99277e180ca2590931d464e0c51d88cf255d3ea67da800f220a4da4630800d21aa4cbc2f79059236a424c57c86032706446c74c8fa91f4225eca05905114460fec25c9210a65b522c0b581a511a2374c6c28ebd1d4e501ca0493f91bc238c46ee8e29206a37d47bf8d151d764cb40078c7b220a43548248eb7262e17bc8c8942320b24da48bc8eb101ae3e7474c93bf1f9e1fbc70e88d11c6238a468a8cb5206e4584a628fb728163e84418920b0d1a3fa4783927504524d548334e1d9f6a07cca2593b71036446c9aa863920ce16f485694051bad4cb6a0493f91bb637746ef8d85206a3dfc7078d1522c6421c9c98fa128165314a308853198232d48568fb51cca5014936900d2322508c79d9462aa53328c86f925f20de3f54a418dbf1d7a50fca94948b1b1a3aec86f9035285e46bc8448cb51d9e374c75390651d0e) (ReplayFast.packedGroup 6 0x2ce4921549d951219ac9ca54eda39a446a9cacf35272a4e6a945c1a527413f56139871124c2371c95b8fd5251653b486f8edf286d53b666790991992496c7fc8ef5194638247068e071c1639ec7418e8729da36146ee8ddb27f2502477494291fda511472f8df71b624d84a09906529ea52740d2925b1b6237dc66790992812376c7188ddd1b0a38a477a8ca31ba63a9c6668ccb1d763fe4688920902e60fa482c948b26d254ac9b98f7929ba508481552099ff234445378c01034a496c6d88df7199e4264a048ddb1c6238a465192092916375c8158f331d5234440d28ccf21323994856956727693aa69568c83293e500c7d094bb28155276a118f8314064e2444e900d255a005463d8e65280642b4a05949d1d0639ec8768d17288a300475482c91e364e8c739814720855276815831722c553b67438e071d1638347048ef51946497c6e98ccf1d4e33346648d251d76363492d8ff9224e50bc8329431235e37dc6d890891d9e3c2c65d88ed133653b46c68ebb199a50bc8d78ecf133623b48448cbb1e0636c46fb8cc91dea449c8328e871c16381c7458e0d1c12328c92f8ccf2132336c6658ff90bea375c8cd902b1126320c00a822d22b6344c891900d21663faca4e94691cd64da42518b4926423e843b2939b18020f342f6934d257e45fc7e3916b1fd20ed47d353219c1238347458e071d0e42cca348eed2552402c972900725c241b47418e7b1c164484990931b13a6309c5d38b1522ea4ea475688a31f66399c9228667226953b6a45911326d248c48158d131e5653b488993691ff2501c7d090baa80f3ccc7fc899b11da32ec7818f0b1b6237dc77a8ca31a4a48ec449801522463bb4a038f7926d24164575819f269a4af444792db1aa6356494b54079ff2344465d8f031c16382466790991cd64da482c81a5033e460c69892bd13ca3fa4447905f2a4a0b2474054ed9fd6424c682889d08be40347af874323ea3f2400a92ad1f42466c6878e6724663edc4279135032e0f3488d8e5125a64b5468592eb223a26b460794ed23494a2e6e392b71faa374c75d8d8d24b63fe48958ca321be40d492f906f133a4a2c7148d851bbe37747188ddb1bc238ec9fc940728123b3c75e8ea71d2237dc6d88e091c0e36fc73d8e831dd2512492e902d288a397c8328ca7034a504ca7a953502e60fa4501948b28463444a95905926e653749b4902b1f0e5082a9ace3b1ba6501c7748e5f282653d4a228a6f034a4fe465190df24be41bc4ce94491d0639ec7038e0924b636c46fb8ebd2812376c7188ddf1c523fe4a9a8e3b1ba6501c72f941329ea511460093f921be497c837899d2892381c7048db12812376c6ee8ddf0bea375c8158d131546402468894451802381c6d88aa31e664e6c9ce8fa1293e320c9568e651de242b2804cea3284622747c19149255a3e843b28e6520124e8aa9ad48b24123a8c44e900d255a00546878e65215a345ca01940b21da18f4a6191c8a517328c86f90351d76363492d928b1efe37d4704942f286246bc6d883171d9e458c476899b2a694a2e65190df24be41bc81a8dd31d76363492d8ff92056344c7048e0d1d16381c7439483287e50bc75e8cd115464194a1891af21323a9c6fb8db121123b3c476899b2516363475d9035235e3b3c4cd88ed1b6237dc84c90651ff22a8c6688e871c16381c7458e0d1c12344c92f85f52336224c641801520da448c776900d216652747f594691cd64da45a49059034a2bac8c192c913ca417c7d0835f19ca4c848f889d31ab252249a8528ba9164a2c4cd88ed1b6237dc7fc8aa31c0e38346898f33258e3d947bc9369169241640d28aeb033e460c96489e520be3e84672923b23e2320c7898d59255a52246878e6720ce223c3ea93e0a58f3ccc4cd88ed1b6237dc7fc8aa31d06382c7068e091a264b1c7d0939b079a4d34a3290591f464da49bc9486a58f3ccc4cd88ed24ca37dc7fc8aa31d0e382c7458e0d1c12344c91d8893002a41b48918eed1cd64da45a49059034a2bac0cf9183288a4b1c96489e520be0d7c6738ce523e23c446ac8ed929124d44a928fe91a6233f41248fc90e4a310c86d528ba12634147f58f5f1f061d0c8fa889d08be403485e8fa1255a448c00a8e67290e466c9fe8f2b2466213c72892ff223649ac06d8f9d181e4a2c04d8e98a97752ec9d25231862e48c491d51139ef210444cd88ed1b6237dc7418e0b1c1a38249bc8e6aa1773ccc6889059217648ca7d3d3511d0234cca445421a2c6003c4458c7b26663adc6878e651d6242b451d8529255e4edc9aa8f9503e6419c7f48fb5111e5082a01cdb107a61d9476852099b62374ca0394091bb6377c6518d112a5653747c3937320560c5c8b1800f22b64ccc768915f1a1e3edc1e990ad281643b46e253739a2238c47148f332a8e4e826ebcdb1062e527c918d15b1efe003c8b14ef1849a28cc82150819fae009c89f4e91a05e325464d8e90a93f17d47685535aa6a003a9bcd55f060e456c99393312336405c392884f2043394482d5469a0da3d949568e6727fa310c1cb872525d63924a94516b95ae0d348b5531ba1663bb4954912126424c6c4e993a8a6373bb4859932122424c6c3f7900b1b4636942128725233e1e3c9e793fd24de199c6f59468a6373b747b891a127fa310c1cb931aa8d33ecc36a5321a3ee))) (q (ReplayFast.packedGroup 6 0x3e7ca14945d1a2a1a44a62946119824ab473290ad10a61034a058e9129154b1e6df93651946437c92f906f24ba419481a8e0b1c123f546e98ebb1b1a3fe4a41942f19a246bc8448ecf1e163bfc963942f24be41bca418dbf24ba419475e8ea7213240d47cf925b1ff237d496c8df5285e497c83794831b7e3af484c926524ba419475390351d0e382c7038e8b1c1a382492d8ff91a223ef479c8d111dfe32447538cb502d61a44a629209108e22fc61a807326d24b4496a92fd257a4d042088f75273e4e847d694212486478c17d8fc729163e746788a5b1f7e3ac474c8d29060e26d4a7694b69f7b462c6d8899b1f7a3e846748ce5025a39dc7b28f7526d241645a481a515d64c34a2292c90e423a946aa948926a20f4c91f8893190608b483692ad2006343c7338e6527224ac48338fd118861c949ab8fc92a1a442273bc99b1b623ce46fa8e0922c6003c810915b26d248fc82c8b4907a606945759351259252246ac91f09f7b266c79c8ff91a2237d477f8f0b24be41bca418dbf24ba41946518ebd2132382492d920926d210447ba8d71291640848438fbd1a0e39dc2938b3912324bf473f93a10faa4b6a73bcf391dfe33447058e0d1c12490c8f18f9d19da33c45ce8eb126a20c1c99387251f9239dc79c8eff1e16328c73f93df258252240d28e729f7b3dd479c8ff91a223bfc7de82a916721d3448c930b25fa3bec69880c12742223c54d8251257637d4704908727263f4474092c3238635749d74fbd9eea3ce46fa8eff1c163834704924323c63e746768cf1173a3ac41839123264e113c39290871f924d447de8eff2842223c0d28e809f7b4af473b52d9a1263df4969936925b23e84348918b1b620b148ab52d9933219ac7978f9f25a63df43a18f5f1bea3bfc7438e831cf6371c7038e8b1c1a38249b982a90a4e1d349a092c925b23ae4a93918b1b62266c162901922ae227422f904f201a42f40fa92ad25ba41b49738be3002a31ec7338e650e4a466c9c992b1238e199c9358fcf223644cc06d8fbd251e0d6c4729351275652246ac9070a58f40ac79f8f351a262a248698aa3293a0f342f6939526d24d3475c8e7f1f3a549c9ef918b25824b1c7bb8e7321254b1e6fb84111d620c1c86a90191ce6424a915cf7d1bba42647d081f5218e502c05792b929b9349e91f93831fd2031c828868d28494c06a03948aa5733efc5ce813729163fa488ec34d0bea2094a52552f9a2a32d40b586912449549e68a8cb52a4d4b4e7be87431ebe37d47438e0b1b8e36fc7038e8b1c1a38249698f7d0e8637d47058e0902a254bc55452d3a5a63df43a18df51c163824007952f18f54b4e8f58db11336406444e845f255a41b48918e670e4a45e472792b0a3d747ac8b1552fa1aa3adc9fb8d972ac154362de91ba9cff354c6ac92c0a04310444cd8db11d06382c7068e09001e31ec8ad932726623adc392956122f2365c727919b202e213c82d526b92a6203c427902124d539de0cf8879274233fc2ca8863285647343bb911a9ae33dd4208899b1b6237d47438e831c163a2c7068e090bea1c6c8cd8893002a08b4836912325d2400c392956122f24e4c55f8e4f277e4c74577904ca8df32445c98f351dfa3324a3792431706261c5ce8cc31ae2235aab2cdb10bea2094ab2919a9bc73fe46898f35272a490c0688b3925fa4e7a933cf2f089a490a7a9cddd1b0a43549918f5327ed501e7be9406a0133bf47fc8d1317263cd465d8f0b1a4a417c1e685ed13ca3bec804888f2585514e7fc8d11033e17b4a294d7199763c2c6658d2525764afc9d68d5d1ae23ece9ef92c09cbb36c46fb85f50e36466c4498c8320da4b84973948f203e402c72e8fb324ce378c7338e650e4a4ac473e905aa4cf32ec56686d51f5a3f047fe548f9886523a7eccea10c82131c84d8fd924ce39dc73f8d612185398e45f953525fe417a754c7431be63fe468a87a319763c2c77e8d25199e3aa44e089ad28da398c65d8efd186a01cca86952e9cc746fc81f8a271232478c24b898724f23bec98284791cc64a12754cea90e8637cc7fc8d150f4632ec7858efd199a34946679225108e22fc61a807325a64b5495f92bd2682447492191e31706402495c80ed01be2e7413b9117260251b2754c7431be63fe468a87a31976324477e8cc9199e54d491289c128da40fc48c88d71d5154369a0950ca603063c8d152b99e164024534934725764ae498093ad1ae235bc792879d1a4e223c9a54d279a4e48ac6a191f2a0a7190482950099aa6356479252cf9ff234543d18cbb1e163bf46928f39259e41640cf92fd25724afc95e88bf1672489481f91e3135a29a48049186a59f3ce47fc8d150f4632ec6488efd199254d49128917273e2bac97e92cf16723aa2804cd471a4d54d677e8cc9108e01cc96793411d51518e6888f3928c54f2e797844d2795501ea0393f69d23421c00790d5252f4e24a03c3a72705491673292aca75317d48bacf7d104a452298dcde11bba36141738f752a8a31ec9878eb7278f45e475880d7278d3bde2668ef6a2d70b147be9156a64331e4801954526d151a673291c69ce74e846a092c29d53478c9218b83198551b6a45947b0c1a51b49fb54219e724e8454d9150a9db3edc31c94eca6e73cbc3359242a7db05ac55193eca443481453a9220a4133ce482c866b25fa) (q (ReplayFast.packedGroup 6 0x333c84c8cbb1c5238c477e92751fde3fe46888f3929a6351ca074fefa1263eb48328a6f055237746d88df71ff23df47f795651f42028c8b193a92816003c227910529160f4c8ad90d5265e4b942f784531a4d55967be82a91bba37dc66790991dfa49fc8f18fc128e25594a455301992e437c92f91591faa4d946668ccf1b8e36fc7048f9f1d76363492d943f285e41948d78ecf260245646c68ebb26ca333464b90df285e46bc767899b287e419492f8cbb1e16496c6d88df7199e42649328dd31d4e3f5477e8d251d0e381c7458e0d1c123fe485e8f651ece3da47938f7d1eea424c9b48d1120b206940cf92fd261a511473f92bd16721c84a449357242e3e840518fa707a648fc641822d255a400c6878e671cca4e448c3906722123f441c98d432375485e77e8cbb257a3eb44cd925b1b6237dc6679099257e490c8f18fc11f3a3efc5348fe9242e2ad49998e67266a419c621888f1cba522a85ed1591b1a3aec9b28ccd192e437ca1791af1d9e266ca1f906524be32ec785925b1b6237dc66790991faa3bf46928e831c0e38347048f9f217a45646c68ebb26ca333464b90df285e46bc767899b19763c2c92d8db11bee333c84c8fd51dfa34947438e071c1a38247fc8d111e7242e479c8ff91a2250fc8328df71c12496c15481a524ea4e8482c93691ae24084a45916315364aea85cd44521723e8c6218d99273e067c97e8e7f16723b9c7b08e6726664ab40078c8322c6421c8cd8fa11f4e17d496791e2a17345646c68ebb26ca333464b90df285e46bc767899b24b636c46fb8ccf213238247ea90b91f42028c8b1800f22b648fc1e98fa6a1733f5479c8ff922b2363475d9365199a325c86f942f235e3b3c4cd943f20ca32ec785925b1b6237dc66790991dfa349470490b91e7232ec7858c971bee333c84c8efd1a4a382492d8d712042522c8438fa7173a478c59c874d12323bec73f888f260d42e69b49059033e4bf495f8e7f257a2ce47e094891f5a490c8f18f9d1cba522c4478b9d20ce3e9c73390b907a6228a85ed0931ebe0b14963874325a640648ab948b26d2227422f900d217a3e8479792ad20da4b9c00a8e670e4a466c9358f9d24860aa43a689191df639fc447948920cd4c0681593011ff2344c5c98f35133632ec7858efd1a4a333c92d90bb28a6378c9b48e7f1f3a1044a8a8e5d167251bca455301a1260b14963948b26023ddc8049368a8ab42248d78fed286e4d846ee8edf2812230483290df24be3bd477494451cbe0aa40d28c0114de504ca3194f5212651546ee8db11bee333c84c8efd1f3e3fbc7be94151f42028c98d93a928164da4a45844d243e51c44c3868d1fd150567be8fef213250246ed8ddd1b6237dc92192671f3a4da4a0a8eb11a2e43941835455a0563cd45c98d13219248cc9d2924320864da47ce8027049a3ddc75894dd28aa42b26cbd02b1e6a2e4c68990c9274a49fc6b790429fdf3df484c94091e5e3cf49b494dd282a3fbc68b90aca8e33efc5ce850d281653741e981f5210e20c488285ef241555967be8df70bea501cab2889d018e4a948059470a82b3df484c94091bb637746d88df71f3e4c6c0fa922b28163e74758830722464354999844f2706501c6878e6527263f1ca4590ad1fa25052980c2c5133636c46fb901922ae403400a8aa923360f4c92052cf973a522a95dcfa123c545669b28ccd19963f5475d8d8d1ff245646e99365199e3a9c84c8cc91d0e371c6df8e091faa3e7c7fc8c971976437c92f8ef5257636146ee93f91dd250a47f694451cbe1e8c68a92cf26c22344600941321264894a7a8df3166a55a48158f7d28ba37248069300a577325c86f936519763c2c6488dd3199e3a9c7ea8efd199a349475d8d8d1ff250bc8d7918b1d9e1e8c68a92bb24be50fc666942f23164b3c84987431be6419464b8dc71b7e38247cf925b1efa4b4c9b48f2f28ba40349fb8d971b2a3aa295dd02b1e6a398c91291bf166a26b4ab483cd0bda279477d8d0b25764afc81f9341268635cc9d65159986e42248d794371dbe230486f8ef528523ba468a86c9288a23448ac543784e61c44930942f286e437aa2ecaa918f647aa9d6d1e314d24eb2963cf5f0bea36c46fb8e871c0e3a2c7068d8513361d0c8cd8c83002a4ab48068e67208a07a495853659b7e4d9465190df24be41bc4ce925d20ca374c6e38ebd1d4e426481a8e871d0639ec7058e071c1a38247ea8f9f1d76363492d8ff9258e38a46c28ddd1c62376c9fc8ee91d9e40b4a2494451cbe329c46882a9034a20446008b792826434ca7a902b1bea51746fa93f91c62377471490991dfe54bc8178db11e2637d484c940927f238c46ee8e291f3e3dd498d8fa103ea502c88e8f9f1a223ce49d091e31da63f1cab38fbf015e3fa485694dd1f2a399440783f920954476a11911d1e7a53747f790ad21da4ae48638f9d19e23ac48f283070c7a4354980511d9f3e478c7698fbf173a02bc7f4948b223a5372789d3691e5e41649b9915128463e840968f7d22c64ea4a05800f089e4414a4583d322b6435499792e50bde261c693545d9f6a0e840ff946328463df4a2e8db124564c6c8b193a926d2003ca458f2f133231849e590d5266646d47898f112706343c8a88fc726aa2cf49eb9066a8bb3df47439099282653d4a048ddb1bba36147038e0d1c12) (ReplayFast.packedGroup 6 0x5ac68a8e7b0c823e845a88fa7251a483417a8fbf039206248e98e990afa4c1c98489b721814cb6a928edd1f4e25ec9465131a056514c55191311cee424c42388bf186a01cc7c18b0325fe35549f6905f27463fa49ab8f1926d2554c7ad9349103e44243378dff21ba35fa9bad37505ea19bc99690931f061d0c6f9923508be40348368c7b05a63e646ce90391be61d0c91a90d5143640345548b031f063e7c65e8d55257a3fa47849433241a3b7414691e8a07330d474891b11a3e3e849b853759ba63a9c84c93652916363475d91af2112325c86f925f287e3a2c73d90b120ca3a1c6df8e0d1c1241bc7cf8cbd1d9e4dd46c68ebb235e422464b90df24be50fc7458e7b216241947438e0b1c1a38247cf8cbd1d9e3dfc6fa90391bea3dfc0da8e0d1c122cac0a78fa722362d444e9908705e2003c63d93271dda0b4c6d18eaaa0734cb48498feb0e8650cc99a845f1fd2003c8368d5522c60b4c61a9038a6eb40aca298d1f26ea424c7c187431be64cd491a830708be521c8368f2b04b60b4c9cd8f9928ee0f329b8d16320554dd668f8f3f202a32f47858c931e664dd499692250d2a33cca86939aa0733e847cc91b0a65b32f468d903726eb346c65e8f0b192e324c45f8c3526ea211c64b847125b54dd695e8f1d27ca4c1c6a79304a9b715448fc90eb204700b49395335a1aa44f481d802d266935fe90693fd9ebe286c0e790d5255e4e247cb8a2b27f943063f4935e99fb325ca6792da99cf35540cf9058a6f339ac9b453e1a2c64c760078c7b21aa44f481d802d26394f6e4e981b51efe47dc50d81cf0806428c9538ff7200647ec77b9163271e1e3c6f2883127b54eae7d888bf186a4bf46aa8fe921ba4ebe7ad834d1d014a367ce8c0f103e3a649b4857d13324a32740c1b51f3e41649b4881f241a286c20190a32676521c7d18da7276e3f1c8ff4d319be61d0c91a904f0aa2117c44e8639203e00bc742530b9be64e22a67c66f197a353ca67550d832e0f349f18d0a9aab32f40088f072579434668a814f21a1336664a8c9320b22bac97e8cd9117e549a752d13d20fd39de2c39526a7db345455194b78b0e4e6a898cf331a2a2a8c2c3939b2262549aa76cebb1b1a4d946498c97197a437c92f943920de3bfc66a9437235e462c76794ed192e437ca1c8c93286e462c6c68ebb235e3b3c66a8eff24be41bc9b28cbd287e4194a5b8c9721be50e464994372316363475d91af1d9e3bfc92f906f26ca32f479c8dbf1c12382ca41952f0d224fb4039920920564d049b48df524863dd47ce945d1d6e5582a5bd0931be638246df94832a5e4fb461a902b257a3df4337945d29164034a2a54eda02a33b4a1f90652126520c34892d320563cfc68f8d2924f24d2497f8073229633cc9124d29a02a32f47858c9306c634ac45f93e526094b4e6df8e091be61d0c77f9365197a3df4969945d26d240349b992970e9a522c962c66f1df533b692f906f2906346c79c90151dfe32f43488ced0d22346c79c8eff1922211c45f8073258a4bf49a08d29273d33b69128d7319da3bec3a692429a534dcc9cb54219a2a46fc9128449122e4a4c8c1939e99ab497c8378cd529054b461b192bca5b3234465f92d89f7b23447818cbf0f46345493a92d9a4fe295c8df4e9199720bd481b51e59aa24a42829cf7920a544e67bf913899e34894679939aa5733efc3f7910d1e8e5372769c0272971414e40f8edc9fb33f646ae9052a23b3a2c72f93ac9e273bfc65e87a324ea25fc93f4d739a3634aa9d6c87f213540fe7be903aa6cb4d9493192cf2301441e68b911f14de43b431e9106a8c3289c75491bf28c232dca2352bb9f062d4495d9198a977447c6008ea9297544a689492569d5325ec4789446a81f0e64a0750e59c1243d2a0acd15223e29bc42990ed220f472481e8d4b1a92134c88355159e5a545266ed1ad080a489287ac9d3210e407487a53fb9a22559c9fd935519b940267329405255a1b5c759546f83e6551c9db5129a2524e4aa8acb4922fd378e164835f2901514e2c38501290141563bb9054a4d739948acc553233942c66ae8d6121624562a9dcd152a753d5668a8fb70c723d528acd2651a66436c84e9158a59f374c75e8ea6a7a34f4495753c7a5ba448c9e352bb9c623774714800f220a435499785ef27064144ab15021825a028ca2350b9994e2e4c8164e5d930e4b7a7a9cddd21aa501c7a95217a3c62e0c92150bd9e724e849aa8d4320cd349e63d8eed1d6e483c7b18e6aa75334cc7705533894654cc9195565903e407aa69cdb924294d767df918109ae105c34d935d215e303c7ad920ca067422c38851afa35e327c8194fef9a224e826cbcd112a554c069568e67256145ae6fb916aa8ab1d0ca0351599c42419a92dcff91a2635ee4688c011af53a163068e8521d64ff2984ca27237e477c98480c0a947528c87f4fd59f6e288c7aa536584e61c44930936518be2674837925f21be3b7c77752c7a4be3aec6c6943f285e424c8d7918b258e3b3a9b2cdd326ca333c75390991faa3bf46668cc919963a1c7418e7b1c16371c7038e0d1c123aec6c6925b1ff24564a2a91591ba64d946678ea721323f5477e8e871d0639ec7058dc71c0e3a2c7068e091b1a496c7fc8c971976437c77a93011dd2511472f8c01282653d46cb925f19924fe47f693611a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b5e84982c51efa4b5c7be90991d1639ec858943f20ca3a1c7058e091dfe4d9465e8c97266a0c1c00790871f4e4b2c9b493730e9a3bec2388d38a5af522c33792bd12324dcc9b481df27ee117c806912318f64b2c8438fa6a72b40ac79f8f351a26434c55183cd293a4e5477d93691cfe3e743379093291637f47bb81df266a0c1c75852cb83be3ac48bc8f9d157e3f3474c8c470afa431c293891925964b5c6aa8ef9212150c6a45866f19fa49daa76cf751e723bfc38d899b08225412961ce8b1cf642c477f8cbd192e1d3448c8efb08e24b0aa82d243242e3e7474c8eb1136a54127d9d0a323f139fe77f8f0b192e32541e685ed269a39fc7398fb2a03b4074a769263259e4602a76d4ed1992449c8328c97199e426466d93651b1a3aec6e990df1d4e38247068e8b1c1639ec74394372862497c85891af20de3b3c83094ed1992325c86f925f20de42ac6c68ebb286e46bc7678ccf21323a2c73d90b1291250c4a228e871c12449c781926526ca32fc66d8d15251a424c77282f50cde4af49a48c3518361784a9d91bf213e3e843d1945319c64acc81586151f062c0c6fd91631a9a353c9ab800f20ce442486a842327093b9664b90df24be53b46649127286e50c494690931a2a363475d91af1d9e3a1c73d8e0b1d1638347048ccf1ba63a9c832909926ca32fca45860d1dca3e7c7c18e631b1a3aeca1b91af1d9e325c86f925f20de3a1c7458e09199e426466d945311e240ac7d38dfb263a421a731c7431be641a499a904f060e521c7318f9f1b1a3aec8d78ecf192e437c45f8c3525fe355482f8fe9286640aa731d0d1237e51ec7db8b2b29b6274c7d34ee59a2a3c0c64b8c9119923b9465f8cdb256e1e8c3a18df32a6a40ac79a8e63237e489459a9569079a17b477d8a57257d418680a9061192e437c92f8cc9202a41bc8558d8d1d7650dc8d78ecf1c1a38247818ccf21324d9465f8cdb1a363ff47d087a328a623c4959902b1f4e3dfc6fa9163001e31ec9938eed1d024eaca45866f19fa49da830d0930e8637cc8308f8320d2117c806906d18f60b4c7cc82f12236053c97e8fa128a64dc297ecf9f1b1a3aec8d78ecf192e437c65f8ffd2362347c61a902b1aaa50cc7f450619be61d0c80a8e0d1c12325c6648ee5199e42649b28cbf19b64adc3d18ffd1a3e40ac7be953528ba522c806914527122f846ca8fa705a64184843501da03a498c9679180a03b363475d9089286e46baab1cc2313de558c80e8ec8a75706d44e98eaa9d03368c6ce82d2aa6b3df4a039307a01a51727fecf03197e3ff48df8c35257a25fc95f528d9a2a333c84c8e8b1cf642c47818c9726ca32fc946866f299e4c1c93c528d9992325c86f925f20de42ac9b2928d256634546c68ebb286e46bc76794891c1638246678dd31d4e449c8328f03197e522c0da95351992325c86f925f20de42ac94692b31a2a363475d9437235e3b3ca44912720ca3c0c65f8e81117e4eac97e8f7927913a06868911b28f618e47408d8d1d7650dc8d78ecf036a325c86f925f20de382c7038ccf213232fc66d8fad002211c463a8fe921ba419c8df8f5b1f2e47ec7b094530aa240ac7bf92fa9d034af49a4819f0bc2416484f93691ef2207c7408cbf1e064d2460d81b5288a3a1c7458e09199e426493293db1656076c7fe8fa71f42274c7559357080644248018e0322c54f6ea4494451d0e39ec7058e071d163824667909924ca32fc8df8fa111e2338c7d3861513a64f6c9ab8d4d1a9e3dc48849067147245a2740d02b0a023ff48df5535aa6a3c0c65f88bf186a4bf46aa92bd20b23fa486e8fad26d23d6c7bc8e80aa6b434488d947b05e245b495e819f20b24da4a10cf792abd45b668a8f0b192e333c84c8cbf19b634947d6801108e23fa486e90671ec23e5c8b6902b0a023ccc91289ad284145b67ad8e7b1c16381c7048f7f1bea3dcc8b68c7b07ce421c9c0528d9a2a3c0c7858cbf1a4a1e8c79c928d1e72324445f953525fa4162946d225122e26b49cf94211d734af40cf4ffd9e0632fc11d8c751ff953b6a769263259e46026bccd1b197a3c2c64b8c93108e22fc61a93e319ce4af478e8d792609339e64b847125b535e66a79306a59b11c496d53b1a02a32f46489225237e053c63a93b1259a49da898c41b0d3e445a9bad0150d223cfc68f9037244a1a54679950d229553b69b28d8d1d76374ca1b91af21123b3c6498c97197a53b48c590df24be335483790991d4e38247068e8b1b7e382c73d8e87287e520c83290b126ea34546c68ebb286e46bc8448c9721be335484c8e8b1cf642c4a1f906524be41bca4194451d0e382c6df8e0724ca374c7539365197a325476791311b1a3aec8d79089192e437c92f906f290605ac68a8cd521323a2c73d90b1287e41947438e0b1c0e374c7539365197a32547678f7f1af23dfc6c68ebb235e4224a1f9065192e437c92f8e0b1c12374c66a8ea71d9e4d947d881b51bea339c7bf925f20de520c0b5943f20ca3a1c73d8e0b1d1638347048cd51d4e42647cf8fa116a2549c7d38c351d7235549468fe921ba3d6ca19920d2126100c66c933b26f1339e8b1800f18f643547768eb71fd644847358fe919ce4da26bcd48b0cde3a4442388bf186a01cc75c8d79257a4d147f48f0919fa424c5818dfb27fa4cb47438e8b213249949ab93631efe) (ReplayFast.packedGroup 6 0x3a1c932935726c650fca228c9721be497c80e93651f420c5c3b2902b1f4e344c72394bf032e0f349a78d7f1bfa381484992b3221135fe64b831720563e84a5f8aa31a2642649328e8b26ae50fc7438e0b1c0e38347048d8d1d7646bc76788ed1ba63a9c86f925f192a4d946bf8aa31a263e848328f9f1ba63a9c92f8fb71012157480d948b251a424c6828feb1ebe3e0c3a18fc9113a117c95691231a1e2e64a43910920be262c8974d7f9afe325c18b902b1546344c3b28fa1287e419474588ed1f3e437c92f8d8d2a2e3e84a1f8e871cf6382c7038e8b1c1a23b492f8db11dca424c7af8f83212222748279061255a1fbc56b813f1cce4f42a8bc99b2a2e266c5518d131f423a1c76c8e0b1c0e3a2c70488ed21324994799939b032e0f34898934d25c237a4a3c953f1db23de41bc8c4f26d254547e391f913b2523c86d553faabe54fc9b480152a2a3f1c988553fa132499476c9479079a4d3c9a6899b1f424d5c476955f26d254547e393112a7e19941798acf198e411c92491091f92427aa9fd11b0d6e54fc9258a1b1f7e3eca970c3cd269a266c3b28fa11d0e382c7038e8b1c1a3824476919b1126320c00a912325c2401c9728eed2166331c8d98f651ef20de462792ad26d2523ca8a8ee71f8e39148fe5517a1263fac7c187431a72227422f904f21aa4a94891900725ca154450d8cc7290e545c82f953f2262065a6bfd48b0a3e4a348498f8324963efc20b869b1d323fa46078f5b1afd4e8e731902b1a262a8c9d18d13287e419484c92651d164d5c7438e7b1c1a38244768dd31d4e497c9af909924ca4d5c9b18ed91bee3ccc5518d13213232f46aa8f7926d22d24a94948b0cde4a3482c8ce515d6067c964954f25794d7e8498dfd1f064c34a45866f23724b5c00a900d1fd54e8e7d38de31c8e4e8c9af925f20de36fc84c8fa71bc62a8c6898e7b1d1642c4743926526ae4d8c72393a3079a4d3c9a68197288a50fc8328e0b1c1223b4753928d2916406c9ec91091c0a4b5c449912329094d7e8498dfd1f064d7c6fe8e8720363904848535fa916147c9258fbf082e1a6c74c8fe9181e3d6c9fe8eaaa7b3325c95951b9a1263e0c6fe88ed1f6e0a9c4ac911b2212266c7f58d05116e353422f90d525ce286c82d95251c423fa483381631cf23d348dc80a4a61b37f484881091c83403400a92d6aa533e1c476810913a64b5c00a8eed21664eac6d2952923f63f1c7d68e4122fe419c9868d4f27b23d147a4935e9aab3ccc689909924ca35544768f9f0212274c96b8893002a448c77690b32a4a4eac7f48da31b4a0044a4391f923f62d247e38e4122fe419c9868d4f1e9a4f626aad48b299e419c71090da9cc7522484c92651d164d5ca228e871c1a38246e98ea71efe38048b1800f18f6456c86a8eed1cc623b496b8fb71ba63a9c0849525054e2564a458fe9223644247f588b71a9a345c2948d55172a415a731cfa71fd63b6484c926526ae34447318e0111da3dfc8b1800f22b64b5c7db8c7b1dda4c9c65e8dd70ac6139c890910922363fa44cd8d4d1fbe00442eb850507e24c0c2614e63a916533c8338e2121b54ace6a6873f239216f496d4e4788361a7c8615311a62242cc8fc919f1c8e04fc7b94e478562391c7c6509f9a9a4b5639f91caaa7f4bfc3dd953ea8f30e5c86d51b3a5fe1eec1e6934d1cd64da4a8a8fc72a2e54fea9f91b30bae3d6c7f455179f62446ca3d92472a2e47e28d9c1970d6e46cc9258f9d28f13b966d88aa31a2650fc8328e0b1c1223b4799939b032e0f3497f9131269a1eec77292d51f320e0c88d86b706b647045b087e92346063c88b4ee5a336224c8919484aa7f1adca9f54859e66344c85d939f26d23e8c7bc9484a51b3ccc9cd8cfd032d406e7db8aa31a26158c27391092236353480d898b116e44baaa7cf1123e144be89791caa7c33df49f04d399d0e07a469c50619bfa413c80694db002a36848cd546d8cd647829e6c55d27994a3e7be8dfd29164cd4007939310aa0c1c3aa8fa11d4e4a3c6d8819b0aba331c3a1872528623be49b489990cd6478429391b3223651eca36924720c2536a947cf7d1f4237f49e6919b1bfa3df499a83071f3236746d08d9f07063ac4a03911b26d2413c1ad89990cd6536c9478fbf2a9d41863e79132a367036c1ad91b29df33ac48bc8da5157e393ca6d8aef277d50c67df8c4728614246743903b227a34e60168ee6a79b37f47af85f51012158c27390190e86227422f900d255a41b497393cd0e4a388482d52cb8e7e4722904c99b233550c674c89b529b542a6716907ea72b1ff426b9085192e422c38892611dde317c95b8dd321be3354753909924be41bc6c68ebb286e46bc767901d26ca4e547d08e09290650fc544812d20ca40ac7d38e01215242647458e7b2162382477f8cbd1a223ce496191511f7e3da4a1850a9a1263df48b1800f21aa40627b4ce01197a1c6c08492d71126320c00a822d25c63fdc8599003210e3d9c7b48f7526d241640cf8d55257a3fa47d69219215247ea96bc99b24794a5e0ef8f77252d4e5677f8c9721be497c8378d8d1d7650dc8d78ecf19aa374c9b28cbd203a38247458e0b1d0e520ca1f9065272a50fc83290991d1639ec8588e0b1c123bfc92f9365197a380496b90991d1639ec8588e0b1c123bfc65e8d1124124da496194ed2861)) (q (ReplayFast.packedGroup 6 0x117c91a4ccf9a2a053ca964cd5a502335466790991f4e40747458e7b2161407680e90c311da4d8c80a8db1224e38247068e071d0e51147294fa79b9e372c9678fa71d9d4a066e78dcb259e3e9c84452bfa35e42227d3d181235e498ca1b5127a6c640548618cd51992449c8328ccf21323c0c9b28cbd192e40747d083170eca38247068e07259e3e9c8c08be124c64afc94090df205617b4898925f22264a649b490931e56391e68c93a4a6c740748618cd5199e42649328cc9224e3c0c9b28cbd192e19047458e7b1d0e4b3ca22948923024d5c931936321be497c8378e471cc640ac6bf8fa71a26497c7438e8b213249949ab9363259e46049318ed91cf6383470488ed20ca37dc6aa90931fd63e0c806930d002a522c96b866f2371355668990991aaa3ccc7bc93691d722d24a94948a9aff336c6678be11afd391e7438e8b199e4264932935726c639ec7d083170eca40ac7d38e4717c2464a6bfcde31c8e464e95f85ed23253ae665e866f1d71430e9678cd5199e42649328cc9224e1ff426b9085192e422c38892611dde317c80e93652302498c86f92b71c1238347458e071d0e5114a44925f26ae430c6bf90c31d0e3a2c66790992912511473d8e0924ee51147438e7b1c163a2c70480a3250949de7d38ccf213249949ab9363192e460493190df24be3c0c6648d2526ca32f47858c951bee49dc8158b93269a35b484983cd0bda0b1496294ef29163fa40849055099a442485293949aff40546d88df713364a648498d7f01462f849434d7f9f4e0f4c6bf923f2056224c6418d1920da462416992ad18863d847734ff19fe2458a93bcdf724be374c83293f121263ce493b8efb29161c6c0848f6925ae3efc310822d243e4c8474c53f19bee0b143a18f7d27e1430e7438e8b199e4264932935726c6325c8c0926321be497c73d8e071c1a38247819365197a3e848618fa1199e4264a228e871cf6382c7458e092302498c7819365197a325c9428fa703ea40ac79a8d13228a325c8c0926321be497c6928cc91e0639ec66790991d0e3a2c932935726c63e840fa902b269a424c3a18457133637dca228e0d1c1232f47d8871b20aa4424352904508be413c806906d075a0054392919b0aa637bc7738eb31fa207546ec90a50bda53bc7f45145a91619bc962914524f20f343b490c91acd430e80a929921264a1c5f0876912fe3e9c861934903ea2794aa4902aa50f3c0c65e92872502339c9a44d6d9a263cd469290c91bb2417c86187691ada4a1c7878f24a69b344c79a8cbd1e16324477d934d2176485c92190c92ad2330c86181590e16354468550559f62344c79a8ccf213249949ab9363192e460493190df24be349465e8f0b1a9a41540cb83cd0bda4d34aa9934f1a1653bc84983931fd21d0c86d91cb099a4114553904f28f6536a82acd131e6a432482a8dd8a50b333c84c926526ae4d8c8c092631e0634949b28cbd1e16325c5f09287250a4afc940934123064d3c96285ed0b3a522ca338ccf1f6e158c27391092236353468b951929f9519ea33910919fa1c6c6fb8c972302498c86f925f1ba641949b294ed212651543528f7d209e40341d69431002a31ec823939322363f4435b91c299fb40ac7239192a9db4164a769368a8cf4d3c6a68d170e7e5464a3391ca99ab335493192cf230137166a6890f1b89415612690c29c3f387c70d90549d733ae482c52778cde3bfc65e8d1119fa49da811c0151ffe403482281e920454b1677f8cbd2589436e76c81e921b54d361e6934d20b239fa77dceff197a325c293874d259a3bea9caceff26ca32f483384711df5462665e8d0f1cce3994833910908e216f48c44cd5992e40749b28d8d1d7650dc86f91af19aa3b3c84c9395202a36c495988ed1d8638247068e8b1c0e39ec74394452162394e6fb899b2476224c641906d015a0b4c7298ee719f73d8467d4ec3a02a325c86f8cd52132497c8378fa1062e0ebc3b2902b24ba3b0c7d39065215638247068e8b1c0e39ec889929921624da48498f2b04b634649cd90a925fe445c0cb52b3a72a325c86f8cd52132497c8378d8d1d7650dc8d78ecf0ffa135c842908b0e2249847778c5f26ca407495b8eff1c1238347458e071cf6520ca1f90b120ca4a648498f3925663e8464b90df21323a2c73d90b11dfe40549b28cbd1e16324c79c93a31e723e8484c943f20ca3bfc9b281f51f4e4b0c6b853a3a0563cfc9d18d19253a4b0c6a892432a1a33ba959d2b325864262959d2b31336511480a90991afe3e9c0968d70a56740ac79f8a891a324dcc9218e7f19dd35fe6fb8e871c0e383470490151b620f4c91f8893190608b48369003015a0b4c8438e531eca3b9c67dce6725594a664cd8df7202a36c47af82c50e860b4c30d906d255a224c583919a99df33bc8a54d71a3c64dcc5ce93691ae2522aa54cf351a324e7a854cf3f197a3c2c64990a8a5ff3cfc80a8cbd1e16324c864879908364bfca8687bb0d2a52a2854cd510d3e42a294ed015197a3c2c6499117253a4a6493b8cfb06c6342a854d50d274951f69a890a928f94e8e68c8f351e7e3bfcaa485a1293a39fa9cacc9721be335484c92651ba63a9c92f906f1b1a3aeca1b91af1d9e325480e864126ca4e544768e8b1c0e36fc7058e7b1d0e5114a41943f21624d5ca4493632746426473d8e8b2162) (q (ReplayFast.packedGroup 6 0x36e49b7548184d23b84731cd4f252154169b294f329163bfc64b92cf2302498c86f925f20de373c6e59437235e3b3ca1f90651c1638347048dd3192630040d28d111e724164a8593691f460344729918b0e36266ca828fa11cc6266c6fb871b1eea458c0078c7b22b64c9c9988eb725ae1c948bc856309ce393c82d550598020aa49cd95051eea40aa729c8d11f7a394a676cc97259e460493190df24be41bc6e78dcb286e46bc7678ebd213250fc8328e871c0e3a2c7068e091926335488e936519da520467d8c97259e460493190df24be50fc9b2911d19aa36fc75e8ced290241bc6e78dcb286e46bc7678e0d1c1232f446893af192e4b3c8c0926321be497ca1f8dcf1b9650dc8d78ecf1c1a38249b28cbd11a23e84a3d90930e8637cc834845f20da0b4c7cc82f12236053c8d853afa75e325c967918124c6437c92f906f1b9e372ca1b91af1d9e36fc75e8e0d1c124d94a3d941f28a63fa48158f5b1efe37d48b1800f18f64c9c7768e811dba36646ca82d2a75f424c7c187431be641a422f900d20da31ec16991631f320bc4815911b28a6347c0a791b699f7462c4768db12532444c6fb899b2462424c9b4902b19f6346479f8f2d1d1632f47858c011f421d94aa4939b04b64eba67dd23b1126320c83682d3188633ec95853019c0e383458381bb255951ee64b92cf2302498c86f925f20de373c6e59437235e3b3c7068e0926ca32f460081a511a2346ca0f8ffd237e48947f494831f6e0bd40a78c751f3233cca4590dd28f649d40da834d23f63c642a8939b273e4bbc8158fa31bea0b4aa40cdcf1b9646049319437235e3b3c64b90df24be4264a1f90651d0e381c7458e0d1c123004a4088ed1b624c0484c94811b62373c6e5918124c650dc8d78ecf11da3e7c64b90df24be50fc8328e871d16382460085f51bae40ac808918124c6325c70490992902373c6e59437235e3b3c86f9243287e41940d28ff11ef241649b44ff1a302498c64b88ed1bae40ac7998d110bea3fc2808cd13212637f47c1933514360c1c8088f2b20be54cc7d091272292368c9d55301a18a4e248498f5f1bfa3e0ca36946926023e0c6fe88ed22c648c40078d9f20c14c068158d131e56128ca99939d26023a2c1e9880f26a24ea47785301a2923b44515930119053bc6a158ef128f951a67d0831720563a96689905ea8db3e0c7cf93692022077c1839061a1aa45529c4cdcf1b9650dc8d78ecf11da3e7c64b90df287e419465e81a51a22396c9218f091e3241649cf93691f463de48299125290d40469b481df290d3fc67cf81a5283e4e847f48fc72259375e7008dd6a487325c86f925f20de3a2c65e8f0b18023e8418b876520563cfc8618f332a924ebea418f0324fe532ca5a8769208651f2a40cc972302498c86f925f20de50dc65e8c9311a2462c68a916b2302498ca1b8c932316325c86f925f20de373c6e591af1d9e50fc8328e871b7e3a2c70488d129023ec468a81a520b2507c9b48fe921ba3de49d75481a126520486f925f20de3e84a299131205545ae862866f1d2249d47819482a26337ec9f04ced9b9e372c967918124c650dc8d78ecf192e437c3fe84d7210a3af484c8e0d1c12422c38892611dde317c9b28cbd192633540d2911d256e3bfca79948b19da325c8c0926321be497c8378dcf1b9650dc8d78ecf287e41946498c012262462c6d8871b0bea45ac8c09263286e324c64b90df24be41bc898918b0bea373c6e591af1d9e1c6c77f943f20ca3a1c73d8e071d1638347048f0b18023e8492190931fe237f47d085f51b9e372ca1b91af1d9e1c6c6d890df1d0e382c7458e0918020aa4869902b03ea3df499a8307001e0edc9c990111b3a367c9c48eb120c24da47df946ca02337f47af85f51b6239ec7038e0d233640446419245238d3fc6a418d25299653a46568fe9069a3fc46fe8f5f0bea1c6c6d881f51efa3a9499a889d20c2003c1db92ad0dc651a49c94ff1a0563cd4a5a8d131d16417c864936920863ddc0ef8d3928fa1334866516ba2d650dc6498c9721be497c8379131231617d46e78dcb235e3b3c38d8db1287e41947048c01034a416492193691fe2398a8b5d0931bfa45ac768902b002a344c869900d29064a5c5c9905f26d133b66768f9b1b621c6c2fa8df713364b1c8cd8893002a49d483690b31f5a0b4c7d18da71afe4ee2676cc97259e460493190df24be50fc3fe84d7210a422c38892611dde317c95b8eff20de373c6e59437235e3b3c8328ebd26ca32f464988d123163c4c93a948319da34ac34890931a3e4b4c8154d7f9f8e467a731d02b21a652c65c994829fe338047ba8ff11da151b6797946ca48750dc6498c9721be497c8379131231617d46e78dcb235e3b3c38d8eff287e41947058e09197a30040d282a91a223ce482c950b24ea4e8492191e326d23e8c7d6897f1f8e3e747df94b123fa520c2a890d325e240ac7ba8eb0a26323447898e53aa5e520a893cdb11bfa527c7f98ea49da7537479b93a521923b4a9b1cc4d167e4ac2861cd111e662a8c9cd54819a2a549c7fe9480a16341dc906547f9a2a30040d288d128fe3ccc91287cd273553f66a68d1729f940762a8871b0ac61a94a6d81a9233d4dbe7fb8743133637dc38d92eb291e4ac47cb802d170a4dbc83a8def131a466a7d3c2f5237d48d60da8df3203e) (ReplayFast.packedGroup 6 0x3c4ca9352d9994e40b478192751cb63c4c96c4e77a056513c73b8d7b194e3c646b9902c9ffb40547048dbf1dea44747749413288a53d47fe941f1fd23d6c5bc88d1202a497c837899d197a42649fc8f7f26ea3c0c93a8e5b1f5a25fca4590dd1bea49fc7d08ea922c6502c4458c7b0d1a2bb49538ff71dda43d483a920f0e9236e29bacf7f1fd2405492f906f133a32f484c940927f237748168ca726ea346c6919423215a3a2417a94c71d523354a0554c7a02a39946fa8ddd1bbe46c47cc85c119ea0b4c88d906d08121ddc2279129210e3f44a0294c728154dd67bf8fe9197a5024748903721ba3edc59581db26ea502a7fed02b289e347c6948ffd288d3a267f4948b21ba0d3460986a503424332694cc0111a2347c79f8cbd1a523a2468f858719e135e668f8f3f202a32f47858c931e6635e481b92250d2a33cca86939a9ae74b6493a4f13a9163e8478955219f065482789cf7f2322304c86a8a1b22414f8e9408edf21be497c837899d1ba63a9c9b28cbd21324fe471d8e311c5236fc77a911d1dd2504ca2294f511a2507c9f18fe91a2a4d9465e928128123b7c73b8e91206e458481590dd1f6e076ca058f7f26e94f8e653902d1e0649d4238935520cd4dd6856868d21f14ec69d89263259e46029d8cdc725023b7c86f8d8528524a0476f90df24be41bc4ce93b1202a4fe49b28dbf1dea3ba4a2288d11f7a4dd29d8d3b124c64b3c8c053b19b8e4a0476f90df1b0a50a49d892811dbe437c92f906f133a3bfc7cf9365197a4fe46ee93e3205638246df8ef51dd251144688e5b24ea3c4ca45902d194e37d46b9953528454ec66e392811dbe437c6c2942925023b7c86f936524be41bc4ce93f91b7e3bd4774944511a23c4c9bad52f288d4f8e79f8eff197a3c2c6498d1f27c64dd49d852819d064a02a99cf2b2a6544e66fa9138a5a3042491e52819b8e4a02982c1c521594f8e80a8cbd1e16324c9f153b19e7e405465e8f0b19263bfc9d893e3908e22fc61a93e325a24c12676c611237d4ec677f871f27613b8e4f78eb29dc33edc2b190ad1a9a3b8c770543f9dfe49d291ac74324693356146868d13de43e2940d28119aa300488e9365192e38246e78dbf1b964b3ca1f8ebd2302419484c9263286e437c8d7925f1d9e41bc67690152a0a45ac4768df724864e248c09263202a490c6fb8dcf1b9650dc8d78ecf11da325c86f925f20de50fc8328e871c1636fc7458e0d1c123004652936920be50fc8328c972302498c86f8e091c1a382c6e78dcb286e46bc7679015248632949b481a520b1417e8498feb2262403481580151a26128c82f8f2b25ae4e746f1810927523bc29c4d0c52712424c7f5946d27e243548158a1b1e7e344c251905f1e56378c7c18cbd1e162044a0f8e5b22f63fa478890d72a4a3e74a4091f0a2d7405464b92cf2302498c86f925f20de373c6e59437235e3b3c6df8ebd287e3a1c7058e071d1638347049365197a324c468918b1a2a45ac80a8d15192e460493190df24be41949b28cbd180206944688fa1199e446c67d8fa7291651fc6fa8f7f05e2405464b90df24be41940b0955f26d241648498d051fd63d7c3a192350cce227432792b126f64abc72192aca8ff40aca3f905f21264ebc9b4516ba2d6345464b918124c6437c92f906f20ca32f460081a511a2394c92f90651efe37d49f09163212631ec82c8eb726f1394e815945328fe417c667909326d24ebc88d550599da405464b92cf2302498c86f925f20de373c6e59437235e3b3c3fe84d7210a3af484c943f20ca3a1c7458e0921161c449308eef18be3c2c6498cd5180244749b292b71dfe53cca45950521261834729918b261a4b3c8c09263286e324c9b28cd5192e437c92f906f19da40543fe84d7210a422c38892611dde317c95b8e53231650fc75e9505212637cca79948b1dfe373c6e591af1d9e426493290651d0e39ec7038e8b1c1a382465e8f0b18023e84a5a8fa119da373c6e592cf2302498ca1b91af1d9e324c9b28cd5192e437c92f906f202a1ff426b908521161c449308eef18be4adc729918b133650fc6df8ebd2a0a424c6f9874329e6522c3068e871cf6382c7038e8b1c1a38240fa94551efa227422f904f201a4aa496e906d22464ba400a8c7b27021c949c993cd1df232b4967918124c61ff426b9085192e422c38892611dde317c95b943f20ca437c6e78dcb286e46bc7678ebd26ca3354a79948b24be33b480a9505212618347048e0b1d0e37cca2a904f1efa117c89192e91d161d0c7068c9320de394c8c5899b20da1c948068c7b2726381c73d93cd1df24da479780150aa24b9c803889d254a07d47d08eff2132374c154911d251e19ac9d491e128fa3efca6d90eb02c226d482d8e99048e5012656d483195a3fa49b792eb29b61cac89954b5a0563cfc79a8d1321a63764ab490c9296a48cca418fd102b23f749ab93691e424a447eb8f77252e343c6a68d39279a413ca6a9108a61b44c48158f3f1e6a344c86994b529062e4c79094cb219248cc821936928fa3ddc9865351856a4732778ce8b0212158c7789350994b266c6fb88ed1ef2207c2088e6b060e456c652856325ad490e6e78dcb286e46bc7678c9721be497ca1f90651802490ca34946d21254ebe3a1881f24693e9e65e8fa699f706d48df82f521894dbe9538da5136a)))) (q (q (ReplayFast.packedGroup 6 0x37746ef8d851efa45d4a0381f52456227422f904f201a4ab49e38be318f639949b4939318f2471c74c8a9d106a4332aa6cfb7054e256488d954d2159516e3528e6528b6411285ecdc72179362e3df923ca17b4b64837899d25024264a048cdb27624fe471d8ddb1c6237746ef8e2926ca37447048e071b7e39ec74192cf1dd239dca6c911d034a504c85e94f5202a36c46fb8d8b27624d94940909925b241bc4ce8e7727f2536485e8df7202a36c476f918124c6437c79c8c01034a50246ed8e311bbe38a42fa925d27f2536485e90150bea37dc6d88f3916f225840d282a92812376c6ee8ddf201234748568e6520ba4ccc6f8906d001e03d416988fb018e3f2488d8efd1bee4d8483293f929b2355c7cc85f51f4207d44f4940b0d6e0d6c8e691a31f5e2d848ef8fbf015e47e424c94dc9aaf4c6c9c8936918465014335940b015e40848634efd994e40b477e8d571f4207d4a65940a9aaf4e44611940b2042532a92ed02b1a324e849aa8fc72ace419c85683991cca537497c83ad1d663f4450993a52042502a6c5d48b29e633fc86e90ad1cca417483682d311f63e640638fc92236098457c95471b154d869fc93611fd9374696c928127f23b7c84994231ba2543c86f50099c1e38eca0494131db2376c7188ddf1c524e849aa8fc72ace419c8568399201142f60d28e311c523444a3190dd197a3bfc85e9274a7ff3cac9ff5361a6c2332492e50cda70e22747039301219a20a460b92ac99eb348c87691b719ea4702913cd57244d336e6e392d920de267462f943519b644aa9d8cebd1b8e4ec26c5c10f12c246f44a491a4a7634b64837899d27624a0484c94091b16361476793f9221e3b7c71d8d8f26ca1ff426b8dbf1cee50d446881a514de526c65c90dd22da4f8c86f92632302359475394131ba25344a068e3b23023a9c84c8d652826534470c8cb920de2674a0493f91bba377c3fe84d71d82450c80a8df51c36348c8569429202a3e6456190ff08121ddc70f93390a15386e8c08ea71ba232e46b28e191c764264a0994d11d82450c6fa90151c364fe4837899d281238c471487fd09ae46b48df8caf15863e8475490ff2816288cab190ad1a9a4aec6fa8f7f21c94aeea4594c3276e47248498fd1257550368a08d1f281a48948df86c9195e2b0c17a81db202a519487f948b215a40d484953e3a2da4a049d892d920de26746df90dd26ca362c6c28ecf1b1e50d4a4d8cb91cee2de40d288d1213250249fc8edf1c764b3c8c0926327c64a04967918124c64d9465c8e7711a24b64837899d27f23b7c68a86c921a2450c9128fb716560bd40ed8fa1291637247bf8e77034a4a0484c940927f238ec6ee8dd31d4e446c704911d2826502c6fa94f522c642b4007877718464354824925323223f1ca9b94229b93513c81553e3a23a4054a0994f527c638ec84c911d282653d480a906f133a50d47748e7b1c0e38249678f9f1936362c6c28ecf1b1e526ca0493f91bc2376c6ef8e291efe37246868d1b1a46508c8568e652362447484c8fb716560bd487c51b1a3623e8475491632816003c4458c7b220a27bc86a93330bde3a8c8bb84bf21fa0a342cb91cf255d46c680a8e651efe32e4837899d21324fe48d882751586329c88d902d08121ddca90912929163f44611940528162f84a834dc99efe40547048ddd1bbe36146fa8dc91f42458c0079325264e36b26e4cf7f1c76426488e941329ea382465c91bf1b923edc59581db21f14f8e815944f1a3e48948df8caf15860bd40ed94652236522c856903528453b067bf909928123edc59582f503b6502ca458ec1215940d673295209b5b23ec169884d271543e6a45940b16a23dfc70794091c76376c6ef8e09223a504ca0594f513a642b470190f91cca458c25f8daca2db4a049d892d920de26746df90dd1b1636147678d8f286a526c73b93f9221e3b7c9b294d922da39dc468936519724a0476f903521be498c9679180a06b345481a93e3199651aa8b6d01522da437c93191811d4e374477a8d1b2126549c6fa8f531efa05440078e0923d5549e68f9140a2db4a0476f936522da549c9fc916d1a1a346ca118f531efa05440078e0923d5549e68f902b24c64b3c8c04ef59972234477a8ca72a4e40b286ed3f921ba329c8168ccb199a230286eccd119a623028b6ccb911a24f8ca93c7a31dfa49fc11d91bea5b34a0476f925f21be498c9679180a8d71e8ca3588c0a7c7497c837899d206a4fe48169449194e3bd44604e77a5024264a048e3b1fb2504ca228ed89deb1a4413a92249ffb3e5493753b1a762498c9679180a763371c9d84d739a3e32f478185011ae550a68d88fa11d52558ca0553b1a5023b7c86f93b11b0a50a49408edf21be497c837899d18be4adc6e98ea721324fe471d93651ffa4a0476f90df24be41bc4ce8c5f256e4d9465e93f91a2a36fc77a8ee9288a234473b8dd31d4e4d949408edf21be3bd47749445283e3fa44688dbf27c6345492f906f133a32f49fc8ddd1bea4b646fa936525023b7c86f8ef51dd25114a0f81a511a23a0c88e8dbf1c0e382465e93f91bc2376c7188ddd20b2549c78192751cb64d548b655279efe3fa47ad8d1524be41bc4ce925d205a419465393691d22549c86e8fa122c6222c63d92af1dda3adc98b8f95241e45e402993bea5b3508c96c8d151d22) (q (ReplayFast.packedGroup 6 0x446c8568eeb29f93fa67f48f871ef2411ca6e4fe987d237dc80a8e3b1d064474a0994f51cf638249b0906508c20694a048e311c523fa467c90151c763a0c88e941329ea39ec0d294091c6238a495191751bde33048e790ad1f160fa480a8e291f8e3afc77690b322423e349954f8ba2fe09a49aa8f8b252145d61f48df71d06447473d8e07034a376c6ef8e2925464ab48ba92391436158c8908ed11f1a0054859932b27693fa664181cf0a6a1b5c768923d224237bc660836b1fd2473c856919d24ae12647e894dd1a2237847188ddd1c52503c7a391f32a2a3f348bc93689c7f37447c191551406227422f904f201a435495492e50bde0eb400a8a1b1c7e344c88e8c0127f23e843b2940b1dd64e94a5f8f19194e532c8164e3f9c7e37748aa90d51436403400a904f0bde117c97392e520da227495492a314063e0c6fb90151d0639ec7038c011bb638c46ef8e2922423fa47c6937f24ba453491e80c723f63d2c82190311e6e5294a6e525d9bee3b4492e92ac9c7f522c71f8d131c763a0c88e941329ea39ec5378c0128124fe47188e291f6e5534a058eeb288e52fc85e94bc9c7f452471f923d19820dac063911b2836548c88e8e7b1dd647eca05952526fd548ea7e9523215a3cdc8ce825329b9548e80a8d13223a4fe49d29031288e410ca0595232a4a3fa2a23c35f0592511a7a5cd511e9547ee741911d1fa23baca12940aa39f33e40d28d4d2ace4ca6948826922fd4cae7188e291f8e503c8fe87ef29b9551e7188e291e663464aa393a0a94b1fbca52547185a623ec063905aa8df3464799911d1f421d949d28eeb281545c694092cf2302498c6df911d19b63ba496c906f133a38249b090651cee29bc0d2950f21324ec47cd8edf1c6237747149365205645c418b8f7f22c6003c4458c7b220a43542f791551ba251bc8ad8e3b21323a0c88e941329ea39ec70394091bb6377c6d8930126663b44732805d07d242b4a458d1d1b8a54ac7e890ed29ba51c4a05546fa02a3444a3790151a223adc776933121464cac994932722b63a0c88e8e7b1c1237846ed8e311bba377c71483e922423e348ba91cf229a48f406391fb0fde1094a6e8eb1208d47ee6888e311b0a3aac8fe91fb1f8e4eeca8a805326d1473e77691211cf6381c6f08ddb1c524abc8fb87ef239d51bea45946f21ba4d54a679066a08f503ca8a9368a29b3a0c70485f109ce158c8a65175a2b639ec70393331da249762b19238a8e30eec90550bd994e2f84816550f9b8e543a8eac26115f24752a87d2d920de267462f928127f2543c9408edf217a437c93192cf230142f69408dbf27f24b64837899d1cee25840878c01217a4264a048cdb27623b7c71d9365259e46047048e071cf63a0c7749263223a504ca7a9471202a36c492e93b128e240546d892811c7636fc9b0906527f24b64837899d21324474a0994f5259e46049318cdb1dd2381c73b8c01055242f46fe94091dbe4d94412917520563cd4a2d9046a4bb522ca79925d21ba40ac79a9047202a36c46fe8ddb1bba377c732905d255a41b444e82d311f645dc7cc80c71f92537488d850d04c22be48d2894923a1543ea6c92b71b82543aa8ecd21219254749d25047a15a52b485cca89217152b669090c9295a4e92a2dcddb1bba377ca2d5471a50236fc9b0906527f24b64837899d1d064474967918124c6336c7748e7b1c12374c73b881105524ec485e8dfd21323b7c7188ddd1bbe38a49b294e920563df4a388f7d1c76426488e941329ea38249678a6f1bfa50246ee8ddf104a501c22f900d20da31ec8b19393210e3e847e8940b208e37bc0cd87251f924b547e88f7d16f24fac9159404a5ab42b46a68d1725a9411e84c911d1bfa38247be8ddd280e403463d908728164e4c7e88de11b0a117c9e39369002a413c1d6889d104a39ec70392cf0552376c6ef8e2922ea4ab491c86a5280a411c780911b2086063c4b891aaa8e3522ca7990dd28e253047d0902122c64c6ca05800f220a4da486a9327265e4cc42f78f2f089a4fdc9c1810315d241443928cdf1c623efc244850d24223a64a6e84b922ee416a66fd21f1e22337c9e5902d19d2329aa60d4f321ba4d8483293f91d06447473d8e071c120aa46f08ddb2982502c0fa9087263631ec9b48f2f089a499c8638e5d1e1214347f48f731f2a5372a38d4f321ba3df49b090651cf6381c7048dfd1bb637746ef8e2924ba51c47d091632636003c445936922b64354999844d18c24e0c91c81bf247e3e6406391b515f2446aa38d4f321ba3df49b0906527f23a0c88e8e7b1c0e38241548dfd1bb637746ef8e292982502c0fa90872636003c445936921aa4ccc22693832472431c129850d29b94976a7990dd1efa4d8483293f91d06447473d8e071c120aa46fe8de11bb638c46ee8ddf1b0a38a492e8fa12042458ca05800f089e44141e990d5265e4ccc9e385ef2706399402e936920a23894a388f2f089a482c96f88b11fd14976a7990dd26c241949fc8e83223a39ec7038e09055237846ed8ddd1bbe3614a60940b210e003c2279333278e01749b49471089a431aa60c2a9173a53046538edb205948ae88d80af1e021adca9e9042a3572f641c091aaa9d3300479a8d1321a6329c8168b9329d2432482151758bea2094741911d1cf6381c7048dd3259e37f47d28de11bb6) (ReplayFast.packedGroup 6 0x552c7998d1920f24e840d294449dab427475383e91c7238bc76a8ecb223a50448818ed92992552c83c94eb2a86433c6b59305034a365c7fc8e951e8a4d5483350cfa13a38e4a088ecb29d6550c76c90cf20f250447658ca91c5e06946cb8ff91d2a3d0c7a2934b2535433e75090cf016242b2982d09d1d424c1488f4e95a6ca4532aa1d09d1db2501485695431d2953ae83c8fd11a3a53ac6ad8d4b227e069453793b71b8a46ec17d8ff8a27f427484c8d1d20f238e4a088ed91fa238bc32090cf0a1e1eac83f913f0c7a54ac8c291c8a9d7427484c8d1d20f238e4a088ed91fa238bca758d6b21ee427484c90791c72504476c8fd1195238bc418872720fe447c8838a6f223543de87b861f20fe18f48358a6f014a19048c1952b227d41ae6e2903d09a63fe2a75d09d1c72410c76c50f7a23e43dc0d28f3b29d53b568198e391c6a41cc86c8ed5213641acaa194e51d2d3b56819909d213238e486c8ed9288a043c0d290731c5e440caa594f520f23b54819909d213238e486c8ed9288a29bc0d290731fa238bc7138d691b8a20c47fc907f0c7a4fea76ad0ad1846501483f8d970f523fe476a914c9d4f3a9c7ec90d9034a53248b88f391b8e4c8a8b8d0f322e13f6684e8fd91c725044a228ed8a62f427471c90d91db251140d294e121e63ccc8b853239dde3abc6df94d89b07427471c8ed91c6a539484d8d68a9cb53946c14d69a2e23cec671cce31ad23a0ca6e4ce39cf643da6c1c87f1d420694a758e951aba35846c1529fa53e338c8165171a99240a48b84ea79d4e44748814ea7a992447475354c9a06641cc6e38dbf29c53a9e6e38ea71b7e538a753d09d1dde50447578e3929ea42b47538dc7213a3bbc71c941129ea42b47328db11c0a39b47d08eaf1b7e53648108e6f1c1238347038e0b1d0642e4a708c23272239b47d094c91c0a384c7178e171b0e003c63d844f2006456c824932326664c5c9878da925ca2b9c91f8eb324ae3d447b2883b093209149e3921127324f0c90093b29d4f40546e38dbf29b247ec84e8dd31dde40cc71c94111db241bca2281a520b234447368fa11d5e361c75e94d91d4e4084a8591811cde3e8c9318c2304e65264388844f1b8638249508e0b278d47eea7090b99dde39b485c8eaea1df31fc877514da6aa419a92ecd1f196a2344a1f8f35237e31d492d540f96a24df26f0d1ff15ee3e32995d0d5270d3e2e7a289b72439473e65a840d237d3b8e7328ee2a2eb0b9c9c950479e8a0e6423893d6a16342c42a84fe99a8611c46a38fe8a23737147fc4e5b9a22545273bce771ff232f472d8f2326c93b867c98e61209545ce47891729fd33fe468895469dbf3e5c76f54c3a22a0c049aa540ba5da0a0aa38ceff24e94566702919b1bde4562aa3cff91e1606949d093b71e363c5413493d719564a42a52c7e9282d516e0fa9198a8df3d346a48a611ba3058c9eb548b911e509a7fac71b133647e47fa919a9c533e0c9c24ddf9f0a44f2718c39723f1376e6a48d1714de06942de91bb05f64eda725d23f1b2a3b426e6cdcd1c9647b271fcd1d0b7a4e828b8cd1d2741487ea168c790912487aa09c3171eb63ba647691f69cef223c0d28d110faa4e8478d8f191a134f5c6849274a6cb081c7fd4fd3966e3f4a71dc64d1f0e47b29d8cdf7058a1d0c8224e3791da1d9496b51199a6644626c9ce4f0e49509e6a48f45284d53f655394fc9cbf34441cc9514a6fb3e044189198a3173f9c8c553f5a2de426c3915067a13244549408e2720cd4276263909d1c5642649fa928126aa445284ed09927ea4a0484e9114a893326c7779448a4c3317c777d3ad20663bba84cd099294352849308215049e29c2930d2610222189453852618cf21fdc10a54a1a942498433c83c3042949860888a1714e1528610a86a314e1535ea6b9280a067327c26b90852066528488e9102a9433af4a5050339a6e40cc9304c9fa23a1c8c75e8dd322dd326e64d8c95186e327c9be4d379a6a32a494091151a6e397c8798e210e46418a72fcd3721e64d529d6d3ad1cbe364a9d6cd931c6e4eb2873cd931c6e426a6c9cd9321ce4a0266dcd8d1d764afa733cf611cce4ccaa04d1ff15ee47e2a87ce2121c54a0675e8dc725013b7e7ad92ae997f32fc7818e5aa5034a0476f950f21be498c9679180a5b3495c8bf8fd101a24e72a87d50f25b241bc4ce92812132502466d93b11c7637749b292cf1b7e39dc600856b14de39ec7418ee9223a504ca7a91711c7e45c49408e3b21323a0c88e941329ea336c7748e7b1c0e382473b81a52a1e50249d88edf1bb638c46ee8ddf1c5236c4a4593b11b6245c49408e3b21323a0c88e941329ea336c7748e7b1c0e39dc600950f2812376c6ee8ddf26ca0fa42fa8dd107d238ec88e941329ea30040d294091c6238a47998d1928de516c70290ad2ace4ed2a2dcd191e6636c471d911d282653d470381a52812376c7188ddf1c52527c64192ad1cca42b4ab393b49ba337446fe8f8322aa516c8a4889d215a3e849568d211da620a4a52548ba916551c6e88dfd22aa280c44e845f201a4ab483692e7002a3994a0190ad28e2502ca6191069c7f40546fb8e3f202a344c79f8e3b21323a0c88e941329ea3ba473d936120ca30040d292cf281238c47148f3328de551ca458fe91e663e9488e8a6f1f6e042427385631dc2))) (q (ReplayFast.packedGroup 6 0x33467578ccb19a240b46e38ca6a45b48b46e394f6a45b36fc9169149202a36c47fc8ed51bfa44748818e391db2280c9ee91db0e7e3534690898b239229bca2251dba9c2382491880c729f21cfc6a6911d1c723b6471791db288a29bc81e806b26aa410ca529066a45b371c81051499b7e45249168e391db2511476a8dfd223a440c7368fa11406529ca80911d2206529caa5863d245a4f7471c8ed9288a29bc68b88b722ca40f43249042aa0353e442793ef2a02440caa58ed5140636c46fe8fcb1cda3e847178e271da2320c00a8ff7262a389489d920328de4d548335501802a403471451499b8e4082a53d11d245a4f7476a8a031f0636c471c8ed9288a11846fe91031cda3e842fa94a72aaa452454e8fbf15ae540467192031e8e487479b94e1090e375a9eeced514063e0c6fe91031f8e469c9ee954aa45b38e476c944514de345c76a8dfd1b7e44748818e6d1d5e54446a6873f245a447488195110e7e353471c8ed9288a29bc9978d171daa37f47e28e2f2956280c8198ff722724a2aa55cdbf1b8e4082916d4e1059206e44c59367239253f47c18a031f8e469ca7c954b09ce529a945d1c92a0244ec94551399daa3df488e91031f9639b47d08fc7234e38a4aa590d529fe003c1db87ef2272479c73d91c6a29b338ca228f371e8e04ec230921ca04339b4757902129b152967a494a4a0f33cdc9ce5029982638a2731cf0d1cc5334e6698eaeaaab3b546fe8e6d1f4255528a7ced51f0637f42b1914e99a7334c6668dbf1b8e4262945d20326aa43bc8334ed59daa371ca7b54c983b6472276aced5223a440a76aced529924474945902928224a2c71c9079229a34747db8a6f245a139c2fa94f9202a52aca88522da45a552a8a6ce392822511476c5079a9ea4272814d4111c7240a4a7a909ca517203c2b190152a22552c688928b1c7238bc78d90d921e63b6483c944526ca453276aced52ace525ca649317233a371c98b8e052ace525ca648d191e663b547368fa11d5e38e471793b51bde36c46d79015288e4364879928b1db241fca229551034a30042a880f521663ffc83d8ebf1f8e328496c53b5a62e559ca4b94c91a323ccc76a928b1cda3e847028ed1002a42cc7098e11233e3f1c68c8f331c72436476c9445034a4ed28ced19d24ae38e486c8ed9288a06947998d19251638147368fa11c2638445448ca71fc63f1c8cf85511ffe362a92bcdc7264546767368eaf256a2e4c6df902ca517552c71c90d921e63b6483c928b28894c5e71c8e35262e427474b941129e94cbe6e38dbf29c54c5eab3949729923eac98b5099994e40b2a4bd49721e6440aab3d4c92ace426476a8e6d1f4238147048dbf1b8e4474753800f22b6457c80a8d11220654447688def247a4cbc8b390a32092113c967918124c609cc38894e320de38e4a088ed9288a2de40d28e0b1f9638bc6c38e272a0653e41b58699233a495c7e38fd107f2308caa1951519ae41fc7808dc3226e1adc8218f75278e2b5c75a5099a9c2447488150479a9e411a753ce6d1f423abc717916327223dfc61194d9204241faab3ce391c6a559c75394c8aacf427474b941129e93a9e88e8e3928223b64a228ea71a3a389c7179567034a4e847938a6f220653847008ed51cda3e8484c8d1d1c4e38bcab381a5276e29bc8818e6d1f4248bc39f87c508563fe4a8894f905f6031c80091baa45f34747138e2f2ace06949d08f392206538470094111daa3e6c7368fa11cde48bc8a386d302ee17341408d1d1c4e38bcab381a527423c5478d93b7282233e47368ca904d24b6c6a493e9230e3fa44438cb0a28f40546d891470bb6360a84cd0991ff240546a68db1293e47241168fd120064662800cd0f20013a9e68e8f9b1cda3a9c88e94112206552c927863d245a3b22927d24f034a48b49d093b719fe243c78a922f1ff209a4a75524f9c725044a228ed89d9338e4a0894451db148b668e8e2f1c4e06949d08f1b245a42647fc522da6ca4d5483354eb9a3a33e47368ca9050205dc96d8e771a924a44658cce119613b566fb8ed49d4f3a9ca7594c89d4f552c88e91029dab532476a911d22053b5676a8ea707d239b47d08e392a9638247068dc71d064474a0890791db253d4a2281a5245a38e488e94111db236fc6e39445021e0694a7a8ea707d2552c83c8ed51cda3e847578e2f1c4e511ca708ec9001e222c8ad9049265e3fdc9278ff9202a147c74f9203227635a466b936b213948b67378ecb29c23b24007915b249e456c71c94111db251147368fa1202a36c491f80c7034a41e47179327266248b47fc90151cda3e8471790e90d1a480c877935520cd48b684e905b1a3a48b447d4cc99f7e4752916cfa3276d493e688924ea45f48bc664922c9ba7374c699916f1bda438c71594cd27e94fee6e993f4a88f3bbca2350219dde408284cd3fb213150d67779434aacf559c84c507fa0fe426295bd261256d40ce8198db2a407374c90154d99dde5362766cdd31d994276856909c994f3bbc6535073a06641ca738cdd322dd4d9e9309366a89f3bbca274ed99db24272927d09d2132374c71a909b20f206949d08f1b1cda3e847178e2726aa419c9b295111b62493c91f90ad018e4fec4d08e70a9d738d483c85291d2d3b2e7998d1927413b5688e909d1daa3a9c1f48e392822440c76c94c929c2) (q (ReplayFast.packedGroup 6 0x3fd66fb8ff4a90f3614a43512d9f3e44b2770c64d1dc144a67019128a5334a647fc546d9b0a51b2944cd1f2511420e03f90829dbf3d8476f4e3b9f2638ea935cdf924d534a66948ff89cd73de473552319c0248c2a4ec25b2939527e6d8949e9f13345c7c451619a2a45828b9cf0522e5516e700945aa39f348c8e7525d8e3e49726ebc3e91bad51566f99454999f32e466753139be64c4a6a5cd4b282d40666fe9018a7ff344c9ff4e778faa39daa1fccb5287d55166fa9544a8cb3464a32543ba6c250eaa7ace8729e94d963ea9364a2fb37cc6fb917c9d9b23c493f54df9f8e47627f6d4df1fd9543e738950f1d99388e9408e231c565252a11d25f2846424c9fc943c9b5744549408dab1f0637cc8aa8edd222a2cbc88e93549dbb3b1444e845f21aa413c89192e91436003c37b83b72a4a37741dd89d307f63b746d58db71b3a4eb276ecedd1ed636d47b18f59275a39ec7048e0d1d163a0c743911d193e361461b8da105e255848b193c12232135ca7a94891db2537495492731c424d52939ce3525021c8c1d68df324e6418ca3a909d298627bc93552a9a50238d423592e5255237cc7af901526f64dfc1b592ad284a530c73092ed24e550968659424a8eb522ca13822928e9509691b94249bbb36ac7558db71b3a4eb28aace351be63e0c6d5899b22aa377434c90152806224c00a8ed71dda36228aacf8322aa227486a8a1b1b124eb671a93ad2555445688a9281a50238d671a90131daa3a5c71c909d282253d276aced51b8e53daa88c6a52051453e79b81e52061479e9bd92ac9dab3b5488e94109dab3b548f38a03229e54447078df31cda3e847578e391c5e3b647048dbf1b8e4474967944529c6440c8c0846120de552c93182730e2241fc6df8dc71c723b64a228c01223a440c76a91e71f06544470790151cda3e8475789592ab23f446118a1329c2338c6898f3720624e748218ce91aa23d0c653929ea0ff41fca2394e127e63a9c6e1800f111643546978e291f8e094c6718f0120862f647e951e7a3ce43646df8dc720414d9e9b392b4a3cf479c85c5367a6ce36ec65350b99d5e36fc6e3911d29b242e488194e0a77b37cc7bb93bca59f447488192cea3cf383c4ac8ed51cda3e846f98c2323ce003c8b3950320062b9c22792e511164aa482495092a2240546698e3921e653e4aa582611b8e4c8c9168ed91cf636fc6688e83288a5094087896129e64dfc1508049179a2be49088fc3239a44447e489fb24a63f1c8ea50f3a23a440aa88ce0f2a2244748814e0f9c1e43cc7328e6f29ae36c476a8dfd1ebe39b47d08eaf1c1a381c6df8dc7223a4ab48818c8329c23b4485c8a0329b1383e8798e6529ae36c476a8dfd1ebe39b47d08e0f1b7e53fc5018dc72042436461191e7001e383499954ff9c1e43cc73294d71b623b546fe8f5f1cda3e848af8c831c1a4ab2879d0131c7238d474b909d282253d2737d4d7101e39ba86cd0d91c5e43caa6bcdc729ed43ce879907e9cdf43648098e3929ea4272809d013223a5042916d11d2821404e88e9103202648b473794d71daa37cca7f8a03280608b48018e6d1f423f2c70a8015262a389c717900d1c5238949be94e11a42552c8d390071a9a384c71c8ed929e2511453791c8a9af44748818e152a96469c9168e6f29fe404c1e98db1200e384c76a8df31b7e3344a6b8e391db2334c7368fa11d5e364470b8e111b0e371ca6c90b9288a538408794f31efa43847da92030d1a38248b1800f1116456c7fb941920ea3324a7c4e15a23a48b473794ff20260f4c6d88ed51be636fc8818e6d1f4238547088e27104a3a74aaa949f099a176c6418015045a456c7ae900b201e4f3c6e38ed51ebe3abca6c8e071c1642e48788f7d29c1404e6e394f6a00f53fc88e91031b7e48b473790071ff222dca8d9012a00f53e451190072027371ca7b551b9ff2345c70994ff223a48b473783d32a36343c88e922d1cde53fc1e98db1220638e476c944514de415c8e591a7083e552c67185db2aa9546e6d88ed51be63d7ca8d4e139daa37cca7f911d245a39bc88194d71c723b647368fa11c26364470a8e112026361c7db94b31d5a52cc7db94ff223a48b47378dbf2206401c6e394f69d5b53e406589a12936552c6d888252aaa3b447df84cd0bb6320c00a822d2406402c85990031d5a467c5da8fc723ce4534a7050079ff23b546f98e6d1f423abc7098e151c22031c6d894191126320c00a822d200e402c80690032492491c7568a9302e209748aa91faa9673edc76a8df329fe44749168e6f1b7e440ca6b8e6d1f423abc7098d911c2a404c6c381db121e2a9ca4d954b29f2031c6d894b3104a4fbcaaa8893045a401c801924702e205248fdd4d923ce47eaa7fd11d245a39bc6df910329ae38e476c8ed51cda3e847578e131b2238548098d87202a54446f994ff1f6e076c4878aa72936552ca7c80c72966209491e8893002a401c8069249248e2a4c0b8940729b253a4a7054ffa23a440ca8890151a2e3b546f9922d1cde535c71c8ed91cda3e846c88e2f2026361ca7f8393116e134ca7c935520ce51147a08cc11972526c153951f1e2d3d067318f41208553a6a228eef29d153fe88e91032a22353480a8d171daa37cc9168e6f1c723b64a228a6f20ae472c7e391a7083e552c6718f850bb653fc4128dc729ed) (ReplayFast.packedGroup 6 0x3e549b490af28b246f482c5459a83e3fe2734ce2b1c42498c7349459282e4e5c873926308e252a4853907d1cee41cc9b68ebd27f6135c8578f4d1e0a36fc7635459a8b2327c26b5459a82e4e5c8739263210a42bc83e90ef18fe3d3478287d520e6373c6df8dcb211251648d74e699cd2423c853935920fa51cc9cb94171e0e3d34a37910d213a3f048a589ef1cca1b5c951900b1f1e228c6609274a8e742bc64f84d69cd3505c9318c371d7a4fec26b9085215e4d6483e946f213a452c8f786d6a953505c23894f3214e41f2a11cdc7284546367c29313113a47bc7c29313201a005482783ad1be60eec4588b591f7e38b4715908d001e30dc8c694a91cd2223c1149473294234b2734d417186e3e14989900d002a413c1d68df3077622c47df8d351c56429c73494a121be4fec88e84d7058a266c76e8c9d26b642bca37909d12b245628c6cc371be634d47fc901508e2452c84e90a7231a437c88e8db1058a45528f7d0e71b9e372c9554e69a82e22c45ac889b24c641f49ac8e69229642746a4816328de4f5c8578f2909ae47bc35c8dd2a953439ca0b8cc529520eec50a88b116b23efc7168d351c56423485a8d4f197a11c4853908b28b6498c8c6907d213a53cc2a9943924a63edc4ac8b25119a52849be93fb2282135c7498f3f1a2642bc87f8e63212e50741c989ad23164d9c04d9350a8b74e5ca0b90e708e232f46a78c9307762d647df8d351e1a528486f93fb24be50e488e84d720de53cc77f945b28e640ac7a68d131a7a3c14a4150a7a14e3c1c738511da1ce505ca179439287e462a8c6d417198a498c83e946f231a42bc696d3fb09ad39c69cb9085214e135c7a68e711a5a443276ecdb122ab266c1e9919a9ce71184a0b52c194de505a6accb79282d4e5e1a09416a9532584a0b4cc58ad6505aa4ecc01282d48a64089416a37b0694a0b51d38552505a9a4c8d1282d4d1e2fa9208a68b4d149a3934923a646f47838eff137648a2904cdb12411325e64b8d19293939f63a18e7c9c47374c7114f2590625372a5bcd1f296d425e7838cb5212d46667bf9198a9933534a64514b9bf23b8a9eacfb7292237529b0cad126c1517e94889ad24494b5ea2f92d6aa1b141437588f4a1cf53d48734d3d9a7a3a8479a8f3f2a1a4f548a58f2504b63312979d2f31c65374e6e98e32a9d338cc6e394e8a95b52b47195081a10238ca67ace3312f6214c67a55439a7a550aa8ed51d1c6535e669e8d789da73b4c71951079c6634f488352b9a57238caa0ace331a7a5052a6ed4dd1c65410e8218e329dd73bac71950eda1da38caa02d4051c6553d669e94f4a7a734f46624edb81463b6a734cf911cd216049e94c919bea4e4a84ccdbf1b8e42626b3cd3d004e07946b34e339a7a21fc7194c979e723bfc7858c97192a324479f93551d423464a5493971772356473992c0a0a706d48294d5d933648ea6b0ccb9165646fa76cce65225134f669e8ed91ac23574821538794564e1a674cce927494fe67c3818923d933a6674939ca87b3fdc95394d31b7217fc90c51759bea45d28ccc3172331379e35c836f22a5349e40f82e71a4e5512750cea11802434a92acea1034a34449cf4fe5a6d2371c7f251dd9cee38b288acea11802344c79a8b9324fe34ce6b793a4a31f3a840d294231cb64da2818d3ff2062370c8c74ea59d42300475254b79e56096ca5b4ea19d4234cc88a4ceb872e3fd2a39c5db116251ca8e1d1c319d647728ccce012331494e9298de724a952562ed9352a6c31d945ee8d84a5033e1498954d3a54e3fdca6954899efa4502811c89d1b0135d690e8d7523b138d671a9022a6c738d49b1501d9c6a4072898ce3522614cd671a9334a86f38d4a1b54db9c6a536a95bce35256d4456a449114a5ef38d497b53199c6a4c6276bce351dad4d4e9a99280a11738d484551359c6a44d2958ce35256138f671a8e3ca4d338d49345063a0c64a027a7ce351e9d4aae71a92aaa85750ac88a50df9c6a437a815ce352055505e88a8ea11a665222949c99b26b241f438d9196a9731d4c84d50bfa17e4112676ca2719d93fce1628301202e3fcc9d84e7d8c1a411273ac80f24d53a6e59f909a9ac706849354d9398f63adc00793271bea0b9c42b8d9322f1527e6fb949e9fcb4194a1d4d5f83d2426a779c3012135543ea4d8ecea97f0d7ca5f5343935a4d0c94854cb9e060b24a654e239c46543a716ce2d2501388e9408e231abe3bca6c7c00f22b6392a76cc87f1a663b626c2d18b1fda50d46c28d8f29363f926afc87f1abe358c74d8e751cfa52e29ead3d525254d5688a81a51d4234cca4453df8342413271dc3bb1c7534ce9408d331c5b388c779d08d1de6426a719ced91c6638b484d4f0f9e7602bc8a84dd39ba64bce6af8d6329714c7e2a98c43263d32de68d83991e764e82904c71b24113c1649e8f0522193d9e8a991ed0b563d9ca694d5398860e5c99b50cd9ebe38348664d319606326c6984e739e36354c7395343944e295c9a15157858a37dc8ab51979f363f2c8cb50fb996a43ea7f0cf45040e3f828b9ccb722e554ce68995329b033e0c6fe8d80a217442c9794cc5998a3c3a6accd5927bd4f9e6ac93e6a137445484d9354a11b426c3914d379c6a34dc64f908c9d63382c7048eb11b854ff664d93fca20306d48804e8599363a127eacd151fa9))))) (q (q (q (ReplayFast.packedGroup 6 0x550c9c8800f11164c9c9a18d3b2562310c2a98724a47f48fc80a918f1eea55146c9909aa47f36c44078e65247e320c11692ad20063d948b14e69a9ea0e647164e519ca22d2c82d52b7a1ce46f495b8ebb1b1a38247068e8b1b7e371c70594f5286e50eca1a91af2316328c76790df24be41bc7348fa128a640ac6fa8f7f22c6003c63d90d5264e3adc7f58e6b1a363f9482c8f2d273e4e84716909b1f4616f447d8553285539a6a7a8e2d21ce505c6df8dc7286a328c86f925f20de50dc66d918b196a39a47fc8471218a439c8de93491d0e39a47fc8d4f202a3a2ca7a909b1b7e371ca1a8ca321be50dc66d918b196a3a0c73d8e09256e32dc873949d1b1a3aeca1b91af1d9e310c6df8dc7286a328c86f943b20ca336c74594f5211a38347048f9f1f0637cc926845f21aa448c836800f290e23eca5b8553205650ac843918d26a532dea118d1b196e46fc6bc936929ba3edc815942b2a863e1c2a98ed8a18b520c78192749cd3439c9a494371b7e371ca1a8ca321be497c8378cdb231632d473494c5290539a69a494171a2a32d47858d251e0649d49128d47135a4a4295bd349282e439c6df8dc7286e4adca1a8cdb231650fc6518f0b196a437c92f906f1cd211c46a38ff92a5e3454a2f4e69a9ea38b2a2fd4831a4a1e8ca2f4dd5a93a347c38f8ed2a68753d47164f259c1239ec7418f25271d3b369a494171e0632ec93a8f0b1a4a3b344788ff924fe34548df934324493b36a0b8cb517c23c0c7665369a692348c0ed90369a6b32fca0b51a19f2621948d04e2b9c5a38ac8468de71a6a4d4a7fed4171f0a3d7ca7d941f1e123ff48574d35a1ce52747438c9f09ae421469a936921be41f469b87111d0639ec7058dc71b7e381c7068e091f0a3f3c00783071be64c4c597889d08be494c8f7906d1baa3fb48378dc3207a441c7344dd5986e2cbc6f9938311f64a6416985530cce462c7cc909d1a463752734d5331cd2450281ed2c11ff223ec28f8fc90aa64274876816320794e0e61b908520fa441c84e85530e4a3e644cd82f1231634546ea5107a5e634d40b19106a6d3439ca4e8e871b8e36fca1d9065193e135c7058dcb1b9e38347048f851f9e34d4007830724be50bc83791af27f63b3c515925326d24e0c8738dcf1b9650bc8d78ecf24be41bc9fd8c9f09ae42147418e7b1c123e1400783071a9243b486290e7258239ec74190ed1a92373c6e5942f235e3b3c9798e071c1a382469a81630c7a441c8e48d232532462a862d0c520fa3cac6fd903f22c6117c7d0906d258239ec74190ed1b9e372c8d78ecf1456327c26b8e071c1a38248c6918b2532266c68b87251f92199c8e587c521fd4e0e84e8dff2706117c836855311f61c94a998f9913360bc48c58d151baa40ac734d543272537569a48cb51baa46b28c6d349258239ec74190ed1c1a38246918cb510a646dc8e58f990c8e0b4a6f3d41721ce474c7168e2b211a226c1838de723a6439ca0b8e2d1a6a38ac8468fbf16b222c41dd918d1cd2437c92f942f287241bc66d8eff28463fa479c947122a2478c67094829bcf379ca508f5f1f0a3e447118e071b7e371c7058d371dd2135ca1d908520ca36f47e88a1310624274795926320fa223c6e8946f23763c6c7918f29215e497c90d926f20de16ac4d18f5b1d26487c9b454a1a9424dfc5098831213a34dc9fd945920de41cc92f914126aa14a4765537fa94234dc388945921ce4dfc8de94171136454c4d18ab50692422c3ea8c9f27f6135c8378dc31cb63fe480a936521de3ca47b390aea6ff498ca1b8cda9e5752748738dc71b7e50ec8328e0b1b96381c6e78e0d1c123e1469a90df286e40ac92f91af1a4241bc7678a2b24a64da479593ff274a4a64a29918aa4a7268c8bc4dbd9136379c7c28f911b8e36fca1d90651c46135c8428ee91a6a003c8a98dcd0b56268c7278e571e523dc47ca8dbd1b8e36fc7068e090dee10bc411800f02a2286c6ff90872706227422f904f23de41b41d692531dc62564466937f27661c949098d951b3a48349114dbda13a374483e90df26d252748738dcf1b9650dc8d78ecf1a6a437c92f906f1b8e36fc7068e091be64c4c843845f205641b479594ad0e4a514c4cd918a9ba3505c6a4888f1ba13e467c882d723d93ba661b91ef113a4a02a2cd0e71b9e372c64f908909ae46bc842907d286d422e83993fba1ce373c6df8dc71b9642247f691aea943439ca0b889b1a6a286ca50926327f641cca118c9f09ae4214845907d111e51647c38dcf1b7e371c6e58fed235e3b3c8dd8dcd1ee23e54857909723164d847745459a82e527487394a127f6327c26b908520fa223c69a908b284641cca2c8fd1142620c484e91411a92058c6908dbf1b8e4f5ca168f1b19d252c49d25459a1ce505ca50889b27f6327c26b908520fa41cc9318ab50692454c2d58e931b7e371ca1694f309124d647348f951ecd46eea0b92c1293a3f445098831213a45046a481631a424f5c8e491bb1e36243c9ce81e31ff13d9e3468f66a7f7505c73b907d210a327c26b54a1a1ce505c8de8d351c56226ca5090df27f6508c26b8fe91cee43146df8dc728764194a2c949d2582505c69a8fd1142620c484e902b1a9234742de8f33273a46ec6de8d7d208551668a99459134650e49b4947120b23262a2cd4171f0e226c8a98dcd1346) (ReplayFast.packedGroup 6 0x3fe46f98743249a227422f90d520da286c1698e811b56377486b93531e123d6c85790970022175c95c907ca757505c931902b2692439c92f906f27f6327c26b90851a364eaca0f90af19ba439c8de902b282e498c64f84d724be41bc9fd942f283e42bc7ad8dcf1b9646bc76790851b7e382c704905923ba3f9483e905308064cec7354cdda02a337487391bd1eb6346ca178dcf1b9646bc7678dbf29ea3a0c73d81b5298a3f9479693a11c5a3f1c7348e3f29ba50ac7c381a12259337669a907ca757439c8de902b2692346ca17925f20de4fec65a8dcf1b9646bc7678c9f09ae42146df8e8b29ea42347058e091ff241647f2881f1cd6448c58e91dd20fa4eac66e91bd282e346c65a8f0b29ea245c4d693b7252234fc7164cdd99ba4d4a69acd351d22520aa62ce0b1c1239ac8929052a3bb505ca7a91dc9a074d24873941724be41bc9fd8cb529ea3e8468194c521ce40ac9a492631a063e8492f906f27f632d46e78dcb285e46bc7678f9b193e135c84294f51b8e36fc74594912692498c8158e8721ce373c6e5942f235e3b3c5818f831a0634547d0925f20de4fec7cd8c9f09ae42146e38dbf1d16333c7d390ff20fa05846f9924d246a4cd4827802f02a2536c61f91e8a9234d64926889d21aa413c0a88551075a47a43988d6120fa473ca9d8fd5285643fc7328ef329215316a1194c529063c0c93a8fe91c5935867438aed1d09340e93190e726923e846e78dcb285e46bc7678c9f09ae38347048ff91a06439c9a4902b24c6505c92f90151ff241bc9fd8cb51b9e372ca1791af1d9e327c26b90851d1653d48468d1b283e46fc6b08fa7215e076c0a7935320fa0a34a1590ff036a3994841909a9a07508c6f98743249a117c83682d31f320bc487f814f1a05498e931902a9f7b3ef4a979482a2bf3a1c8738fd111da0f4c7418e7b1d16410c7ee824d210250ac1dd8e051cca457c96b8ee1112614b489a50c9a93a439ca0b8f331a2243249d290c32086520c6b794ae9bc7439ca4e8dbf1b8e3bac6f193a4a8af505c79f8d2128ad3516a0b91bd1a8a35049945539a93a54e2815d0e7293a40ac95b8ebb1b1a38247068e071b7e371ca1b9435235e336c6518ecf21be497c83794cb2906325c7758de3297e4a64a118f331c8d325e873949d1b7e497c8378c97287223b4a7a8e8b211a3a0c7058e0d1c123e6c9a9936126623f946fb93ff1c6e356c8214df7933637dc80a8edd112641b41698c432135532e8739417237a325ca1c88ed24be41bc4cd94f51d1642347418e7b1c0e38347048df71f36532c873949d19763c0c6df8c97287253d4745908d1d06382c7068e0924fe3e84164935326623f949ff8e371ab6410a93fd417293a344c6df8dc72876419493f8ea528da508caa48f331a66410aa65cff9202a4a64a65942326a63ccc68c93611dba224c00a906d1dda0b4c7408fa31d5645fc1dd8e6929b938de4cd94f51d1638347048df7146650ac4ac8e372136224c62185532009356ea4e90e71d0e36fc7f293ff1fa253d4745908d26a6325ca1c8e831cf637dc6ad8fdd049a4204a158f87077625647708e3720c6426c641801522b648f49b18dbd216643aa91ed1bd20b2508a998c8ed133637dc2088e6b28420c1c8ad9327266248f439289591ca1325e873949d24be41bc7038e0d1c123bfc79a94b1192e520c65d91d3282e527492f906f29623cd477f8cbb24fe48c4a0b8ff912fe51c28e9d2312029325ea4e8eff21a64a6464b9422a463344c88ad1152192410aa58d0e7151252c2815d0e7237a4adc75d8d8d1c1238347038dbf1b8e53d4a1b9435235e336c6518ecf21be40ac4cd925f20de48c48e990e724be41bc6df8dc729ea3a2c8468e091bee48fc7d081f5062e4d4ca168eff1b32364c87391d31b32371c92f906f1b7e48fc18b942d1dfe53d4745908d03ea4d4c7d08e091bee203c76d93912726501479e80af23c53b6e873941723a63a1c6e3925f20de36fc91f8317285a3bfca7a8e8b211a07d49a98fa11f963a0c73d8e071c1a38246fb8ff9253232f476d942328e2520c79c8fe922a24dcc78790631f7e3f94aa194dd1eea3b826c9d01527224e4ca028f3d015e478a918d42b246250ac4cd8dbf1b8e50ec8328c9f09ae53d47418e7b1c16381c7458e0d1c124e446c990e72582345c92f906f133642346fb8f5f27e240643a182c503ea0c5c22f90d5201a4d4ca16906d001e0edc00a90ed1dfe1c949c98fc9238e427c9a18c9d1b6249b48cd8d0f1f6e472a64ed085193a4d6c8e98e8721ce406444e9363133637dc3a1845f20da1c949739123201a413c7d082c5203e3e746d291e11d0e439c2a882c51ebe3efc09b94db23fe42bc2ae8b85247249b28f0d1e11e5e3f948bc925315de416c27394da9b27505ca11909b1c5a16f46ed918f1fa2364c8ba5231a02a4a646d89423246250b479c8e3f1c5948c64769230a687441c716501fa5ce523c80f905aa72336fc6e3943b20ca3a0c73d93909b33266c7068e091bee003c8ad93271b3236fc6e3943b20ca53d47418e7b1c163a2c7069391237a003c86a899b2032508c82c909b1b263f926ccd01505a6366480b53919f023df47ba94dd284639a48c7523f933636fc6e3943b20ca53d47058e071d1638347048df727e248fc8738e871c124fc4a118fcb13363a2c7068df71cd2)) (q (ReplayFast.packedGroup 6 0x526c7f6942f07d241cc8a08f332742426c7168fc71cd216f4a6e942b1f0e3e542b1921b1caa47e26afcdbf1b8e50d4a7a8dcb1d16373c6af941721ce3a1c73d8e831ffa439c7c18f5f1eb6382c6e58e071b9e3e54938926f1dae43549264ffda9ba304c7c18ad71d1653d48468dc71b7e3ff47cb909b20c60e5c89e847121aa413ca138a1b02a2536ca159121203a2fec8f44ffd9f063d7c7ad8e0b1c0e49bc86a924c9abf47bc767889d2936357c6c04cbfa82e498c8738c9f09ae507c8578e831cf6382c6e58e071b9e32fca7d8f191ffa505ca7a8fe11c593ff6a6e8ffd282e53d473b8e2c9ffb51347fe90d5249a3d3aa26d0e7293a3e540c48f871b7e371c74594f5211a34dc6e58dcf284641cc8a08fed2906378c8d78ce926a63b3c7e8936128a65494201933d1b9a426aa29cdc71b7e23b45818c9ba0e636129d5d02b282e327c26b90851cf63a0c97994f51a6e372c6e793ab2282347c7428c9b21ce527468f8e7b1d06514c7698f87289a405474594f5211a372c6e38dbf1b9e3f9ca4e8d1f1cf63a0ca298ed30fde513480a8cb925e630dc0da8c93192a3c2c6b98e6327ca49eca0b8d29186d398ea0b8e8b29ea4234a2b8e6328564f7c8314fe7a3de49a4767889d0dae38f48d7909b1fda4c4c8398f33274a52b47f38e331a3e3bbca5d4fe79fa250ac8a59352993741f4896944f0a0218442c38c9b1fce46bc93e8ecf2112354465c82f50cde34d47e793451f8e498c7c38c9f09ae53d47058e071d164774839909b16063ff4515932a9aa353747f08e2ca25b4d2417a8cb9237d35ce6b99416a8a7439ca0b949d289a405465c8d1f1b7e371c74594f5211a34dc3888e7b1d064bcc6e58dcf1f42513ca2985010c22161c64d8fe7235e41bc9a9927b1d9e42244e98aed27ca06d4785912d25224494a6e8d511b863cdc6b390430d624e72a26d44d293a4d2493190e7219241bc65c8d1f1a6e1c4464f84d71d0639ec6e58dcf1da6333c75290ff1b864e6c8398df318262a7417b8e29113a117cab292aaa89b46f46e78dcb289e46bc76781b51d1653d4846861126a6274c7d090c920de34dc38890b5224a370c82c90731f06439c7439417205637cc6e78dcb289e46bc76781b51d1642247d08c9f09ae4cd450d9121289944967058e09103e39ac8928eaaa7375274a0b8cf91e6655249cd91e5a08605648f24e3da1ce3a1c3a988651c794326a4e934924c63a1c87394171b9e372c6e38dbf1fda46bc7678c9f09ae514c66790ff02c206d468f8e7b1d063b4c3f78ea527f632e48648f9b1a6e1c44a1d8e0b1c0e3a2c7068e09216a0bc4a108dc321263d7c6f9924d113a413c9bd94db255a3edc68792889d0b40ac873949d1d0e34dc9d591411a3e327c26b90851b7e371c388943b29ea3a0c73d8dcb1d16373c7fc9359244a41f4742902b293a505c64f84d7210a489483e93591ff23a2ca7a908d1a6e1c4473d8e8325e6372c6e7906f19da324c64a8f0b196a43ec7d0944f0a0218442c391af26a649f493d8ecf13a62bb489694dd1e6e453c6b3904327fe3d0c6e193d3298a3c2494a50fba93a439c7fc906f19da347c69b87111d0639ec7058dcb1b9e382487d8ed31d4a41cc6e18a9d21864ef2742d3fb1fda514c65a91af21f63b4c7528ecf0fde06d47429263269206d43f78f9b193e135ca7a8e0b1b8e36fc7458e090822207c7358307224641246cd8b1d04ca43fc75589c123d246dc57680cb2856426c24c926a9d0b370c8498a9d249a2274827855121363a141cb8af723fd44b693194171b9e372c8d78ecf036a3a2ca7a908d193e135c7c3904d2136418c3a9912d215e3c1c1149274a187227422f92ab224639aa676d49d1a3e34dc38894f51d0639ec7058dcb1d16373c7048c37211247bc8d78535289e3b4c7528f871b86426ca28c85724a54896a0b949d21ce3a1c7fc8d1f1a6e1c446df8dc7286a3a0c73d8e0b1b963a2c6e78e09244a41bca2893491a3e3a2ca7a908d196a47748398fd519da4d4aa28cc37211247bc9349451235e227429a9099289e430ca5b93ed1da641cc6e18f2705ee494c9de8c4d1c794896873949d2692498ca0b8ff91a3e36fc6e38e8b29ea423464f84d71d0639ec9fd94531e1632d484b91bf244a3b4c8e7925b215e3edc51389ad1f0e0624a158f1926a64a446fc8a1324ea351c77090629fab40aca0b934924c63e0c7af8c9f09ae425c8578f5b196a42149ac8ff91c16381c1468fd51d0250047cb90409d0340aca0b8c9f09ae42149ac8e8b29ea423484d9063111e49d47918dd128563bcc935902526254eaea0b926321ce3a1c8158c9f09ae421474594f5211a3a0c73d8e0b1b96381c6e78e0d1c12497ca17906f235e4fec7678d032756508c7c18b031d024ac4743902b282e439c9a4926324be373c6e5942f235e3b3c9d594231d0234545818f8320de4fec65a8c9f09ae421474594f5211a37cc9269335113a413c50d8551224242bca5194171d0e439c9318c9f09ae3e0c5818e8b1be64cd450d9121215e507c9fd54a3a6b235849a99173290605ac4bd91b710a62eeca51942aa56341f484b90af1eb637cc3a1924d27fa227422f95251dbe41b49a992b12706418a69ad34921ce34d49fd4d6193a63582740d263282e40ac9cb8b0320de4fec64f84d7210a3a2ca7a908d1b8e3a0c73d8e0d1c12) (q (ReplayFast.packedGroup 6 0x440696087531f0e073c29a83c1145219d48808dcd1f6e3a3aa6dd42b29b6428c8fc81a1202a34446a250cba4c640ac87391bd1a9e327c26b90851f4a41f4a8790ef215e2b5ca928dc71b7e3ff47f6906f285e3a2ca7a908d1a6e1c44a1a8e831cf6372c6e78c37211247bc7a7949b039e222c1e088c50bb2432ca0b8e8b29ea426c56b8563124247f4a6d8fad2a61432ea158d1d21964b048cc92caa1974d4c3b2810922423dfc7bc8f872196370ca6e920b1cbe1a3480a51c9a58247246bb90569f4b498ca0b90e725823a1ca4e8c9f09ae43bc8578f5b1ffa50bc74594f5211a34dc7418e7b1c16372c7038dcf1f4a4d941038fe11cee426c7948f4929ba30dc8218f87031247bc76b888b0cea49c46e68de51fa246ec6e293532a86511caa491409f4b53d47165525a056327c26b908529ea54948739263198a327c26b90ef215e39ec7418e6929ba3e540c48f871f8e3e947ad8ffd285e3a2ca7a908d1ec2426c8318d4f1a8616f4a15950f25c630dc1cb8cbd29b6428c8fc8fb717f606849a990150a0a154c7e087e91aa6410c2d589a327f2527469b87111b7e371ca1d8fd1280a40c48a053f9a9a619d49fc5525a0fa1f5471654db9eb639ec74194dd1f0e062474594f51f2a426c97194db1b8e36fc50d8151113644849fc9405142647a2a87cdbf1b8e50d46e58dcf2a1d43be87394171ffa371c6df8fed286a53d46e58e8b1b9e426c71690ef2a4a3eec7af8f651eda3dbc839950f282e39ec7418e6929ba1fbc7e392e3283e30da7ddd41721ce53d471690ef1f8e31fc745909b1c423eec6e38dbf1ffa3fb47418e7b1b96373c6ef941721ce53d471690ef1f8e3a2c84d8e211f76371c6df8ffd1fda50d47418e7b1b96373c7c6941f282d3e3661b908923de3b5ca4d889d07820f7c2b18e0507d240a48398e6929ba1fbc8fe8f8d1cca42826efd42b284e16f4a6e90730fde304c6ef889d08be435482792a32556448c9748a1b113615441cb8de12201377e6df8dc7286a372c6e78ddf22b55496873902b282e53d471690ef1f8e3d346e38dbf1ffa3fb464f84d7210a41f49b29073283e408e6df8dc7286a372c6e78c37211247bc811949aa143439c6df8dc7286a372c7038dcf1c1a30dc8449319293638146d8926caa1f0fa40da950e9c033124821515b9b02543a71dca131c75466669b8fd11dd646648a05447a1ce50bc69b8dc71b7e38247d0944722823dfc8b151e79b7e381c70691e69ffb53d47fe8e2c9bd34504a114ffd9b9e372c8d790891d9e462c7048ffd1bd22b5c8ad941708e234dc6868e011bfa381465f942b1e3e3cfc7fd91410b7a508a8add15b062e3dfc8b190a12825456e8c58dcf1b9646bc76790891ffa37a48ad941725822b5c7ad8e8b29ea426c6a7908d1d0639ec82394dd1f0e54943a9935329b650ac68e85bd21da4b2a8adce8b29ea426c6af839715ae34dca1191411e7e32fc6898d21202a50ac2fa8db112423fd26f4d02b282e373c6e591af2112327c26b90851a6e41f473b8de91a1a38046fe8cbf28463cfc8a04de9a056505c74594f5211a373c6e591af1d9e39ec7418c9f09ae421483e8fe129ba54949a98f9503123e1c7ad88ed1bd2320c00a8eed241a368c607943d22b537a681594171d1653d48468dcf1b9646bc7678e7b1d06327c26b908520fa3f84a6e952526a63e540c48f871eb6426c4768de9062e405ca0b8e871d1653d484693531cf63a0c7f094dd1f2a06247c38dcf1b9646bc8448e771eb6426c7678d371c16381c7068e091436100c9fe9327267a4cfca118dcd2282471479f852d197e486c6898e572079405e9068da31b3a303c8ad943d0cea17646e69017238937a67c388ed1c16381c8fb81cf255e37a44cd923aa2b7505c662902b193e135c842907d0a3e39ec7418fe129ba3e5474594f52136373c6e591af211211c46a78cbd1d9e383470490150a0a4e0c7e094d30c3554967ca8f871eb623b47058e070eca549450d81cf22b64abc6f28de91ab93ff693194171b9e372c8d79089193e135ca0f90ae997f4eac65f52e39b8e47bc49181cf0cea483490d85ab13464f127b0d0e71eb6382c6e58e071b9e3d849718ed724e132fe931902b282e327c26b908529ea507c8578cbf20fa357c7fe8f271ef23e1c716941721ce52749148e7b1d06537465e8dbf1b8e34dc388943b08e2411c7a292752846424c8398ffb1e223c0c8a08dc329063b4c12d8ce919ca169c8384ffda056498ca0b8c9f09ae507c8579085197e41f46af8e8b29ea42347418e7b1b8e36fc7fe8f971f2a426c83194dd289a411c64d4ffda4c640ac8739417237a527464f84d7210a32fc83e941f215e357c7fe81b515ae32f474594f5211a34dc7418e7b1b8e36fc971909b20c60e5ca2684712316361493a942f20e63c6478191412742411c71f90991f8e5374a158ce91fa23bac9fc935311362fec7d952e3836a2b5c7ad8e0b1c0e3d845c28edf24e243c40e792e302b6483485b9218a89b40ac9319417237a327c26b941f215e421465f907d1abe3ff456b8f5b197a3a2ca7a908d1d0639ec710906308e249d47918f191e063fec7e394db285638fc55c944d29b9536e1cb81b50ac647e42a880f520ee3ffc83d920d1b3a45627fed0e7237a2b5c6df8dc7286a53d469b8e831cf6372c7458dcf23de3b3c1e08675235e) (ReplayFast.packedGroup 6 0x505c6ac8c9f09ae3a0c73d8fb7034218e4a1590ff1a9643b4821897123813c66826909b20c61d4c78c8fad045247f461b91ef07813c669cb926321ce3a2ca7a87ef193e426c3a98f191e36372c6e79259221a3ee45998e930b7647e4a898551181e4bdaa89d4f51d16426c3a985ab23f2544c9004ca3916e42bc8e58f951a923d8483151e9a1361d4c8f4902b1cf63a0ca6e87ef193e135c8428ffd26b238246eb902b1d0e505c6fa8e7b1d06537464f84d7210a4d647fc8e8b29ea42346e38dbf1c12413484d90630ea6328c61b8397188647e42a8904f25de4414a2a93931fa2550c6a48ddb231a326a8f4ce3102a2226c1db91e91b6233ac8f783c10dae47e49358e55238a454a648d09b20561fbc64f84d7210a3ff49ac8e831cf63834704875319220e5c62194090aa20f0407a907725de4cf499f8ddd23ee3dc46e6921b1c9e1c946fa8df9238932468738d370e22372c6e38dbf1b9e47bc76781cf113a19d48d791f726263fb47b8906f20e6486c79689a31b854f1673d8e8329ba1fbc74594f5211a4d4c64f84d7210a3ff49ac8ff91a6e38249e28e21072e310c83194090aa203d482792ef220a41ec99f924d1ac650ac648902b282e3f4474594f5211a4d4c64f84d7210a3ff49ac8ff91d0639ec6e38dbf1c1250ac8e28d491bb637d46eb907322c636147d0918c992343b468b8ddb20e6508c6f18c9122814f16a7a8e8b213539668f78923039e14d41e086752812426c72c8e550b7645e490d93c51ee24832a5cd4f51d1652e271ed02b21ce39ec74194dd193e135c8428ffd26b23a2ca7a908d1b96373c1f481b52a1e49a47428e3d2342426c65190629c63439c6e58dcf214638c47a74ca3a1ce3a1c6fa8ff91b7e371ca1a8ca31cf63a0c9798dcb1b9e38248f78ecf113a222c8d7949b26264e4c7f690732a8616f4a0a4ffda4c6505c64f84d71ffa34046d190af2742507c61b53a1a4c6439c96093a1193e135c7fe8d011b4642bc74594f5211a372c6e38dbf1b9e38248f78ecf111646bc7f68f25282e4d246ac8dcb1b9e3b3c8d791ef111632e47418e7b1c122cac8b985d7213233d46fa942b27263f44a028a9523853c969a98b51210e3c949c78d0d1bf6380c7e89073285639a4a6451298aa644a29d0d41724c6327c26b8ffd1a02368c8578d3727563cfc8a0925f20de507c9fd4d01a37a34dc7418e7b1e4e3e0c7bf8f87275653746808f3f2282508c73493a09b4753d47458da31c42426a6d1d0e72056505c7ad8ffd193e135c8428e8b29ea423469b8e831cf6382c6e58e071b9e426c8318da323de3d3c767888b0cea46bca1794fb21ce46f46e58dcf1b463b3c8d78dc71b7e3fb48f7889d1d1653d4846906321363ff473d8e832052439c8de8ad71b8e36fc6e58dcf1d9e46bc7f6906f23de19d430d8f4f1eb634dc3888e0b1c0e38347048f950ea64b8c90d926f1826395c4d18e4f1bca41cc6e1905911f540a6a6e9029282e11c4823942720e650ac6ff9510a05340a46868df3211639a479d93a0a05340a48de8e7b1d06537468d8e691e764e82814d08b03d240a2a7dd07d040e3f84a7d94dd03123e546e6926f23763d7c6f293532116511c68d912c9b4740aca0b8e8b29ea42348318d4f2136327c26b90851d0639ec61b847129f641f46d18fc70ea64f5c7a294dc9b473314a0b8da321464c9c86a8e8b29ea42348318c3708e2353c84d8ffd19723e6c69b8dbf15ae06d41cb913d23fe47e41a68fb7202a3d5c2828fc122424d247fe8d15036a2b5c7ad8cb91bca3dbc66781cf163a534c607948f1f3246b2890d121282e11c47ad8ffd1a6e3a0c73d8e0b1c0e383470481cf08064abc8018f291f2a3feca6e8ab9208e50ac83994231bf243248a093330c2e4e4a890d121199e3e846fa92892282340a6d1d02b186e327c26b908514360d2455a889b1b4637ac7b790ef20fa06d466292631d1653d48469063186e11c46a7909b1eb63ff465c8c9f09ae2b5c9068c0f1b72486490a834d1f821414a8681db21fe420ca154da3a82e40ac42a8a1b1d1653d48469063186e11c484d8f5b193e135c8428e831cf6382c7038e0d1c1249bc7948f951ff6537455c8fe1285641f456b81b5072e483440f8da31b3a303c9e085531bf24c7c5078724a9f7505c7438e8b29ea42348318ffd1d0639ec7048fe129f653747918f1d1f2a37449d590ef2856550c0038e032925333e9a49263188606d456b8f5b1ffa327c26b8e0d1c1244849068fa11b3a333c392866721fd43bea0b8e871d1653d4846906321363ff47418e7b1fc253eca6e8f231e3a06246e68dd12a864eaa7fed2632056505c8738c9f09ae4214a7a8e831cf6372c6e38dbf1d16373c7048ffd1fda43bc8578fa520e63d7c7c195252136408c8738f831ebe3d6c7058dcb1c0e373c7ca8b3f21e249bc93490d528a64e1a811d4dd1fc241f456b950f03d2408c2388d5f284e37eca159029113a435482792ab1436003c2a88a2b28264e4c87590cd0c2e479aa92d4f51c593e96a7a8e2d24c640aca0b8c9f09ae42147d2907d2a1e43bc8578ad72a4a33e47ad94f51d0639ec7458d4f2136432c65e8471208e4f5ca6e8f1b1e3e3ca47a48f870ea6410c971839729b63d6c3a98ad71f0e4b8c1cb8e8b29ea42347058e071a3a32fc88092af1bca47247db873f23f24d4c2a89105281d)))) (q (q (ReplayFast.packedGroup 6 0x38dc8af553b801e226c74d908b20e63fb48d78ecf2a7638eca158fb1228237d4843553ba9ea3a2c73352f1a876370c8618e8d211641cc7f691af1d9e444c735881f231614d49788cb5212e23fc857953b1eb63e5487f943d178e12e41c592049f3f40ac8738c9f09ae42149cb907d1ffa4d647cf8dbf1b8e372c6e7925f285e5124a11906f235e37cc74d93fb26da3b3ca208fd5291a40346c2801528053a366f982f71d363a32861d0e71c16372c6e78e09218550ee81590e7193e135c842939720fa3ff49ac8dbf1b8e50ec6e58dcf20de424c9fd8fed1faa46bc9b091f51b093a6ea7a8e8b1d35399e84d8e671d1653d4846909b20c637347948dd09ccf14b4a154edfa056439c93194171b9e372c7a78c37193e135c842939720fa3ff49ac8e0b1c0e383476f8e67215e36c484b918aa0cb40ac8738d371ffa3fe4aa083bb1f0e327c26b9085272e41f49ac8e8b29ea42346e58dcf1c12419486a90491e9e49348a58c3720e650ac7d891411bea421c63d8fdb23da3ca47c98dd120c54196a7a8e8b1bce426a7d8d02b293a327c26b9085272e41f47fe93591ff2371c6df8f3f1d4a48949ff8fa11b0a28cc8af5397a056498c9cb8c9f09ae42147fe93591ff23e7c74594f5211a34dc3888e7b1d064bcc6df8dc72876382c7048fb120ca3f144e98aed1cb246847fe8ff91c7a40aca4e8fcf20ca274c64f84d7210a3ff49ac8ff91b7e371ca1a8d371d0639ec6e58dcf26164cd4a878e5920ca274c7048df516a2421c69391ef1115543e8a08f3f1a263b4c9d58fa12a1e44948f78ecf1906527ca4d5335a1ce3a1c9858e5920ca34dc3888dbf1b8e50ec6e58e8b1b9e38246b08df5266a40ac8738e5920ca327c26b90851ffa4d646e58dcf1c1237d45a89087001e222c63d90a3254e3fdc7768f4f24c639cc79889d309ae06d477b8eab215e303c6d28f471d265024322893329bd4cd68438dc3001e424c99a8f4ea3435374a5c91a1186e06d4826909b20c60e5c7189409060e2ad437b855101ea39ac827907b249a49aca1595472616424c6e19027215e3d347838229244e3f04aa0920b1f422d447529140a34340ac87391bd2972327c26b908526b23fe474594f5211a34dc3888e0b1b96371c6df8dcf1c1247bc9348ecf113a14d436b91a1235e426c8318fed262649ac8379073285616f472d94511b855506a4e8fd110624ffc8a050278d1a409aaa3d4171a923fe468b85bd2a8d3586815949d21ce3f3c64f84d7210a3ff49ac8ff91a6e1c446df8dc728763a0c73d8dcb1b9e450479f8d131da642049d58fa11b8641bc8498fed1b0a46bc8facdb123ea3b3a985d02b21ce39648328c9f09ae42147fe93591b963a2c6e7942f284646bc609930b1d9e227482785511ac14206a4e8fcf1d0639ec8404e59a93a3ff47fc8dbf1b8e34dc388943b1d0639ec7c18f7f1ef23e1ca6e8e591cf63a0c7c3954129b9396684994231b864504840d14f27fe3f767ee9080a0cb46f47fe8ff91b7e371ca1d90651d1653d48468d371d0639ec9a98e591e4e3e0c7bf8f791f0e53748ec8e691a2245fc8c780d12a72450272cd02b21ce3a1c93193491d1653d48469353193e135c8428ffd26b23fe47cf8dbf1b8e50ec8328d370e22382c7048e5922f230dc0da95411c023cdc7988dd7249a37cc3a18e3508be4d1c8918e6b290e370c8a0906f22623fb46c28fa11a62345465a90ff177654b26ebd02b24c64d240da8c37193e135c8428ffd26b23fe46df8dc71a6e1c44a1d8e0b1c1241cc84994232282370c6eb8e6b103e10446c283072246345465a8d9b089e43fcaa28bbb13823e848db4e01a056498c74594f5211a4d4c72c8e0122f206d464f84d7210a3ff49ac921d1f8e475c74594f5211a35047b09062a3af475c7df8a9510b642bc7498f5b069a26d460790b123fd475e8158e731f8e327c26b908526b253d474591d7213638b47e6839718862ae4a1585532816358a90ed4f51c5a39cc72c8e8b29ea42349a98f45243a39cc9318e8b29ea42349a98e5922f2426c62183971e8a06d464f84d71d06371c7df8a951422216c85791f31d263d6c7e68c0f241a286c58e8d9b212a4b949c69220a43b35d490e51d9a93a36fc6e38d370e2250ec84994231b8654cc8a04e01966e38027b0d263193e135c7948f471ec242ba6bacd751c0155067fe8e3d1ff145e687391bd24c639cc7fe8ff91a6e1c44a7a8c9f1c16372c6e38dbf1b9e38248f78ecf113a14d48d78fed20de45e48de8ffd1ff2304caa09072a2f34c2c8398e691e7634448bf8e5b1c5a3e8c6e18eb11e8a014c8bc8e931f9a216c8ec530ba9ea3a2c9858b2f213538f68de95419cd2550272cd3491d1653d484693531ffa3fe46e58dcf1cb206d4a878e3d1d9e341c69291af22c2426272cd02b1cf63a0ca6e94b90fde327c26b90851ffa4d64a7a8e0b1b8e3a2c7048e592056505c61b93c51cf63a0ca6e8e8b29ea42349a98f151c7a32448158fa11cf63a0ca6e87ef1d1653d48469353193e135c8428ffd26b2371c6df91e92056498c9608c9f09ae42147fe93591ff23a2ca7a908d1d0639ec7db81a10c7250ac87f90ed1a2e328c931902b1ab239ec7418c9f09ae42147fe9359034250ac876863921fe3edc78c811313a254f48214f19a0563c6c3f78c9f09ae42147fe93591d1653d48468f1924c6) (q (ReplayFast.packedGroup 6 0x39dc7f4907d1cd25374a5c8f3b237a40aca0b90e7293a327c26b908529ea38b473b907d1cf63a0c73494dd29723fa464a8c931d16426c7438cf9272e4bcc69b8dcb1b9e50e479c90591dfe51c47f78e3f1a0e32f465d8d4128564d6494a8df91ac64f9c1d6927b1ffe4bdc869934722824472a1cd02b21ce46f4a0b8c9f09ae4214a7a8e2d1cee41f473d8e831cd25374a5c8e8b21363a1c9cb8dbf1b8e34dc3888e0b1b96373c7049439285a53648a0906f235e3ccc767839720b2519471f8dc31f4650ac7bd89a324a60c1c2a993369e773fe480a8f1b197a50aca3894d9235e37e42a98d631d9e0eb462192ef11f539a68de8e691e763fbc8234e87a37a3a0c73d8e871e4e3e04a6e8e691fde411a743ce8721ce505c8158ffd202a327c26b908529ea3a0c73d8dcb1d16373c84d8e2d1e3650ac7018e65208e5374aa18f7f0a5a003c8248f4f1d6630dc0d08e7720f9411ea0b902b1e3650aca7a8e2d1d16426c80a8ff9193e135c8428fe1208e41f461b8921034247bc36b926a9e3746f4a7a8e2d1ff216f471f94171a9e4e5c6e58dc71b7e373c78d8f3927ae536423892be9ffb505c9cb8d370e2253d47418e7b1c163a2c6e78e091ffa3b3c8448e3d1e363cec79c8f2d29ba510c8378dc3213638b40418fe924a6448c2278f7f2a8e16f47fd4e3d9c7a3a1c8de90e7282e40ac6e78ffd211253d47168fe9193e135c84291dd20fa3b3c745909b23b24e5c6df8dc71a6e1c447418e7b1c163824a6e94b91f3e46f4a7a8e2d2246113c71f8f7e9f3f3e7c2de942b2a86416492a8fa324a6370c837942d287e51c48c58cbd25253e7e8de8fee9eff3a1c704942b2a863dfa8ecd1bd1d0e4e5ca7a8dc71b7e3824a6c8f3923b13ff68de8e87272e53d46e58dc71b7e38248d794d91e72476671e8fef23b238b42de91232856550c2278f7f9c064e4a8ecd0e7237a371c9cb8dbf29b23ce47f6906f1a6e1c44a7a8e831cf6382c7458e091c7a416492a94dd1b86426c7d19252a3bb46f49cb94f51b96371c6df8dcf23ba42248d794d91e723fbc3ea8e2ca72f40ac8738c9f09ae421469b8dcb1b9e4e5c83e91d923ba42248d7942f1efe40aca4e8ffd1cf63a0ca7a8ff9193e135c842939720fa3a2c8468f9f26a64d0ca158df923b2477461b91ef1116372c6e79089235e511c6888f331dd64e927bfd1411efe40ac8de8c9f09ae42149cb907d1ffa3fe48ec91dd186e47bc4458e7b1d0653d4745908d1f3e4d4c9a1942b1bf238249c98d97280947668ec8f7f2056458c873902b1b8e36fc7398fed1b023ff473d8e8329ea3fe464f84d7210a4e5c83e8e8b211a3e7c9a99343285637e47068e09001e222c9938edf2136418c6219382a2c73ff473d8e8329ea3fe464f84d7210a4e5c83e8e8b211a3e7c9a99343285637e4704916320564d247398d81186e3a2ca7a908d1f3e4d4c64f84d7210a4e5c83e8ffd1ff2371c6df8fa1062e361468a8a27196a46fa8ecd02b1b7e371c8ec902b2692439c7398d81186e3ff473d8e8329ea36fc6e38ff9193e135c842939720fa3a2c8468f9f26a64d0ca158df926b239947038e0d1ebe4934779889d209e4ab41d68cc11b624f546c28d15206e3b34a4151d9a84639cc6c08e8b29ea42347cf9353193e135c8428ffd26b23fe469b914123b23cfc88993ab1b0939ce8159263293a39cc6c08ffd1cf63a0ca7a8ff9193e135c842939720fa3a2c8468f9f26a64d0ca158df91a6e1c44704906f20e6497c7c1924d160643548618a1b001e370c9ae953322824e4c7e894051e623e2c7164d81a056439c9a48ffd1cf63a0ca7a8dbf1b8e50d47fc8c9f09ae42149cb907d1d1642347cf9353268650ac6e58dcf23de3b3c44e91af1fda41cc7798d812936345477794609f3f439c9cb8ffd1b7e371ca1a8d371b96373c7048f9f2876497c762902b21ce505c7cf943b24be39ec7418f8729ba327c26b9085272e41f47fe93591d1653d48468dc71b7e382461b8d612056505c931949d186e3e7ca1d925f1f0e327c26b9085272e41f47fe93591ff234dc7418e7b1c16371c6df8e091ef2430c8898e6b103e49348919073163a361468a9097215e3d6c146920f1f422d4476991409ac335847bf8df5210e003c44590d5249a41cc7f68edf2136418c4db8f45111e522c9eb942b1a1e27bc61191289d8b47bc7678ec517a6222c8d7917d1fda41cc7c18a03210e526c8a08f3f1d093b168738f9f2876497c73d8e831f0e53746e58dc71b7e373c70491ef1d9e227444591af1fda41cc7c18df31d8a421c17b8d609f3f40ac8de8e7b1d063e1ca6e8c9f09ae42149cb907d1ffa365c7fc4f87a056439c8de8c9f09ae42149cb907d1ffa3fe469b871129ea382c6e58e8b1b9e38247c38f9f23ba30dc9fd91ef1e9e14d484d8de71c9a494c67b906e9f3f40ac87394172692498c1dd8c9f09ae42149cb907d1ffa4d647fc8dbf1b8e34dc3888e0b1b96373c7048f9f25e240ac87383bb1f0e327c26b9085272e41f47fe8ff91b7e371c69b8dcb1b9e3824aa090652a7640ac873949d20ca34dc7fe8ff92a823e1c64f84d7210a4e5c83e93591b96371c6df8dcf21aa3d3c92690731fda489481590e71b9e372c7a78c3707763e1c64f84d7210a4e5c83e94f51d1638246fa9087111631ec7ed8edf1ccd48968a08f3f1d4a48949ff8fa11b0a) (ReplayFast.packedGroup 6 0x372c6e78d1f282e40ac64a8f4f237a327c26b90851b7e371ca1a94f51b96381c7458dcf1c1a53cc92e907d1b0a40bc8398ecf1ebe18346f98743201a426a68fd42d29b241bc83991af23163b3c68f93011f4e41f46b98ec7194e52dc6e181df1be653d4745909b21ce46f46df8dc7272e50b48398dcf1b9653648d78ecf0c1a3d7c7038e0d2019467e61b9089211647bc8d7949b113a53646ea8e9b2502426a980cf4f272e371c6df85010b0e329c763500d872e07a4822889d209e40349808551233e305c414926c9e9f46f469b8f4f284645046fa8e8b29ea426c87394172056373c6e58dc71b7e46f47a790731fda46bc7679397285a422c64f84d7210a3a2ca7a908d1c1a382471090631a4636148ae94172056439c6df91bd1e9e41cc6e38e8b29ea423471090631a4636146e78dcb1fda46bc7678c9f09ae42149cb942d1a6e422c7c094f320fa1c6c2388cbd1c0650ac6a494232282266c85a92d1282e40ac8738dcf1b96371c6df91bd1e9e41cc7f691af1d9e310c74594f5211a38848318d231b0a266c64f84d7210a4e5ca16908b1f0253cc83e8e7b1d06380ca158471284e5374a5c8e0d1c12224c00a906d1fb6393c39252d1a5a23314960873f0a0a3e243f49042a5a34d4c0fa92d0a2bb3fe480a94f31336310c83e82d322ba4d1a7c0d0e7282e40ac6df91bd1e9e41cc6e38e8b29ea423471090631a4636146e78dcb1fda46bc7678d3728464504701942b193e135c8428e831cf638249ac8db11f02439c8158dcf1b96371c6df91bd20e63fb48d78ecf1886266c64f84d7210a4d6474594f5211a3884831908b1c1a38247d6888f20fa1c6c1cb85f5268e224c00a906d21661c94724919e9f03509ca6e8f81220e36c4621899b272e382c6e38e090e360e5c2fa93472972224c7fa912325ba523c41a92532265441e83e910726a60f4c0fa8d8f210d348e87394172692380ca158d491b7e371c9cb91bd1e9e41cca16908b1e16348c65a943f08e23fe4a97945e9e9f40aca0b8e0328564e5c64f84d7210a3a2ca7a908d1a6e3a0c73d8dc71b7e38247a78dfb186e37cc9c98e2120c6497c8a08f7d28ba403481f913d1d3641f4a4594dca4bf439c815934924c63a2ca7a908d1c42418c5158c37272e327c26b908524be50bc88e906f23163eb4238888f19563ef47fc907d1eaa18341cb81e9217d4e4e74594f5213537ee8738f4f272e34dc6e58dc71b7e373c70493191d9e46bca1791411efa37eca2e4f4fa1ce380c74594f51cf63a0c69b8dcb1b9e38246fe8f4f2056505c701942b193e135c8428e8b29ea42347418e7b186e4e4c74d94dd238e38840f49063291641f28e3d4f51d16426a9c9c2c51bfa380ca7a8e8b1dba4114515909a9e9f47bc7a78ecf113a222c2ec91af285e45047be9393210e471c74d9385104a38ac84d4edda8563a2ca7a909b20563a2ca7a908d1c42418c515900d002a435444d845f20da0b1461b8dfd193e135c8428e831cf6381c7068e092532266c3928e4f26b24d1c76e907d220e4d4a727d2632582505c8158c9f09ae199c87f8e4f1a2e3a2ca7a908d1c42418c8428e831cf611c455394fd284e43b49608fc90aa639e484e50ed9fa243b4a6e907d292a454a701d4f51d1638347048e0321363f2c7798553165e4c4c7f993b113364e9a7f9d02b193e135c8428ff326b23a2ca7a8fcb1de6380c71693971b7e371c69b8e09186e11c488e91411efa40ea989d0e71d1653d47e58ef3213634dc6e58dcf23de3b3c44e91af26265224a174ff3a1ce40ac74594f51f963bcc7018e2d21364e5c64f84d7210a34dc6e58dcf1cca3fcc8738f5f272e372c6e38dbf1c0e373c7068e091efa39dc9cb8dc71b7e381c7068e09255939de81f8e769fe7450492f942f20de46bc9fd8ecf1fe64474447907d1cfa40946b14ff393363fca7e5d4f51c0638b4745909b1f9646f469b8e831cf641cca119141280a439c8158dcf1b96371c6df91bd20e63fb48d78ecf272e50b48458c9f09ae42147068e091e8a37a4684907d22b240ac8738dc71b7e46f48398c9f09ae42148459397285a342483e8f451bd24654873902b193e135c84291bd1b7e371c845939720e650b4684907d0342373c6e58fed235e3b3c1cb8f451bd238347048fad1886154c6b183ad159e4bbc85987251b2a467a8cad0e7282e06846e78dcb1b8e36fc8de90731fda46bc767908b272e50b4a1f91951b0945667de8c430aa6361438d856313361c94836889305064562a02d4dd280a3e042968f7f001e41249938dff1cca154c9284dffa1ce373c6e58dc71b7e3fb48d78ecf1c1a38247de8c430aa61c944cd8d84a41306848cacd63232a4822684d4171e8a3bfc44789b71a1137a681594171dfe3f1c490907d111e3422701d1bd1a6e380c6ff8de89f7b40aca0b934921ce327c26b908526b240546df8dc7272e50b47de93fa9cef4c6473b926ca0774c1c81d52ad913a40349568e779b625172743ca33049a410a8ded0e7237a3a1c9cb8dbf1b8e50d469b8dcb1b9e39dc84491af285e53648a0904728c63a8484c8ccb199a442a823ce77186e47bc36b861b00f63a2ca7a909b1d0639ec6e38e0d1c1240548238f1b29ba50ac6fc85530a5a02b473a926b08124e2a73bd02b282e53d47168e8b21364e5c64f84d7210a36fc6e38e831cf6372c6e78e0d1c12))) (q (ReplayFast.packedGroup 5 0x42149ac8e8b29ea423471090631a9e3d3c6898f0d1e7e30dc65e929102b23f74a2090e71c16154c8de8dcb1b9e3834704904f25de4bdc6ff8c4320e61c946ca9044a88317bc62d85532882505c8159263198a52747059015193e135c84293591d1653d48468e2120c6353c7a78d131e1a3cfc61b8cbd252205647ee8f8508e2310c7d593971a6e1c447418dc71b7e3834704928108be4354891906d02a21c944cd8da11b3a0bc491192ed21fe54347e085ab1d624ecca9993ff26a63f446f385db24254a0670590151e9e34dc3888e831cf64a049de8dc2a8835104837845f20da37faa58d073285a52c4ab44fdda93a3d3c70590151a263a0c73d94dd229e3f7483c4e0ba82e40ac8738f4f193e135c84294f51d0639ec6e58e8b1b9e382c8cf8d0d1a2634847fc942b213638b493594dd1fc241f449092091cea41ec934526ba9ea3d3c8cf8d212856382c745909b101e420493590e71e9e467c690942b21023a2ca7a8e0b1a1a426c4078db11f564e5c6df8dc71b96373c1d690491ffe4bd497b8e4b24824d1c6f3519fa93a3d3c8cf8f351c1636c48de8e8b29ea42347418e7b1c0e38346f190e7293a3d3c8cf8f351c1636c47418e7b1b96381c6e78e0d1ebe37f498c8e0b1c0e383470492991c160b148cf8db11e9e34dc3888e831cf6266c6ec8fa12962455c8378f771f0a370a6ecd49d1e9e467c79a8e0b1d0639ec6ec8ed3295a3f4474d919728554c6698c8ecf24da46bc732942b2a3a2a245c990989bc741cc6f194b126a63b4ca5693a507a650ac7e88e651c0a420477183ad20924be47b28f6f2136412c2ed8de6a10353d4745852d2135370e6e1908129b9467e873949d1c1636c47a791bd272e36fc6e38d370e223a0c73d8dcb1b9e50b4a6c906f20e646bc767919f21ce373c6e58dc7272e36fca6c91af1d9e382c8de942d20e637f47af8db11c0e383474d9441113a491476e519fa9ba467c68990811da6370c7d08f7722ad467e8738dcf1b96371c9cb8dbf29b246bc76791bd285a41cc7038e0d1c124a62705d0e7293a3d3c8de93971b7e371c69b871129ea3a0c73d8e0b1b963a2c6e78e09233e3fe46898df3282e52748cf8ff9286a3d3c6898eff1e6a4974750918b213232ec5c99114a86b3d3c8de93971b7e371ca1a8d370e223a0c73d8dcb1b9e30dc84493fb211647bc8d7949b20de2274a6c944f1baa3a347528dc29be750b4a6c906f20e646bc8c58df31d9e4c043a18ed31d4a3a6c7c28dc32882117c89192532135467e7a791bd272e36fc6e3943529ea3a0c73d8dcb1d16373c8cf90e7205652749a48f4f237a4e5c64f84d7210a36fc6e38d370e22) (q (ReplayFast.packedGroup 3 0x405468991bd272e36fc6e3942b1a9a515c0ac8393273a4b048158e0b202a327c26b908526b2373c6e594e9235e42247858f4f197a515c1c98d4d282e344c7e394b920ae243c83e539da73a3a1c7a7539da73a472c79a81db285a462c8398edd2761505e815949d282e327c26b90851c164d646e78dcb29d246bc8448cbd1e163d3c80a8d131e7e3a0c73d94dd1fba453c8f254e9a056327c26b90851c164d6480a8f4f272e371c6df94e929b14236815941721ce527464f84d7210a382c9ac8e8b29ea423471090631a9e3c347a790151a263cfc8de93971b7e371c61b8cbd25220564a5894172056382c80a8c9f09ae) (ReplayFast.packedGroup 1 0x40ac6fc94172102373c6e594e9235e3b3ca7a908d1d16426a815d02b293a4b048738c9f09ae421470593591b9e372ca7491af211232f47858ecf1e9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80080000000000000000440000000000400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80080000000000000000440000000000400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6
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
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j6.mpr trivial)
  exact peel_all [8,34,58,102,106,175,187] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b51,b53,b87,b93]) rfl
