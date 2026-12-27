import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55417431)) (leaf 4440461)) (.fork (.fork (leaf 57056031) (leaf 130306155323469)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1158785629216065251710269030484)) (leaf 443509318355)) (.fork (.fork (leaf 35737416622125) (leaf 1129071441495734758279226654792)) (leaf 140204310323415)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 140204578791547)) (leaf 4301323)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 57219891)) (leaf 5218911))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 40266702889)) (leaf 140200686117039)) (.fork (leaf 105015642808479) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 132506789404873)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 30239724216359)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 43891023967)) (leaf 45631544647683)) (.fork (.fork (leaf 4522497) (leaf 138003542139035)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 475188568873)) (leaf 132505178546321)) (.fork (.fork (leaf 140203907735727) (leaf 53332555702301)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 43431850270727)) (leaf 42336097181701)) (.fork (leaf 55073325) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 812149115899473287231209766920)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4440533) (leaf 53331750395921)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 54368727)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4489725) (leaf 1262776220732490710621275799678)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 131404458745903)) (leaf 4506061)) (.fork (.fork (leaf 141304358985951) (leaf 140204310323383)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 476933612333) (leaf 443375084243)) (leaf 653)) (.fork (leaf 4211023) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 17044242358287)) (leaf 66526426767385)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 137996964618331)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 55531042054213)) (leaf 4210999)) (.fork (leaf 4588027) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 123708011454623)) (leaf 52822711)) (.fork (.fork (leaf 4522451) (leaf 58384705)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4571561) (leaf 14844950634499)) (leaf 911196409186092209084383756336)) (.fork (leaf 138003407855771) (leaf 102814874558491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 12645390409731)) (leaf 455456154355)) (.fork (.fork (leaf 136901614280873) (leaf 53332287299657)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 67627683438643)) (leaf 4440573)) (.fork (.fork (leaf 45636067449) (leaf 70922862534689)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4972590)) (leaf 457066963705)) (.fork (.fork (leaf 106115691372719) (leaf 812149115899509319876720754696)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1163730740281207899548793618518)) (leaf 4399639)) (.fork (leaf 16079734143533146123) (leaf 88520954929289))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 139104933028021)) (leaf 615)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4563499)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 39058595863)) (leaf 4522491)) (.fork (.fork (leaf 4243811) (leaf 55531042086981)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 455858856691)) (leaf 124808194449539)) (.fork (.fork (leaf 54909465) (leaf 29139004465157)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 57482067)) (leaf 95115071070253)) (.fork (leaf 4555201) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 125906229502117)) (leaf 80814775779332)) (.fork (.fork (leaf 53565813) (leaf 4342041)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 70927023743041)) (leaf 53332555767885)) (.fork (.fork (leaf 55761537) (leaf 33538661785629)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 460154348287)) (leaf 132507192058031)) (.fork (.fork (leaf 53795217) (leaf 643)) (leaf 4538755))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1257824460501553204927940493436)) (leaf 4596271)) (.fork (leaf 88521223397517) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 133606166782051)) (leaf 139100905971885)) (.fork (.fork (leaf 92918464454791) (leaf 4243781)) (leaf 4260225))) (.fork (.fork (.fork (leaf 55450203) (leaf 139105067032699)) (leaf 4456879)) (.fork (leaf 57416523) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4292929)) (leaf 128106595147973)) (.fork (.fork (leaf 53330676293663) (leaf 66528305913909)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555237)) (leaf 67627280851043)) (.fork (leaf 85214231748619) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53188935)) (leaf 4424149)) (.fork (.fork (leaf 70926889525313) (leaf 141304224686305)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4440541)) (leaf 4538785)) (.fork (.fork (leaf 68727060930605) (leaf 56515293)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 124808731320451)) (leaf 62129453998121)) (.fork (.fork (leaf 16516610251866202171) (leaf 62125695688749)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4309357) (leaf 911196409186092210183895384112)) (leaf 931005867666333555936184696888)) (.fork (leaf 100617059360903) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1183547452611514839356069363806)) (leaf 4424165)) (.fork (.fork (leaf 130307497500845) (leaf 4571571)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4506097) (leaf 30239321546759)) (leaf 4276521)) (.fork (.fork (leaf 4456905) (leaf 56924943)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 693292364427837482149534138376)) (leaf 98)) (.fork (.fork (leaf 64328477483107) (leaf 4506057)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4538779) (leaf 438945358537)) (leaf 4456953)) (.fork (leaf 58384761) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 54319569)) (leaf 86322065793051)) (.fork (.fork (leaf 55614063) (leaf 105015105904783)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4522401) (leaf 4456951)) (leaf 439079592649)) (.fork (.fork (leaf 127007083520135) (leaf 136904835899561)) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 136905775325399)) (leaf 57645927)) (.fork (.fork (leaf 457201197817) (leaf 135804250415303)) (leaf 4522419))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4489633)) (leaf 134705544077493)) (.fork (leaf 583) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 141300197744801)) (leaf 102814739554331)) (.fork (.fork (leaf 453979579121) (leaf 72018481422339)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4473337)) (leaf 67627683438675)) (.fork (leaf 631) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 102814740275227)) (leaf 4309253)) (.fork (.fork (leaf 99516339658901) (leaf 455321920243)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4571585) (leaf 4440571)) (leaf 96218475782191)) (.fork (leaf 48934106505241) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4587991)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4588021) (leaf 2163392811492445440261135065858036871672676356)) (leaf 5218380))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 138004750229731)) (leaf 127008023060679)) (.fork (.fork (leaf 136905775308983) (leaf 127005338427527)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 911196409186092210184164016176)) (leaf 70926620696633)) (.fork (.fork (leaf 113811198697607) (leaf 46173003905)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4587983) (leaf 136904835670185)) (leaf 136905372803301)) (.fork (leaf 655) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 51132995575837)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 64328745918563)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4227393) (leaf 88521223397525)) (leaf 47833655336967)) (.fork (.fork (leaf 123709085556881) (leaf 140204577906811)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 66524816023605)) (leaf 134702322458677)) (.fork (.fork (leaf 58384725) (leaf 54843921)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4424185) (leaf 107212249784323)) (leaf 599)) (.fork (leaf 55204413) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 96210421866511)) (leaf 114912858284177)) (.fork (.fork (leaf 88521357598865) (leaf 44535522664463)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 132506789388489)) (leaf 16480616639220310139)) (.fork (.fork (leaf 439213826761) (leaf 1030033818471898054197563752480)) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 54155709)) (leaf 4391267)) (.fork (.fork (leaf 106113677861009) (leaf 4440525)) (leaf 4489627))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53286355050)) (leaf 56892171)) (.fork (leaf 48856629288) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 137997233119339)) (leaf 4407759)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 121510330736797)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4588003)) (leaf 138004616012003)) (.fork (leaf 16516663028424859803) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 132506252353741)) (leaf 138001394393243)) (.fork (.fork (leaf 4374789) (leaf 4571567)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 40132468775) (leaf 767577834835439091427274276902)) (leaf 871577492225609516479488393296)) (.fork (leaf 136905372803273) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 41743278143)) (leaf 473846227747)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 469148033815)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 100615985504407)) (leaf 53331750412361)) (.fork (.fork (leaf 85218258542619) (leaf 132507057823917)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 70926889607277)) (leaf 141304358985975)) (.fork (.fork (leaf 62125695672361) (leaf 53332287234073)) (leaf 4506063))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 52642485)) (leaf 445254361817)) (.fork (leaf 931005867408065628105368862776) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4473271)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 16480603444543774819) (leaf 139104664461493)) (leaf 58384669))) (.fork (.fork (.fork (leaf 53598585) (leaf 95118293082253)) (leaf 46843117578)) (.fork (.fork (leaf 136904298930329) (leaf 62129722695761)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4465183)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 464852542219) (leaf 4465183)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4440523) (leaf 5218508)) (leaf 55056939)) (.fork (leaf 4497955) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 124801751228515)) (leaf 16516663028425121947)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 127005338443943)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 931005867666333557035696324664)) (leaf 35737953542169)) (.fork (.fork (leaf 135804653084887) (leaf 85218258296859)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 141304358969585)) (leaf 138005018599603)) (.fork (.fork (leaf 4276505) (leaf 58039191)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 62127843434573)) (leaf 111610833232003)) (.fork (leaf 473577759523) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 112705109844037)) (leaf 35737416605737)) (.fork (.fork (leaf 51407077454) (leaf 1049843277800703140339202981928)) (leaf 57269049))) (.fork (.fork (.fork (leaf 58384681) (leaf 451026428647)) (leaf 436126442177)) (.fork (leaf 52212482138) (leaf 16512158879041675419)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4407683)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 50601672770) (leaf 1158785629363652716749034913876)) (leaf 53002939))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 123709085556937)) (leaf 467402990357)) (.fork (leaf 57039645) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 141304224751857)) (leaf 35737953558581)) (.fork (.fork (leaf 44964896879) (leaf 461630923525)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 141303956250849)) (leaf 69827243532351)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 54499815)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 432904823479)) (leaf 70925010313305)) (.fork (.fork (leaf 42686259806) (leaf 106115557138605)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 54352341) (leaf 85216110796819)) (leaf 70927023743073)) (.fork (leaf 458543538941) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 472235418401)) (leaf 35736342732817)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4522395)) (leaf 55433817))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 78624276406403)) (leaf 121510330736837)) (.fork (.fork (leaf 129207986053219) (leaf 4456849)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1084492905179650891422031331382)) (leaf 98416693764227)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4374849)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1267728283084220674327277469824)) (leaf 4555235)) (.fork (leaf 4473315) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 96218744414351)) (leaf 54532587)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 136904835915945)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 891386950410734484999266664520)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 31339638497305) (leaf 53975463)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 679)) (leaf 464718308107)) (.fork (.fork (leaf 4587981) (leaf 4456841)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 127007486189767)) (leaf 131407143362735)) (.fork (leaf 30238247673863) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 54893079)) (leaf 96217938911367)) (.fork (.fork (leaf 53330676293661) (leaf 4440501)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 42145980485) (leaf 688339999733990172990103502854)) (leaf 4358529)) (.fork (leaf 141303956250817) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 54712833)) (leaf 57730333810761)) (.fork (.fork (leaf 112707257344069) (leaf 1228113899115955198962762645616)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 55220799) (leaf 42334217674757)) (leaf 56138415)) (.fork (leaf 16079778123998781467) (leaf 138004481400955))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 822053845287203942044074016780)) (leaf 52883652708)) (.fork (.fork (leaf 136905372803241) (leaf 4292993)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4276485) (leaf 53385567)) (leaf 107211175518211)) (.fork (.fork (leaf 56187573) (leaf 124801751212099)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 116008879808643)) (leaf 136905372803303)) (.fork (.fork (leaf 461496689413) (leaf 128107668906183)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4456857) (leaf 4243717)) (leaf 4407799)) (.fork (leaf 96218744217647) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 29140078338053)) (leaf 24740152582149)) (.fork (.fork (leaf 56548065) (leaf 99509359386645)) (leaf 4268551))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1030033819615609698665949691936)) (leaf 58384685)) (.fork (.fork (leaf 464449839883) (leaf 4489665)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 66527500738633)) (leaf 95111849811981)) (.fork (.fork (leaf 54430859288579) (leaf 120406926254107)) (leaf 172))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4489713)) (leaf 250)) (.fork (leaf 4555177) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 62127843418185)) (leaf 4309265)) (.fork (.fork (leaf 42682916941) (leaf 140204578889967)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4424189) (leaf 478275953455)) (leaf 4530727)) (.fork (.fork (leaf 53823291506) (leaf 106115288703129)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 85218258280459)) (leaf 4497955)) (.fork (.fork (leaf 647) (leaf 118211393151111)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 55941783) (leaf 76424849481731)) (leaf 861672762837928402911926845468)) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 47782756376)) (leaf 16516627844052246619)) (.fork (.fork (leaf 4571573) (leaf 48934106112023)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 51809779796) (leaf 58384753)) (leaf 469282267927)) (.fork (leaf 68727597867061) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 29139004497941)) (leaf 70926620958785)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 110512261243017)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 49796268086) (leaf 114912724066501)) (leaf 70926889394241)) (.fork (leaf 1163737994057491022556762914902) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 901291679798411096616602468428)) (leaf 123709622493385)) (.fork (.fork (leaf 4424109) (leaf 445120127705)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 673482904471784551806394269704)) (leaf 4407783)) (.fork (.fork (leaf 58022805) (leaf 11545744547843)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 467671458581)) (leaf 53778831)) (.fork (.fork (leaf 100617059377319) (leaf 4260135)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 45099130993)) (leaf 4210959)) (.fork (leaf 112711552868493) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 99513654517813)) (leaf 468879565591)) (.fork (.fork (leaf 72022507954179) (leaf 133606435217507)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 54696447) (leaf 47830836387863)) (leaf 87421443301511)) (.fork (.fork (leaf 58384693) (leaf 4555257)) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 4391285)) (leaf 139103322218701)) (.fork (.fork (leaf 140204578660475) (leaf 137997098901595)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 58384741) (leaf 4211019)) (leaf 123709890928845)) (.fork (leaf 593) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 66527500509225)) (leaf 138004481663099)) (.fork (.fork (leaf 67626206978075) (leaf 649)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4260111)) (leaf 120407194820635)) (.fork (.fork (leaf 88521223381137) (leaf 103916265447477)) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 136905775440055)) (leaf 129208120270947)) (.fork (.fork (leaf 575) (leaf 123705863938201)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 118209782145159)) (leaf 1109271653573455062324326301760)) (.fork (leaf 133605897822307) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58384719)) (leaf 99517413531813)) (.fork (.fork (leaf 469013799703) (leaf 35736342732825)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 55237185)) (leaf 461765157637)) (.fork (leaf 138004481728715) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 58384687)) (leaf 69823350956063)) (.fork (.fork (leaf 66526426865689) (leaf 99517815234611)) (leaf 54172095))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 53221707)) (leaf 4505997)) (.fork (leaf 665) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 24740957921293)) (leaf 141302345244833)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 67627817787491)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 601) (leaf 135805324288227)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4407767) (leaf 4309321)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473299)) (leaf 105015105904807)) (.fork (.fork (leaf 141304224751841) (leaf 1064700371882249584611597336622)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4407727) (leaf 109411541508227)) (leaf 985462536780692576485103419406)) (.fork (leaf 132505178595533) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 55810695)) (leaf 4210967)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 827006209981051255601953849414)) (leaf 4301323))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 67623924949019)) (leaf 4407743)) (.fork (.fork (leaf 99509359501333) (leaf 109410601984131)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4571565)) (leaf 137997233119347)) (.fork (.fork (leaf 4440475) (leaf 99509896421429)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4571523) (leaf 1084509830141125496230477217846)) (leaf 129207851311203)) (.fork (leaf 64327403610181) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 56335047)) (leaf 69826572574767)) (.fork (.fork (leaf 53017886822) (leaf 1242968575382764907675556167798)) (leaf 4456945))) (.fork (.fork (.fork (leaf 54139323) (leaf 123709085573325)) (leaf 639)) (.fork (.fork (leaf 96214716899371) (leaf 70926889590881)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 48933972287513)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 96214716899367) (leaf 124806046703747)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1143928535577249675704961974350)) (leaf 67624193450011)) (.fork (leaf 1030033819615609698666218127392) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1134023806189564056888371396682)) (leaf 141304358772929)) (.fork (.fork (leaf 4292909) (leaf 1247920940039705221737177874552)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 133605898084451)) (leaf 110512261111943)) (.fork (leaf 1158785629363652716749034520660) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 123709622395033)) (leaf 35736342749201)) (.fork (.fork (leaf 117111747322053) (leaf 141304224768237)) (leaf 4473223))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 46574649350)) (leaf 112707257376845)) (.fork (leaf 1223161534459014884902752075886) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 1064700371882249584611865968686)) (leaf 635)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4424089)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 469416502039)) (leaf 4587989)) (.fork (.fork (leaf 443643552467) (leaf 4407695)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4407687)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 124802288099427) (leaf 56302275)) (leaf 4325657))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 70926621089889)) (leaf 105015105904687)) (.fork (leaf 132506789388457) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 123708011454621)) (leaf 434515632827)) (.fork (.fork (leaf 7194383321030331514884) (leaf 34636696870927)) (leaf 4506085))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 762606125262424593148619816980)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4325697) (leaf 4407779)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 43433863553039)) (leaf 44535388905541)) (.fork (.fork (leaf 137997233119323) (leaf 47380054034)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 67626072694811)) (leaf 4596271)) (.fork (leaf 55530505150469) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 476665144109)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 15971647750865510403)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 85214097530899)) (leaf 136904298930377)) (.fork (.fork (leaf 641) (leaf 980510172086854270676569718796)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 138001528610971)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 55528894341157) (leaf 66524279119897)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4522453)) (leaf 52231030431771)) (.fork (leaf 56908557) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 114909770817673)) (leaf 5014110)) (.fork (.fork (leaf 53205321) (leaf 117110136348821)) (leaf 4243821))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 119311441764563)) (leaf 141304224555201)) (.fork (leaf 4506031) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 127008962797667)) (leaf 67627146567723)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4292941)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4538769) (leaf 454113813233)) (leaf 132506789159081)) (.fork (leaf 4358505) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4334095)) (leaf 69827243729007)) (.fork (.fork (leaf 85216110829595) (leaf 62126769446957)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 467537224469) (leaf 92919001391241)) (leaf 58006419)) (.fork (.fork (leaf 15940171481205268579) (leaf 4260113)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 50467438656)) (leaf 54494462076)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 86322064891931)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 57072417)) (leaf 62128917192777)) (.fork (leaf 58399683) (leaf 16084264681195659291))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 440556167885)) (leaf 55401045)) (.fork (.fork (leaf 120407060602907) (leaf 577)) (leaf 4309293))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1238016210762704572061983604852)) (leaf 114912724066449)) (.fork (.fork (leaf 120406926319643) (leaf 47832447000599)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 118210990497927)) (leaf 140204578857083)) (.fork (.fork (leaf 48051224604) (leaf 140203907735783)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1138976170440675999679115264076)) (leaf 1049843277800734667185996464168)) (.fork (leaf 130) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4456911)) (leaf 56531679)) (.fork (.fork (leaf 17043571204103) (leaf 53332287348821)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4506029) (leaf 127004935774343)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 66527500738601) (leaf 458677773053)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 70926084087873)) (leaf 99509627953173)) (.fork (.fork (leaf 4522423) (leaf 693292363247137775041065943048)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 57990033)) (leaf 103915996995637)) (.fork (leaf 101716972740661) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 59930430972003)) (leaf 68726792233005)) (.fork (.fork (leaf 42334217707533) (leaf 138005018534011)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1049828770395719859609753681960)) (leaf 822024830477183337389646970892)) (.fork (leaf 437334549187) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 56695539)) (leaf 105015105675311)) (.fork (.fork (leaf 55269957) (leaf 633)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4391269) (leaf 4358445)) (leaf 53332287332425)) (.fork (leaf 4432411) (leaf 54548973))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 950815326183454880137596502112)) (leaf 57449295)) (.fork (.fork (leaf 4424097) (leaf 123709622460577)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4522393)) (leaf 62129454227497)) (.fork (.fork (leaf 124805644050563) (leaf 7129)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 112706183602245)) (leaf 4505993)) (.fork (.fork (leaf 44535388905489) (leaf 443777786579)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 56154801)) (leaf 55958169)) (.fork (leaf 67623924883483) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 38521659407)) (leaf 122606352326811)) (.fork (.fork (leaf 58384665) (leaf 46734412161093)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4563499) (leaf 466060649233)) (leaf 131407277777123)) (.fork (.fork (leaf 137997098901619) (leaf 841863304062557166928214392852)) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1138976170883411369896697168012)) (leaf 40669405231)) (.fork (.fork (leaf 44) (leaf 132506252353737)) (leaf 4424117))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4243741)) (leaf 4358453)) (.fork (leaf 101716973494325) (leaf 16512158879041937563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4260121)) (leaf 72019286728707)) (.fork (.fork (leaf 57465681) (leaf 4571575)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 455724622579) (leaf 55974555)) (leaf 4292939)) (.fork (.fork (leaf 4588017) (leaf 473711993635)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1143923699357457876775989264462)) (leaf 54430456635395)) (.fork (.fork (leaf 57662313) (leaf 138005287166179)) (leaf 56859399))) (.fork (.fork (.fork (leaf 53926305) (leaf 127008828350631)) (leaf 30238650343447)) (.fork (leaf 46734143692805) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 1247918824308831417896466317432)) (leaf 53331750395977)) (.fork (.fork (leaf 105014032031895) (leaf 53025075)) (leaf 56351433))) (.fork (.fork (.fork (leaf 435992208065) (leaf 85222151577731)) (leaf 4473241)) (.fork (leaf 4260169) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 137997233135739)) (leaf 45501833335)) (.fork (.fork (leaf 131403384741935) (leaf 141303419248833)) (leaf 681))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 92919001325703)) (leaf 671)) (.fork (leaf 101716973658265) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 84122371432583)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 21442020302851)) (leaf 4456865))) (.fork (.fork (.fork (leaf 52828443) (leaf 42280214599)) (leaf 136905775440087)) (.fork (.fork (leaf 128107132035271) (leaf 87421711769627)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 688339999733882083300511727622)) (leaf 127008023044231)) (.fork (.fork (leaf 123709622509781) (leaf 141304358904033)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35736342749209)) (leaf 114912858317001)) (.fork (leaf 62127843385361) (leaf 85216110813211))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 43354087511)) (leaf 4309317)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 123708011454617)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 441898509007)) (leaf 4260161)) (.fork (.fork (leaf 4432411) (leaf 112705378295877)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 96210421899279)) (leaf 58384717)) (.fork (.fork (leaf 99515801968661) (leaf 18144022454287)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 970595771292620742025836265480)) (leaf 137996964552795)) (.fork (leaf 4424105) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 5014111)) (leaf 132507057627309)) (.fork (.fork (leaf 135805190037703) (leaf 58219437)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53331750363153)) (leaf 114912455172233)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 16079760531812474907)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 26941189365801)) (leaf 123705863938193)) (.fork (.fork (leaf 132506789404841) (leaf 4268551)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140204444672215)) (leaf 53942691)) (.fork (leaf 99517816021045) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4407707)) (leaf 4538839)) (.fork (.fork (leaf 47834058006599) (leaf 58384737)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4489723) (leaf 137996964552763)) (leaf 53330676293649)) (.fork (leaf 95117218521101) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 16476112489837125755)) (leaf 57088803)) (.fork (.fork (leaf 134706081079523) (leaf 135805726941411)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 72019286745091)) (leaf 4227333)) (.fork (leaf 105015105871919) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 26941055115281)) (leaf 437603017411)) (.fork (.fork (leaf 442301211343) (leaf 673482905652448238364382052364)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4391277)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 44535523123217) (leaf 732911281978543932467369508872)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53328528793617)) (leaf 645)) (.fork (.fork (leaf 70927023349823) (leaf 4366867)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 67627415068771)) (leaf 85214231765019)) (.fork (leaf 136901614297269) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4440499)) (leaf 114912724033613)) (.fork (.fork (leaf 54663675) (leaf 56875785)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 56679153) (leaf 51132727140421)) (leaf 51944013910)) (.fork (.fork (leaf 4358441) (leaf 55089711)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 42951385169)) (leaf 55253571)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 125909316690019)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 119311307448473)) (leaf 4571537)) (.fork (leaf 4506001) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 141304358985967)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 4424177) (leaf 457335431929)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 16084238292916330507)) (leaf 4325661)) (.fork (.fork (leaf 128106594902153) (leaf 30239724199943)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 96216999387271)) (leaf 46732801122309)) (.fork (.fork (leaf 136905641205941) (leaf 53762445)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4407775) (leaf 66528037642341)) (leaf 4571547)) (.fork (leaf 4424129) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 132506252353681)) (leaf 54303183)) (.fork (.fork (leaf 4358513) (leaf 5021876)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 124807791796355)) (leaf 4358509)) (.fork (leaf 76425118900227) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 4309289)) (leaf 56171187)) (.fork (.fork (leaf 57105189) (leaf 57432909)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 625)) (leaf 136901614280857)) (.fork (leaf 48933703852101) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 57252663)) (leaf 100615985488007)) (.fork (.fork (leaf 56122029) (leaf 16084304263614980227)) (leaf 4473301))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 121509793800333)) (leaf 4555181)) (.fork (.fork (leaf 138001260109979) (leaf 1105924)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 134702322327605)) (leaf 4407703)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 68726792429613)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 56367819) (leaf 66526963769429)) (leaf 58383297)) (.fork (leaf 70927023611969) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4538829)) (leaf 4522421)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 141303956119769)) (leaf 4325655))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 57809787)) (leaf 72022507970563)) (.fork (.fork (leaf 29138736029701) (leaf 4276581)) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 53689057392)) (leaf 4440531)) (.fork (.fork (leaf 127008828317795) (leaf 464584073995)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 48453926946) (leaf 123705863954585)) (leaf 139105067163771)) (.fork (leaf 140204713140347) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1242968575345848894931856703606)) (leaf 124802288083011)) (.fork (.fork (leaf 31339772813353) (leaf 96211495673871)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4538837) (leaf 48934106603545)) (leaf 123705863954577)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 657)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 62129722662957)) (leaf 4587977)) (.fork (.fork (leaf 4571529) (leaf 66528037642313)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4489645)) (leaf 99513654485013)) (.fork (leaf 59928820162629) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 54430590853123)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 623) (leaf 125908377215173)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4588005) (leaf 26)) (leaf 39035280089091)) (.fork (leaf 1228113899115946189564484649072) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4211043)) (leaf 85216110796811)) (.fork (.fork (leaf 53008689) (leaf 437468783299)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 43435608825863)) (leaf 85218258313243)) (.fork (leaf 70926889525345) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 16512123694669062235)) (leaf 80823433846787)) (.fork (.fork (leaf 96210421899303) (leaf 4538831)) (leaf 53582199))) (.fork (.fork (.fork (leaf 673) (leaf 2698708711537573147103288501221146424141955106)) (leaf 43432789811215)) (.fork (.fork (leaf 4235779) (leaf 53332287348761)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4342021)) (leaf 29140078370853)) (.fork (.fork (leaf 58203051) (leaf 53331750412305)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 35738356146207)) (leaf 101717107974313)) (.fork (leaf 53959077) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4505987)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 130303739125805) (leaf 55040553)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4260137) (leaf 881482221023039860632889884708)) (leaf 629)) (.fork (.fork (leaf 130303739076653) (leaf 4473257)) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555249)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 95115071037453) (leaf 836910939368709853920291733522)) (leaf 5021748))) (.fork (.fork (.fork (leaf 122) (leaf 87421577420827)) (leaf 18144022437905)) (.fork (leaf 4276533) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 54628696190)) (leaf 4227373)) (.fork (.fork (leaf 107211712913411) (leaf 85221748859011)) (leaf 54680061))) (.fork (.fork (.fork (leaf 42817151055) (leaf 101717107974297)) (leaf 464315605771)) (.fork (.fork (leaf 57613155) (leaf 585)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4571553)) (leaf 54876693)) (.fork (.fork (leaf 4530727) (leaf 57629541)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 55630449)) (leaf 64328209031237)) (.fork (leaf 123709085196433) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 226)) (leaf 58186665)) (.fork (.fork (leaf 21441483431939) (leaf 88521357615247)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 57285435) (leaf 53332690001999)) (leaf 673482905652376172523805573128)) (.fork (leaf 56482521) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 72019286777859)) (leaf 87420906365063)) (.fork (.fork (leaf 141304358969569) (leaf 89619258433539)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4407791) (leaf 53328528744465)) (leaf 54122937)) (.fork (leaf 35738356211759) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103467b82229b1329dc6c24d878dbe361641384729b07360c5ce8ba5059632745694d838d7e326c65282cb173e2b4a6c0cd451a9a35fe2458c3f107d35f66208c491af7122c6a1883e9af335e46848d451372310c2454d79865a303c62089b91a8e122a6bbcaa51aeb289c6b9cb1b071535c63ba863a9adf068c2e64d6d945a17326b5c68f0b9935a615085cc9acf20dc2e64d65890a17326b1c0410b99358657185cc9abf1d0c2e64d5d84c217326adc5cd0fea077a6acc5cd087a077a6abc5cd00ea077a6aac5cd14d6077a6a9c5cd0d9e077a6a8c5cd05ba077a6a7c5cd1102077a6a6c5cd0996077a6a5c5cd01ee077a6a4c5cd12e2077a6a3c5cd0b9e077a6a2c5cd03c6077a6a1c5cd079e077a6a0c5cd094a21fa69fc5cd019621fa69ec5cd157621fa69dc5cd0e3621fa69cc6350d9934de12486cc9a6b1f7c3664d33884e1b32698c05b0d9934be58286cc9a5b21fc3b485cc9a5721fc1be85cc9a5321fc48c85cc9a4f21fc2bc85cc9a4b26ec43f4d238c2221fa690c22710fd347e022887e9a3b2b9c43f4d1b8e9221fa68cc90310fd345e2ad887e9a2b0b9c43f4d138f7621fa688c87f077a1322687c87f12c61322686c87f0b861322685c87f03a61322684c87f14ba1322683c87f0d861322682c87f059e1322681c87f10e21322680c87f097a132267fc87f01ca132267ec87f15ae132267dc87f0e6a132267cc87f06aa132267bc87f11e6132267ac5cd03f603ca679c5cd07c203ca678c5cd003203ca677c5cd168203ca676c87f11120f2a675c87f09a20f2a674c87f01f60f2a673c87f12ee0f2a672ca950d99338e07986f90b993386079830f0b99337e07988b30b99337607984f90b99336e20386cc99b31b3401f82da99af1b341af82da99ab1b3412f82da99a71b343f982da99a31b3403982da999f0f2c057887e999b0f2c551887e99970f2c381887e99930f2c18d887e998f09ec0794cc588b603ca661c08f01e5330653f80f2997f1ba40794cbd8f5e03ca65dc3b101e532e64ac80f2996f12cc0794cb581e603744b74cb381e62b344b74cb181e61ca44b74caf81e60d2c4b74cad81e623a44b74cab81e614f44b74ca981e605544b74ca781e6277c4b74ca581e618dc4b74ca381e6092c4b74ca181e61f844b74c9f81e610a44b74c9d81e601744b74c9b81e62c1c4b74c9981e622341e54c9781e613541e54c9581e603fc1e54c9381e625ec1e54c918f3a1b32647c39d0d9932364a286cc99170f2c2d280f299130f2c0dc80f2990f0f2c51f80f2990b0f2c34e80f29907260c1e54c8180360f2a63fcb43079531f63d683ca98f70eb41e54c7992aa0f2a63bc3cb02a6000263ac3cb13b20002639c3cb0c5a0002638c3cb047e0002637c3cb0faa0002636c3cb083e0002635c3cb00aa0002634c3cb15fe0002633c3cb0ec60002632c3cb06ee0002631c51503bd318609881de98bf102c0ef4c5d910a077a62dc1df16b2173262cc1df0f82173262bc1df12ce173262ac1df0b8e1732629c1df03ae1732628c1df14c21732627c1df0d8e1732626c1df05a61732625c1df10f21732624c1df09861732623c1df01da1732622c1df15ba1732621c1df0e7a1732620c1df06b6173261fc1df11f6173261ec1df1222132261dc1df0ad2132261cc1df1406132261bc46b05b530d604e82da98672a3c16d4c318dea0b6a617c30905b530b645782da9857132427981de9853132408c81de984f13244cb81de984b13242f881de984716fc2644c21839a132260fca590991307635e84c898370b242644c1990d6132260bc4c90c7221fa60ac2510991304e264842f10fd30462648b0d10fd303e264877310fd3036264867f10fd302e264829310fd3026264882510fd301e0ef814f12dd30160ef89d312dd300e0ef862912dd30060ef823d12dd2ffe26486c100012ff626482cd00012fee264886f00012fe626484bb00012fde59882da97eb25bc1cd81de97e725bc4a181de97e325bc2d181de97df25bc0da81de97db061c16d4beb94160b6a5f4c66d05b52f9e14282da97cb205c16d4be388ca0b6a5f0ca8905b52f7e37882da97bb0c0416d4bdb914e0b6a5ecc2db00ee1b325ebc6d105b52f5616d82df0d992f4e16d84cd0d992f4616d85d10d992f3e16d81e50d992f3616d80090d992f2e16d80e90d992f2624f82da978f16cc4b74bc594a625ba5e1c6b312dd2f06430896e977f03644b74bbd958e25ba5ddc96f08d203ca5dcc96f013603ca5dbc96f151603ca5dac96f060a03ca5d9c96f115a03ca5d8c96f09de03ca5d7c96f022a03ca5d6c96f132a03ca5d5c96f0bde03ca5d4c96f041603ca5d3c96f07e203ca5d2c96f004e03ca5d1c96f164a03ca5d0c96f0f0e03ca5cfc96f126603ca5cec96f0b2e03ca5cdc96f0a8200025ccc96f13c200025cbc2db06ce1b325cac17305b52e4e4fa82da972309ac16d4b8f90060b6a5c6c44d05b52e2e00086d912dd2e262b78000970f06040004b85940e00025c1c66700012e0613f800096ff20440004b7d804200025bdcb1d00012de6000850d07952dde00089ad07952dd6000860b07952dce000803d07952dc6000874107952dbe00088ff07952db6000854f07952dae00089e707952da6000864707952d9e000825d07952d96000843b07952d8e000807107952d860008a690795) (q (ReplayFast.packedGroup 6 0x3b1c254823b1ba6376c75b8229017e24ec4cd8823161223ac52b8ecb137233e46808d0b1ab20d946228ebd1b9216e4395842b0cf613dc3c9884302760b946068d789b2f365c6848d59065a31441b24d979372303c62a8d969d9708a405f893b1336208c58488eb14ae30246088c4318aa0d946a4848b0d16142c59d8abf083636542dc872b085619ec27b8793108604ec1728ec999fa34146bcc40d044628140854ddb9bb6353c6ac883f189a0d926edc9b91896315441f8d5106c93b1e76387a50a16303c6258ddb063a10146bc832d0d1635347604ec7937234246a38d4f1d8e3adc41f8c3f18923b12763c7a50a160a7c345831d080a35e2762c48b065a35cc761c31d08093b0675b883e9ba708a405f893b1336208c5848acf0b72374c4dc8c09182236341d984b5085619ec27b8793108604ec1728ebf99fa34146cf4dd3845202fc49d899b10462c2456785b91a02342c6e98d0119f230346cf4dd385ca04ec421879309ee19ec21584b50766374c2734ebd853e0c7420284a90836189c55f89b91676351c75dc50b0d16122a75cc229017e24ec4cd882316122b3c2dc86651b8e139c1d984b5085619ec27b8793108604ec1728c0d1b293ade58d87809ae735cc0d04d759aea02c275ac9471b5536960638da49b5327246d44eb38eea28626c2c2951b093ac60538a989d5f1bec1884ead916a13ea755c11f13393aa62fd82149d4f0ff40194ea5965e1e62751c39912813a862d081b29d3f28f434d4e9d855a211a74dc49701853a6655887129d2f0ccc46b4e958a4604fa749c41300913a46575874c9d1f0da44834e8d8abe05d2745c9f70cad3a2613788049d0f11440434e8582062602741c5d903f13a061ee80149cff2cfc3d44e7d8752254273dca4b0d5939e615e885a9b1316a46c44e77837e362273aca451b1139ce3518d889ce30adc6c44e6f90a23622736c7750ca139ae3ba87f89cd31dd42224e679b1211c43664e659b1202943664ce599ca3622731c5f71b1139861088d889cbf0fec6c44e5d805e362272dcb2d1b1139663ca8d889caf0e5c6c44e55927e3622729c59f1b1139460d78d889c9f0bb46c44d879b12223c6c34e4d9b1213646c34e4b9b1204046c34e499b1207dc6c34e479b120f6c6c34e459b122cf46c34e439b121e9c6c34e419b120e9c6c34e3f9b1216ac6c34e3d9b1220c43664e3b9b1211f43664e398eea020a71bca731b1138d636b8d889c670ba46c44e318eea2cca717c775138d38b63ba861c9c571dd429a83ca9c531f346c34e27809e361a712caf11b0d388e3ab8d869c430db46c34e1f9b0e00d416d4bf797ee361a70ecd870f360b6a70dcab31b0d386638a8d869c2f0cd46c34e1591b2361a709c5251b0d38460a08d869c1f186c6c34e0d845e361a705c4151b0d38266c487ab1b0d381e6c483ab1b0d38164a98d869c07361c2d78d889c03361c5268d889bff361c3578d889bfb361c42e8d889bf736242558d869bf3361c06a8d889bef361c5618d889beb361c1a18d889be7361c57e8d889be3361c15982da9bdf361c42682da97932f246c34ded9b0e0b1c6c44deb896e361a6f4c0e11b0d379e5688d869bcb1cb46c34de3869e361a6f0c8ed1b0d377e3ba82029bbb1c442cd85f510460a344cd816d1276275c248807e9b3326fc468884305ca1e4c60684f71b3210ac33d4ddb9ae62c6c14f87810342310c6258d7a9bb30f142bd4d779aee35cc58d803b0c120c74196829f03421e046be4dd59b5636942d38947156e031c30f8aef1b05375e6bb8d0f1a16341467e8dd70e5616e46e38d0f1a0a33f431384a91baa35cc58d8d771a1e341414f81a11b821e041b28d7d096a0cb41d9860909ce0aec0a68dd29bab0c7401d840505760cb40a68dd49baf26e46048c0f18aa1034111832d06ca182425a82bb0766274448986ea9bab302c6cfc40d1b3e088a6e9c56d0445371e4c58d051b8d3746156884719d233b44c84dcf9ae62c6c0d0831d080a12a43138dcb0b7223ac5678a5706ca373c6a887d1107e2afc3c08b3b0d16142a6e7c2011a0e373613e82229b97341c6e4c98b1b8f28141114dc596ce2db45b88b730fcd370e61a81d112bd37066b98b1b189a311414f81a10f0235ea6dfcda5175e2eac5d18dbf17562e8c6db82cb1936327c6de86be9b7f2b4c64e8ca505961afc3cf80c69b7b36c43cf82731b772adc6dcc61f15dd36de6d2839f018e212c3cf861f0d7e2bbc6538db584e636c26d9c6650c4e12a4605803b080a0aec196814d1a0615b41114db194f636c45b08b6313c6151404684e09b6335c44c28107112a02344f18b690a8936be6b98b1b053e06843c08d809b5b0b2c64d86be9b571c5c6d2c2311b5324341398a7b1b4e36a45b18b691b4936a66d482ef101224341b5827315a6023463685449b53041c27089851ae22d844f18c6518ce151456986e506d620226d3cb6516d636965878d7113c6368e44a89849b430c7420284a89b3f15b444e4d999ae62c6c6bb8d99096a0c741d9829f034236343c0814d1b020aec304832c9b3b09544454d9b96ce2db43f381ce9b331cac2dc8d9500760aec0a686271b1a12a41d98405096a365e1968d5506c936564c58665140a22746c54d938d7e2e741654d9196ce2db45878d7113c601944c288951b1f114c2a24d8d82fe139c375856d1b17) (ReplayFast.packedGroup 6 0x79a794c10b14ad3bfe41480e70c7e2c52795c89d0b713b1e11d814d1d8e12a2770c18307d60eda796c21d19b53bee0408b011df61ff2785cd2907c53bf675584e49bab02141ec86c515b2095c3bc84771ba93c3658789e29e4f34246cb89b89df305b403f8a1509223c7e4cd893a9e272ea435f8f210caa135c1e0887511ea10d40ca8c5718a6313c6238bb517622e846518cb319de33d46a48d511aaa35641658545091620fc19689b91b4a1a7c3728eb71e261e7c0a2868b0856105c285867b13fa2cec27b8d91157e1e4c3e8880f13163c7c63b8eed04e62bbc30f884b006e2a6c0e74f1f85ca3c7c01b884b0c3e36a457782730cba36c463481cf06261a0c2c2806902ba12fc2e287bf12fa20044f98613017e0aa449d8b2b1336208c58488eb14ae256c100810b012209f4029833f019e0e944d588c1106624b403781650a9a2b8407881dd07923be467b82229e6716c40f04efb918a0d2277ccb0f1bde10341118ef91df63ccc5ef8bed17ca224446783b91b0a12c471d8e591e4e18644e28f0d1a662d7c25689cd083201441ba8161017601fc71188cd1b853cce5878b8d1bde2fd45f78bd717b230d46108c19185a307c30c87fb1e66233c6c288911dfa2c642588ddf1bf63c2c4678e3b1d0a3c9c4b58b5f095a273420c80511d622bec1ba8161008602ec03f86ed0b113bee5878b8d1bde2fd45f7888b17d22f5c6108efb1bf6377a77dc88b17d22fc45f78e810c793be65878def0e623be45878efb1dfa22dc7968b0f163237bc5fa8bef1dc23cac6f78bf517de3a145ed8eff17ae3a9c195870d0a362e5c5c980bb00fe233c3fd83750a9612c4699875b1e52188277fcdef17ea2fbc5eb8b7d162e37f44af4f2b877238ec4b58f2716be12b400889cd1e562f845eb8b9717262df40ea87fb03820ae474b854b008621b403f8a85026e2a42795c8cf09623bc43fd8f2b098201fc77f82b910d93bee5878def17ea2fbc4488d85163222dc30c89c5172630d41e98efb17ae3c043de801103e60d1c2568a5103062d7c46f8cd11a2e12c44678be71e4a0ee2668c45f19a233547918ea712be380c6ef4f239e462f9c467873b1e1d3be64458b19116e3be432d827100fe0ee43868be31c222c5a77cc88b1bde2fd45f88bef1dc23be45eb8b9717261fec7978011095a2d7c7988e810c793cbe5f88bef1de207544678e81077e3cbc2194f37878a273279ac52d02913cce5878def1bbe37ec6f1886d13f63c2a798ce071c220ee471d896a9e5f22ac0214ef997ba2fac5f18891119e0ee46c282a71c76271477c8f229e5b2c3c6f7865b04e2201c03f83b910da1c345ed8e17162d3cae0288cd903a93bc66478ef09e533b9c3114ee197b230d461687fb119e323c39d86211dc20752793cea71bde06ac1538a3500fe233c05d87b9185a388c4af4f259c76076a791c1db07713c7e6278bb511722a6c341806902ba12fc2e2897d1002184c05f893b1336208c5848dcf039d3c865da8bad1ba63ae41b28f21045202fc49d899b10462c244758a5718ae2ed46e98eb906ca35644dc8c531aaa0cb46238d490916313c6a8883f1d6e1a2c2858b3b157e1f44100827d1e2610ac33d84f70f26210c09d8ba119460b2c34f81451762105c4fe8d911e3e0b92790ccaf15a53c7e68282229ba73c6c254823b0c4e374a78dcc53189e311c3d2850b1e36315c6278c471e3e3af278dc32d1a8a353478d4f1f9d6e101441f831d1a8635cc2454f1d9a96354c78dc48b107e3adc3454f1992fa171425f815d00d21a0c1898db7975a2ea45d08db69e2f31642204f138e5616e44c5880f0fa22afc59d850b1e2620fc75b8ebd0d16199424584e71a920ecc25a83649e2b26245e882f29e27350c6a8848b06ca35cc25a831d0766101427384a90c4e1992788ce3d19fe33f41db87b5068e2b14472860d1c5632146448cda9b7b135c3df81ec9b6f36dc1658c9b193a327c35f8dbd15a536de6d28db70f3e2b4c65286be9e1f01444674c7d8b9631f416b4bbd83222ef41474f0d87721a242e54f0b962e0ee2784cdab15a53c0664781d50572152c7804efd9cb23bf45ed83b89e0f31942a24f058c3e212c1654f03916e09c43448c8f1c7a0e4c39d8eeb03b53c064368eff00fd3b4e7698b5e9dff378c5c98def0b82377a77ecdef1c0e396472883b903da29043204efb972637bc32d880700fe21b42e08de31bbd3be6647873b1dd70f3477581d49def3ba44e64da79cbe25aa6c7cb6f1b1e369a77ace1d05e222ac2194d83873e1d4c20b861f156e212c3cf8d829de71a244b54ef18e760752777c9c51b093bb66358c711b613bae52881f2979b379c5ef88911b0a27145e68b9517ee2edc322806f023a090444d8dde9dd30f145af4ee7918a2ae2772c3eb08f13b8e52883d09dc32ae44628b549dbf16c42eb4edd8efa0a3a76dc73b11b53b664488d849daf23141104ed5844223142e44ed3878a0042768cb5f1d9f0f145a64dbb973a2e7c35f8ad30f3e36ea766cab70c3d3b2e091839f1b4a212c2d3879f0c3e140435f81cf174a31a45698db11b572bbc1394dd58bfe37544d081bb1b5537566ea81cf04e6376e6348c6f1b61365e6cb8ddb10fe09142644ddb9bb6173429c81de9bb7132437b81de9b2f365c6ed84c90616077a6edc5cd11ce077a6cbc87f0c6213226e9cdd31b2e))) (q (q (ReplayFast.packedGroup 6 0xbe2808caa70fee2f5a807c6430a9140362a4864311e1401680289fc9b9f31dc6e282e518d2373c6db8b090246208c414899b162a24ec31f80bf01ce184c52f826903e9402e411899a9af32f2412c4f1b98ee37141728c69176a36dc78d8365024635e44148a57162a0d3431f876d01ce028c52f85f503ea166c2258711082135d66ba832c9e3f02fc4118f1ea01335445b68b7505ca073c78c88010c2602fc49d899b10462c245678bb506c9401e74a8ce919d60c527bfc5171bf61c2a76dcd331db53ece02387110b3617d4051876d069a295c6068fb30b722b3c5848823133624ec05f861305ca34146858f7f1b993ee642a8fb8a00b105c5694dc78cca139c1d980df049a063c186802d0d3226fc468884305ca1e4c6e38d7d89ee16e433d872b085536166f8816503ba257c1e98619162e36145ed88909f9b041c270898513c62d846b84dc9981630246d0cebd1b423b027dbcc771a0e37147db82e5076604ec421879309ee19ec215872b096a16e41b28dc91f9a35626c0cd7d1b01400e405842ca003184c1344fff8c7e2c544144ffd982e3a146f78b1702be2a9c4c687b71bbe380c4af4f239e461a0a6dcc7d11edf122c41f892d1edd36b61cf8ab710961e7c6d64dbb8b4e3ad46d28dac9d8738f436a80809b8331446e08ec3065935ee6358f19039d35ce6278c47053e35cc75b8d7a9e37189c78d84a89b9f343462b89b91a22314c1968c4f188e2ed46e7848b1a8635241b2883f159e3adc2dc8ebd1b95360e6598caf1956328c1cf8d831b7627f41658d8f109636e45694ffb80da37f44924d7f9aa2352414f8d731d6e35fa7fcce7b027a225c48e4edd97da225c76e4ff78a5a0f5a7facccd199631a464f8c9b10260a043bb8e790b053fce2628e4914c53fb67458e1d1fd93fc646486d302653fbe7558d330582025c57a4fed930e384c31e4eef91223bba7f5ce7b17be18540c84d8b9812362a7c2c54d1f093fa64f9888a9fcf0a7c3824fe5835624ac5324fe389ce3e5468082229fc3339c67482429fbf0d1c5a98d129fbb065454d4d9986ca3d2c126818f061a00b434c8d989e873a2c67284030b793afe1e289689b3323446cc8ebf05c936661b28f4b049a063c186802d0d3226fc6cc88431bae3d0a6d0cd431a9a353c2458da106593f6e5b38b631eb93f66216880b06a53cde79b89689faf3a2c6728581012e0b042de8af51fab3cd40054fd38a023ad435f4f5f80561b545804db3981636327c1cdb31f053e6e7cd8c3f1d793e7e0d58f9e9ab335644dc8d550c4e3d7c2544f4f897e3d3c1dc4fd187d603027afcd511ebe30fc6208fcf907e0cb475b8f01880a0a7c18e4f5f9ebe3c027e6cc091b3d37366e682009f97142c23f868b125a35fa764cd0b1372343c68282010f4a12a43138ec89f933a4c1234ec99d920cb459d8223157e3ef63e8827c9f17354c7de8f8a9f8f208c08d4fc59b2a16e27e1c2c10cd13f06758849910353efe4c585b89e3b3c742854ed98c323b627dec31d107e3adc14f4fa39a963e8c7c54fbb9a5234b43344fad8d6e0e0c7d64fb99a66233a7c9c06b1f253e6e6c084a90836189c55f8f2713723e6c1964efb8daa3bea7dbcd0709ce3e541114fb59d362d6a7d9c98b1b92203c6808f7e9f632cec0674faf8b6207a27d6cce719d233ac7638fa10a053e4e71d86b70be63e4c0284fab9b8e16e27a3cf4705c93ea6756882e9f4f19ec45882649eb33d644dc4fa58176122c6b987049f47122c6b9831c9df739c43c78efa9f433b9438c4f9f8652015a7cecdcb0b713e6e59d8d4f1f33142c41f8f97925a11fa6c0c58f053e0c743d284050a160cb423f868b125a36027c1c4e71b5e19942068cf919f63e0a763c52b19b2051a7a4cf49003d35de6bb86a69b1b3b1c6c64f4b9e960b126d7cdaf0dd53e56763856c9f273bdc16b4d7999fe341c6bc4f6b8b1e3daa7bdcf7b13553b266058ec89d7f3b1c6058ebe9f232afc59d832c9f033e045804f8f85ca3e3630988009a7f34ec69f83629f17355c6ad8f829f130f143074f878a5a000a7c2cc2518562f5a7c1c32d137210147ac4f81895e3ccc5324f4788563d1a7bfc7d11371367e7638cff1a0e367a7bec93b09213d4e7a987fc9ef720fc49688329ef3036c7bbc15b07993dd674c8cf29ee7136c340822c9ee30f143934f5f9892303c6a48d511ab2122c41f8f5f13713dbe4198abf1356253a6bec58f08fe1a2c4968d7c9edb142c7b5c47f0d1624b46bd4efb9c7a3bea7aece930fb938c66428e309d7b3af41968d451e4e189c7ae848a9ed321544674f6786261e7a7b2c16d00fe15f415484f70f253c066aa8f0106593d8e2be84f69e7b1e4c79e4f61857e2b227afceb70c4e3d7634584a90a161e927adc7d1101d3d6625486269eaf12d47a14f559cce26c27a9c8c50c45369e71d8da69ea30fac1814f4f82ba01a450e4f4d959e2c227a5cb491e930bdc6d7c17f1d8f3b1c15d8d77807635dc6d7831c9e7302fc49d8f3913353d1e33d813b09ee3d163c988429e871e4c2158f418cf613da79fcdc912b6010a79ec2a900fd35d62028d7501753cee52888de9e7319ec50a84f702da1e4c79782a905c601fa798c5b10ed53cbe5728d870e893c3e43a88f49e4712fc0ae806899a30fac0c14f019a9235642458da1937235cc6d0862699e732646768cf31a7e) (ReplayFast.packedGroup 6 0x412e73f8132a09339fc19350479d4a084a822cea50bf1410e7578384a0833a4404f503f9d2211ba81ece91152140ee748828aa07338244a550379d2a128a81aceab021140ce75585e0a0633ac44ea502f9d4a1e5a816cea5006140ae73d828ea0533a4433b50279d222082812ceab1131408e60b895ea04339ec50b4d9f9cf615fa6e5ce7b0cf935f673d81909b6b3a543504d939d2a290a75acc2510393ece71e80809b873a443eb4db99d5601426e6ce7b03a9406662d8b209ba738746e94ea399e23a8c4244bf797ee40626bcce851af13f867488fe09b4f3a146d34d3f9d3634fa797ce9b1e5d3fce7578ff29c73324c71c4ddf9bde377a78bce1f1e2d3fee7578ffa9eff39fc7bf4f159d563c527d1cf8b1f4536466c884309e433c846e680f306f217326e6cdcd03be11b42e64dcd92de0fd40794f219e4237344b7802901e537360ef881f0b993c8607987650b99373e6e78f210b9a10940794f219e42077c14485cc9e4325bc59380f29b9f373c790896f0f1603ca790c1df0cea17326e7c5cd0fb603ca7b5ce9108f607445484d999d560dba6c5c16d142a266a659c52d0d09374e7458067052e18f27f1ce351fc536b66c7861f18ee36b418981ce9b6f31dc6358db70626073a75cce8711a936ee74385209de738ec74282711de5375669989ca9d9f3b3c4b44d7f878a2112783c99f17ba3fb2786c55713361f8c4114b6997263b62761c9391d5634dc60b8e75030a3b0a7e6c6e505de13847e68b6916c63c327e6cf071f993f7643a88f5086a3f726d9c02d061a063c7a5c24d1e96037c1d98db3063a35fc2738dd50cc93ffe7ff81cf03ea297c073863f162a20a42808dba9f1b3e346e98eb89ae73e346b9831d1b6632be1d984b49f1b3e346578bb506c936fe7c68cae9f6f3edc68083711b7e11741114fb786e23edc0488cb30bca36fc22e8d8a9f6f3edc3ae89b89f6f2a046df4f8d9f1a02ac37e8195086a23d443a83c109ae19547db81ce9b8f1db47abc0a31b1b17d46b8c59b1e331c445b8cb7108963ffc78c4f8d92421fac39c82d116ae0bac0b88f8d1ae236341d98f57137d35c66b88dc718a226fc421879309ee19ec215872b0b72315c6cc4f8d9ae2371c6eacc5106c935c66e38c571ab136fe1f28cb38d7632cc0ab876d014617d42cd87111e3231a45b8844b03ea297c073863f162a20a40918dbe9967055c3b680a30bea166c3888b71089607d452f80e70c7e2c544148cb306ca055c3b680a30bea166c3888047100235c46ea8331035a083c549853f06fd37565748dd49e33073c5b8844b03ea297c073863f162a20a42808dba96e3011c40084111ae1366e6cd88010c2631d45b882e49b37366c6338f189b3731cc0e74d719ae2366c5b38b0f1e3135c66bd82e49b031e946c0850a9b772ea45d08dba9b5736ac7c68d709b5731c46d582e49ae335c46328f189ae331bc0e74da39b4635c25bbcb73028a12741cf83131b352dce5b98b7196ce2db45b884309b572d9c5b680649b1b30346c64d9d9b3a36ac5bb8b631b9136765b78d9115a537265878db09e27343462b89b89af731dc6bd4d919b223c4c0798a0f07953c4e789896f126e03ca789c00114660f2a6c8cd911e26000434a83ca9e2725bc1c880f29b2303cc0c583caa00b2f6c7428bc9148238343204b7396e22dcc8028d909b372dc45b98d9a9d6f3abc16a4d8f9dda09cc63a8c710ea62bbc4fe8d8f15a53b2671282fd0b113e0e63b8d7b1002011c388859b0bea028c3b68ca3176a0d941a68a571f06315c764850b1d6e1a2c623848a9f07313c41f4edb99d6339c76d4fe39d3633b467381511ce624026d9c4e71b5e36cc7f18f951b163e0c4dc4caf995e2eb47898ad298a331546288c4d188a3682765cc571cf635541478ecb182e17046f78bef17e22fd46238c4f17ae37243fb8263154e12042a38671021a2d3c6ef8e031bf6257c09b88cd1b3a3dac6e3817105d62d5c16887390fd624846e781cf1e3202ac4f98f211d72085c1b28cab0d7d35566f78b0b154e1fdc5f78bf517ad3c9e74389f89ed73b2c6dd8c69039e14044148b150c7e039c52f81f516ce31ac1728b6518ce2b4c2e08def1816305c5f78bf117ea311c6278bd71b921fdc131854d1b8e2a9c2408f6b03ea112c20887110b3617d4051876d1e4e35546a68d451a062ed41b2834d14ae311c6278db91b993dae7b581710a8e19c40868b4f065a142c1758ddf16762d5c7018dfb157e0b446e18739026e23343f5892101563c4c1b28fb304d23672765cdef16ce2fbc5fa8c5317ae10fc18f88ef182936764458d9d0ace360e758881a9b4b36941654f53990e32243344d9986ca3d2c126818f061a00b434c8d9911a226e468582e4a027305c6f78dfd20253b0e0b08ec31ea60dba659c123073e12740a28cb31b0631a40e78cb3195e32ac65185011d963ad46c94d839b0636d2789ccab17523c4c10b86be9f6f31dc6e282e51f6e04ec6228c4d108635f46e58dc91b3d35f66be87929fff31a40fa8a5f1b6e039c7ff8122a03f332c664820d1cc2172a679ce9912e633ca7abcf57108540766478d330e7607541b7901b9e7607ca80ccbb704813e2e6218c41187e3e2a6caccef19ea236a6e3c9bf1b8e210c60687931b2a35f280bcc07180230c42e0856aa02b2bbc32e501392be37ec0f58ddf0b22)) (q (ReplayFast.packedGroup 6 0x46e66a086a920b5405e4168b93202d3bae7428e61191e38ec73d87510a96266477582d69fcb38ec74285631fc946de64a8e7d065d3ea669e8fa8a36b34f4756819ca3673a3c67481a8a3632f247428436a35f2f2474287eca35b2f247428b169deb2fac7458ef4a3572e2c73c849297f32fe474680fc9ebb301c7ae4fc9980e3f228d4cc011d4216b25fdce8f17f608928d3cea119de19628d2ce7d173225d28d1ce7d1732221a8d0ce1d1d161fa28cfce1d1d16019a8cece1d1d1610ca8cdcbc91d0a2c5a8cccbc91d0a19028cbce1d1d1609528cace1d1d1618f28c9cd3d1d5a288a741ce830c0146467458ce50b79463e7448cdf049d3c2e7548f0aa31b39e46438582973738ec742896a9e4b3a147924c7d9d0a38ec63e4e999d0a38ec16b4cf59d0a38ec2e54ef19cf63bc2749cceb1d2633d44314bff97fe3a645cd8ade9c632e5c29685fd1c61462e032854513c61d4c6c24e399bda23143ff8e389e372e5c46284011c61407e742901e9cd73a346738e6a9cdb3a346738e6c9cd33a346738e689e27373c78d8f129fb730a46038fda9d6b2f6440581891d6946265ec8a970aee3ad28c3cbd90c9a19cc75a518597b2245c75a50779c12237483b4fb3982e056c4f88fb2a307305c29686531f65460660b88c50ffa3eca8bfcc1708923eca8becc1702de3eca787c3b91e1e10d42c24f67839e3d9c35f4fd39fa6073a7eecfdd039d45ee0e78313073d45e60e785010b4d45de0f6897d12c945d6165886d0d3e14a26d4c2cb10da212c6d4517385961a7c0a24fb1865a3ec44674fb7865a233c7db83a50e3d3c06780832ca2e30cb41d2833e995f1034021889d12b536be20683651b5e32ba7ffc40d008636bc3d84f2b9e561032794cf2908193d5e1b285571eae2b3c02f4f4986ca010c7a484b49f8f0d942738cae9e9b3d341b24dc79b8e0d341b24d8d9b1a0a340b64f6382da3d2c7b14d7184ca3f1c6b84db385ca01fc6d98a3702754006172888b20023ffa7a2c2e51e8a04ea8b7c6bf02461e7a8b6c0370d7d45ae24580bb0d1623027bdcf7b09153e5e05d883f1f2e23027f3cfe7017545a63f18556a2cf1fec03f8b71165612428b2c7fb165602fa78ccf19072a1fea7bec07f1efa2dc27dec9b91f7a088a6bbc9b9119e35dc3134f5b9eb626e28b1c9b900a602428b0ca0504453e567ca8222a2bf010c27387b0a2bb010c4c5895a97af202c3258bd69bbf202c2748ddea2b7202c223515990162c0a8abc80b11ed3056321872f1829381632183df1c094556321810d1bbd454e32186c8a2a3190c3b3514f8c860a92689c15b0baa344a66dc15b0a1e336a8a6c15b16b9452e0ad875ea29314b40f88d12a28f14b40958cda9c5714b442f8e2aa28b14b41b951438a5a126a8a0c52d094144fe1e283d51a252dd61e286e316e944f61e280d71c5544ee1e28882a2730f14062513781c60be46ef513581c62b52899ca970bb63812898ca9713d62f5a897ca970ae944b654b83f2a2572a5c13b5129952e1cca893ca9706ad393e2e9826d1c9d44962e988c319b532de2e985b7196d448e2e981c31c5544862e988bea23f174c157511d8ba628ea88dc5d315f140661f58023203135761f586491ab944661f5851d0271445e1f58867196d44561f5889316e9444e1f5858ca2230fac0ff510f87d606da886c3eb01f1442e1f58788a2130fac2a1510787d6123a882c3eb1625440e38488ef1829440638483a0a1ff1c244ee50fd8e121c3a87dc709088543e6384859ca1ef1c242b050f58e121bfa879c64d06a23052878c64d002e38125fbc64d13b62fda877c64d131a377a876c64d0eb143ae3268a70a1d321b41588338a1cf21b424e8528a1cb21b455b8da89f9b2b4c398841702f540565698731202a3f32871c8c513d23572870c8c5001e344a86fc8c514ea393a86ec8c50c1a336a86dc8c5058632da86cc8c50e4a38aa86bc8c51211435646284cea1a723140e250d1918a1d1a78bc7c71e2d433e25c8c14a19b0d7470250cb84c62f5a864c43f17ad431e2a68bd6a18b14dc5fb50c38c8a2fda860c89f1bbd42fe2f38ddea17b01bc6ef50bb82ce357285cc3611ab942de2a88d5ca16b25e468950b38db6393a858c44f1c9d42be4d78cdaa15b072465b50ab8d7232da854ca55196d429e0458b74a14b1ac471550a3929e2afa850caf7101d427e1008a56a13b24ec05f509b89ae0f0284cc97d0b89425e091839e9f5b12740a24da38aca368a6c2c9fd1b47114c6d14da1989e315c6298c471b41404e62b891e9ffb404c7fe4f939d0a3e4a7afce911ebd3bee7488c171a6e3bea7f8ce7f1fe13b267578ec8977b39ec5de4c2f9d0a30bc60b851b1c4e361274ace951f59425674d8004a1273aac57a50919d561f3a847ceab0eb542367558418a1173a5428150899d2a22ea843ce951345421673f8aaaa1073a043d150819cf6247283fce8100713a1e74389c2a0fb3a1c30b507b9cfe232283cceaf0b1141de61c8234a0eb3a6c2a950739d5e21ea838ce9b120141be74d8168a0db3a6c1b1506b9cfe028274ece9d07d941a674e8110a0cf3a7410350659d221082831ce91160141867488242a0bf3a4402b505d9d2218ba5bacb7509bd416e66780d0a0b33a1c0bb50579d4e24d282aceaf0d95414e75780eea0a33a0459c504f9d022532826ce810745) (ReplayFast.packedGroup 6 0x4a6e3f88be9027a372a94cd09b1f1b3e3432a4f1f9e9a3c7c114529797d22ea494acc7721363f7464d8d8f22da439c7098bf124fe2b848ca4eed98ea3bb463592939f9a2d945b58b6f1b454a4600691fca51f378c93b528d975245b2834ccb9197a214c38e8da120d13b3e72e89a70dde3adc767925aa5173e5479552899a0a47ba727d09d18ae342c7ac8d810fe2393c5e78b911db204f46e552879ec2450c6748ce718d63f84717d05d066e38ba727cc571a163d646c087f119fa3bbc2c381611f4e393c6bb50699f5641a494152859b1a335e5da8f4c9c9f147c5f6902099fb2f7c09e9020a3eb49f46828cfd23e941a664d8ca11cca328c74f927d24ea363c63b8d0f18ea33b46738ba917e6311c6278c53176a3e347c88f4d0caa426c7ee916d21ce043c58f80951b1a3d5c8ed8f2f1ce63974289812f08123e248a68f5120d20c644d3905b1f06393c3358cd7238141a672e90691d6e35a43358f82a50749f4682916122b94a065f38489206549fe93e92751a1e314c8e88f90a4fb2ed46e3527b99da339c73b9074a4f3311c6278c5323b949de2e090bca4eb427c62b8d051a163ef2939d08524e3453c478526f853a33d2936cd3700fa460a834cced19d241a2935ce17236149a66538ca521b148ce3328fbf181a48ca933ccf71e5549966288664a4c72c3c0328d912245498639085ed1e2d497e7308cf4a4bb2cdc82c525b8b024642715cc9f193a38aa8e7d0e7239e36a292cca2519e9495e6818f94a4ab0ffc8cb52538cca31446048f9519ee36ba928cf8d1fd1493e6558ca91ab949368298f371b31492e35b8db8a4931adc84952479efa402c6df8f4ca48b3d0479e50f7971a2d1c5de5243957a273c91a51a3994232a491acf671b4949068ec8ba917423be68bc8fd3193636927b2c34523b53d2e7a581ef0f723d925b8cb71001a170477c4ddd9bba2dc28dacd1902c62aa48da522d9b563e3c5d89001245a48246cd8f091b6237248ec8dbf24823a045da8bf517e62fc45d48ba11dfe3b645c68def21323c8c70e919d15c205641a988f123a2455c801915b17ae48f47a6923517e24674478914f06a62b842a3815923a22e3480191a3210148d67b38da5246a39e44698839247e3d3c921900b1e3232447328bf5171a37bc70e8bd717b2315c6298ed91c761a2472f89fb17361f141e390dd1a5a164c8818fd11cfe35c45c68b61182e30848aa8dfb21ee45dc3a5907d222a34f405b90e0a48743946f18e131bbe40ac6108e04a46b2e3484052419db245e49208b8d09c6267c09e919d246a0d4a920cfd319362e846d24f27878e3f4475c51e3a2f6478a702d14f209638141e18f26a47f38448cc51e79cfa1d2c8f39176a2e348bc6d350a1976a371c6298c4f188e33e46a38d4f1e523dec8b890a0a47b368462b8c531f7e4584680923b9a0648e67c88f5a9d6b402c6b881351ef9468e76c883917ea2e346f78e1d17ae400c8ab8c5718a63bfc84c8f2322f640ac9148f4f234637ec6ef8c212205468e64d915b17e62e845c68def16c2468c3448475176a371c62b8c53188e39fc72f89fb0aba2e6c3e283c719a23f4488a90f722ee0e0475c907d1f7635046908f9121c2273c7ad8c1722ba1df475a51a39b52378c8258ddf21e20f0c6108f2787ee2fe287bd0fb21ee2fcc5f88ba920b23c9c03d91a2a46f3a7c8355235a0064202919cf2b19ee4582615cd8b1ef930966128c2b202148c6709904aa45f44541e3522da45a2b84910522d97e23a048ce522ba10220e4914ce112331489e0de9198a44b4374911cccb18d22ad43e28b9b19ea0cdc716522197422ea46298bb523a2487c6e38d111f2247a290fcecd21323c8c90e8c9b1ecd48768bd8f04a43730c486351d1989e311c8e84f8b9aa6352c7c591f11f4548668b68f04a42f354c6a58fcaa40745ec90152159cc231f2909cca9194248467e99179173a3692901cda924064392907ce611de548366548ca116e63f74905cfad166a45b45ce9172a4132d945b59207961e462a902d0991e4645ec6548ca11d9a3c14901cb9d1ecd371e6df8dc6a40326dc8e251ff9c5247128fecb9323f737ac85e51f9975a3f327e5c58f1f9547de6838cff23eb302c8f9d1611e5147c675d8c491d8147be7ca915ea3db426479188b919362ea48b651d998d236748ec8b6516d6462a8f5d15d1a0e45828f4d09f18ae341c6868fbca3cf382c8e483ff02b243dc82c51e599f634247ad8f28a08b300460190470f9241128f1d0e51b52326c7b351e19b1e476487051df9ed247767808c6d98da3b128edcfe71f4a31b66a18ec0a3b331cc8ec51d3a3a63d9a80ad01518da1cc43a9817a98db319c6368db0a3b33c246ed51d79cb22e6a8eacbab174636b28e9d17b19363c12759cbb3175e36443f382531d6547462c78f6ca39f327c64e8f091b913e067488e3b1f013ace58780651d65473632f8e7b17d23fb47ec891ca3973aac7c94f039cf63a147814d8580ca15144f18ad3082e36126d1c0650a8a278c398804b1b45472670e8e8b07fe18f27ebceab1fad3e7e2b18e911f3d416e6a085d31492416a7aacc59118a14447aa50399a7623143d09038a38f3504462885720b5408e6f881eb204547166f881dd2045470e62c812d1ea9470662c83211ea946fe62c80b31ea946f662c87071ea946ee69d82192071)))) (q (q (ReplayFast.packedGroup 6 0x3cf49548c709967061484952a98c4a4aa48ba8e5d012a35d2638d2b91cf231dc94c8fdd18ae35646eb842b213a33a463a8d0b18e233ac854916d19664a9428f8e4f17da3e9c88d8d76a55331dc94c8fdd166a375c215900b1d3e363c6878ced19ce330c65f8cc50c4a45d40878b1f012a362c8b48d751ba239cc40c86f31f5e3b5c7978ecf9d9e358c8c84ecf9a1e342c76790e2a1572e2c63a8c6b174a08ac6c24fe398ee4a647ee8b351bae10ac6c78d0f18ea31c454285eb0dda45d46c58d750c4a3f8c7c490aa9b2b4ae473c8c7725323f7462b8d591bae10ac6748c751a1631c467588e1215245b465992a50a3e04f45f68fa71dde35dc491911b8d6e422a76ecc7718ae41a46298fab1f464a647ee8b351ab2375c2158d0b1eb2402c74f8d0f19da339c7d69173173a45b46618cbf198a189447090e92512043c58f80951b1645a46ba8dd11cba39cc76788190de63ebc76b90e32322358c7974cf18b2a0fbc4c991da99fb33f47778cf124fa49d46748ceb19ce4ae476e8e790a3e3da47d38d330706422435b81991056287c88d8ee71e7636548498cd310d2024a957c7d920694ae66e58bcf1b3d4756687927d24ea41a477a8c531f223a7c6bd8d8f18ae31dc68591d522f6487495c8fad1956330c65f8cc51dda2e3c957906925723bd463b917b1f5a3bb46c7921d23aa314c74f8d7b0fe24a9c5f68bdf1dde3b64954902d1bc2439c3129250a55f163c6c08f591f563d34805909d04523fa431288e121ce4a0c6f08b1f012a4a5c7ab8fe71d42374472e8bf710322c2c7d792a717da46441ba8f68a55332ac6eb842b1af6363c62b8d0f1a1633b467392a91f564a247ac8d7711c2273c6998fe921ce08a495792bb213a3a8442c8ec51b1639dc50491c0a55332ac6bd8d8f18ae343c6858ced19ce3d34805909d04523fa431288e121ce4a0c95792bb1eb235dc75088591d8a34cc9428e77030a47067978f8923814a9e5c7902a9deb368477a52bb8d564aba677cf3b21593a9676391649deb41a46c78c771dea3eac8348d8f18ee3a9467792bb1d4a33bc8348d7b1b1e31dc65f8239198a052c94c8fdd166a4a9c7d592b6a54f402c84e82291fd24a9c5da91f51f563a7c709810f150a2c7c04a9285248e3d5c6e880990de6119c7b08ed7229a49fc687927d24ea3e4457092a91a9217b41c791daa5772ed47a6900b213a08a432a909b1fba3f3a77ad2830a5e4a647ee8fce978f354c6a59216a55f37845ca90c2a54730dc78b4c639bc6094a7e7cba117524862954d2a919da339c73983f920e2391c6a4927d24ea343c75888ab071e3adc7b489a71f9d35265f891a09d4b3a94114909d20163eac95b4d519aa2352490bd2b11e013a96687927918ee195484d8fdd1a1e49f493a91f51f223eac8348e9f1b1e31d46768c7119ce36fc5da8ea502960ae4930810f250a3cbc2898cb7242e31dc84d8fdd18c62ea48b64ea59b7e31dc32a909b1fba343c93e927523ea3e448348d7b1b1e3fa47528ca91a96354c90b8ae125464abc687927d24ea47d47c892a315c23eac74f8ced19ce2f1c07a92851e5e26cc8a092ad1dde3b6464787211db63aec7b48ef51d814abe8b692af1e093a9663b909b1fba2cd47d590691b1e3a9465f8239198a4a5c9534ea59b7e3eac5da8f4d20163a9493e927520d23a7c6748c7519da31c467390a9222e3d8410d840921063cbc0a192850bd6491c95490611d4e152c2608eef1e323da45ee88ab186240cc4b6927ea5634ac476252b99b1e3b3463b92b4a56f2ed46e78f4ca56b3d9c5ce921ca5673e947f392b1987e3b02930cb3522ea439c5ce916c98c73d348058e9f1b1e33b46758ce721ce3c140878a851bc24a149238f2f136645048168f190a963b1a816cb951582430a957d2af233a46845e78bdd1bf6430c5608ed8a55f4a8c57092af2546299c5708b951582430c8168e031bf6318c8cf8ec117a2498475d52af9db22f74090919f1d8237f46fd8ebb01a6430c5ea8f169deb13f477a52ad97ba267c8ce4bc7a546299c570902d0dba2f1c760919d23423aec5e88dfd1e2d4a8e2f6838f25373b0475d52a7974245d294bcbb51b7e3a7c6768ce7021e2c7c9428f571e5e37447a88408a0d33a7c93e92751af6363c63b8d0f1946326c83492991fba4a5c253833d1b6e494493f8ae11b423eac8fa92831f224a9c84e900b176a3d32953c229176a19545d48bf1188e313c93c916d252a439c5ee8beb17c6384c0878a85012a3bbc7b48f0f23424a1492391db0a9634cc7308eb1254d4a5e8348cbb197a35ec94b8abd253631dc94c8fdd19362ea48b6529b9f5a3bb49288da11f5647d4941929b17224a8a94dcd0f24fa49d47c88be919463b6494d927f0fe22b849508a2f1b954a5e5da90691936328c6bd8c771b423eac7a6900b213a08a432a8fe921363f7494b8eed251a3eb2955cceb19ce34cc46d52a999d2339c832852720b94a9e73983f924993bf661887d91df94a965de8dcb172204f476c52a397d249fc3f8902aa5433c8c94c9195233a381c70a8e0b1c2222ac2f6838f1e1e476c950900b176a3d32950d27d24ea343c6758ce7213a3c6411486551b7a49e47b48d33041a08cc9378f77109d4a6e687927d24ea3e445f48bb71b5a4a6c09e899f253e46741a990031b954a7e2c785ed071e3db294ecd332395) (q (ReplayFast.packedGroup 6 0x2fc49504ea5a4fe2ea43f8825b15c245b494a90e70caa384c1149195213a3a94517900b056a03247a691211f12413c84092311efe2e346f28eb3250a1ecc797828722d148667589218a49334cc92452198d6e34cc8494b8fa50e35ec7fc8b8f1dd94ade5d09287252e372c59a927d24ea363c63b8d0f1ff23bb45c892b71956326c6619299243a3c8c6298f911b4249fc3f8825b14ce48646c792b7193649fc5708da11ff23bb46e58b3517d242ac5109283139e45d47098bf1232942ae5f4927f0fe22e4481552199af64864312928322ea28846018f4d201642741148655175a2ec46238c4f24f240ac5f28bed1efe4ae47878f6916fe39641298de32096386c70791db255a36f25d2c5311f694ade9438ff91dda2e4494b8dcb1b1e4adc5108ba5250e3fe477692b714422e446e58d8f1b4249fc94190ab24fe096c3f88be9252e372c6c78ca3157a2ea48b6929521ce1954114909d20163d345d78bb3210248c47bf8b7f18c542ae78290ab22d92e966bd8ba51442214c6d09282974b3c148b68ba5174e368493f92830fe2096c52392611efe2f040e5908104a62f7c6f18eef168e42f295bd2871ff23bb46e58d8f256e3c7c84e82291b7e2ed432a927f1b6e3f3c12d87f121362e4494b8dcb24fa49d46c78d0f197a32e465d871d17522eb45d8927922da439c7f0902b18ea4ae47bf924717ca2fb47778b7f1e1e3da41298e591a66058494892ab1fae4a140648f831f1249ea78fd2871ff23bb495b8f1f17221cac21592971b96363c62b8d0f201631448fa927f0fe2299c6018f4d194635447828cfd22d9300e6018c01208d3c7e94b8dcb1b1e36849418a4710a64984782916d24fe1fc412d8f1ea56f4a1c6bd8ff91dda2e447fc8eed17d249fc3f8902a9af735ec7f48229213a4adc8054ff99b962cd47d6917319362ea48b652879b423eaa682cfa7178f141479e52ad86ea08345ccd1911da249ba6b1d0931ac6438a5c5cde318d72e4c93b4c7597be096c3f88c7518d64ae48158f7f171618545c68b991b093f865c8825b0fe231d463592b91efe2e2c5cc8b7f251e361278fd2b917823dfa90ccd7b11c24942834caed1a663e4a88fd08f1dee49ba94bcba1252e372c59a9173223e363c8348d7b243236847d592b6a433402c84e82291fd2052c7e75069976a36fc6d08fab1b1e4a5c93f8ae11b962cd48348f4d24324a0c50881b1248e3c7c83481b11b962cd494b9173223e363c7828e971d3e050c11c8fe122da12bc9568edf1dde3b646478603178e35c278fd1751c262fc48d04bc78152373290ccdcb166a4a5c8b9911f1b1e14bc7e75297994635ec6d08fab252e368464d90691b96363c90c84a7067a4a0c0d8927f15c22ea45f8916d178e468294bd297223e03347f48bb51e3d2f1e70990e6a52f31dc7d68c9b25323f745d4916ca23f314c6c7906924323bb488f8f051d2e3a7c93e92751af6343c7c88dcb24fe1fc46d08fab252e36847d5909d256e402a94bc2291b7e2ed47f48f4d20164a5c6e58eed20d2363c510928311c23f3a94bcf19252e372c6c788e11f9d4a5e9418927153e1df494b92471ae232a45e3916d1ed23414943812920a134166998d531a9633846548cdf1db22f7c6768ceb19ce34147fc8b971c5e272c7258e4d019245047c4874f20e2469a682ce5b0d6e3b646748d0519da33ac6738ec71d2a0ad438c80c90bd23ebc88e8ee51ea2443c8898f712322401c83083751d461e448338eb92325447e6d08cbd19463a5c74f8d7b19d2339c6358fab223e3eac651909d20162ed47a6511f84522ed47f48f4d10a61c748059283124e288492391d5056a447c06452199b962cd490c8fad22e6326c5d4916ca433372c59a90691b1e3bb45f4921924fe2b846d0914b17e246548ce8e13036245d44e79282a297372c7e78d8e9c5f33746718ceb19ce272c66d884ea23f447c7b88e2f20c148667768be9243242748058ca3229636847d5514b976a3d3290cc2290caa3684834927f15c22ea45f8919d252a06c455e9282a3ab33ac6738ec71e3142ae57087f117d22e448408bc5027a42ac8ca8eef21ee3bd66fd90bc9d4b33ac6738ea4a0d32e848348ef51b962cd48ea91731dda2e3e5f4927f0fe22ec45d692b920562e445c68ed90c2a094a6acd06b1b0e414a628cc511ab23d326e5cc7725323f72845d09d1e9a402a8eacba120d2363c78291d50452195477a8c531b423eac95b8c7721363f7476e8eed1af63fa4687927d24ea3e4493f87f119d233ac95c908b18ee426c7ee8d8f11c23f3a845ce7925064a5c66f8ce31952422c5ef8ca9194240ac6e58b8f027a4862845cbc722da3bbc952851f17da35c47b486b70706422c049914b143d4a5e63b82290caa426c7ee8b35176a36fc74f8d8f188e313c7e78cc3197e33143129175021e2c7c04a9297250a3d5c8ed8dd11cba39cc40c86f31f5e3b3a76ecb35174245ca8ead09d20164adc8ea8d7b24a23bd46878c5324fe427476e8eed18ae3eac6ac8dd708563e8c94c87f119d231d46858ceb18d64ae473c8b8b1b2a2e7c9538be517da2f7c7878d771dde3b6472c8d33179a36144e08fa707061adc7eb908b1056287c8718f3b1965365677a8d0f20d2314c93f909d1dba3bb463b8c571f563e8c94c8fdd166a35646eb842b1e82342c7ac87f11b1e3c146ca92891fc6) (ReplayFast.packedGroup 6 0x314684f90bb1a063ef293dc165217a466c7468ea720c548de7088bf11db22f7c5da8dc717622ee46cd8dab2556413c6e48e8124572e347088ed917be46541a99157200648aa8c2ca9f204139065768da71f0e246c1e38fd119a21f1472f83811d723eec7218e411a8241ac8708a8d022e34dc8c051598d1227ec6d38f8712362e346f78e5f188e2fbc5fa8bf11db22f7c740919506a623c489a915920062f5c8158b8d070e46146108c1922aa40fc6f69236a03f1a244fd8da71f0e246c1e38fd10aba397c76c8e81198641ac6f68e411c6a3ae46c691770776382c8e4912921813c9e72f8da118a6313c6238bb51b8e2ee490f92ab1996333c68891e923d6382c70a92791f2222ac8bb91db1ed224141c08f27203d4aae6d08bf1243e48848f58ae10ace46527f0cbef17e637bc6f590cc9e3f2fc476c8bdf176a371c5b98e11139e360c2b392852329360e7598d8302ca47426c1ce1118ae314c6278c471806466c244870d1b0630545064ba7974248648fc8b731f1e42647918bb9193608e45d74c63a2ba19948b08cf7195d2ece1949114975f45d48ec91e2a12f369484b91791e0a4762855d19522d31f248cb528586a6455c0ac8c5718a62dcc8cd870d22053ace8ae8da1247748ec6809160a477368462b8c53247645828f2d1d11b02315c629909f1ed247948508fb122c5413e9048f08a433326c5d09172a3f32e845b98f8f176240545dc8d9b1b56487c63491f91b61405690490149d4b3c648058dbf176a3d3295bce81256d33b618b8d7ca3fb00348fe4cb39f4e358e4698d7c9fdf38646ba51d5975245b2844c8cd1a1730d48e24c7597920594863821f23313e0e7208eb8971f242c74c4eed986a47fa8f9c13723e5446e70b8be70912466a76dce1723313e865f380b923353e367c68dbc9807386441e919a99af025482550c59bbe43126dbcbef218d2f1e0b085f31b3133a67918e591ca23c3c8028dbca38713748e14df99bf237dc8634ce797ea44c2822ce1323294a867698b9aa52f49e47b44f6d8b1e2fac8cf8dd304123db2636cf01071e17b463652b19e02061404b92b09b5b3c04377866b256134167a08d05213949f66988d0f9cde3d528a9d1530a75477e4699020a52b1c8461b8b231c423c5a93fcf0108c615cc9584d7ba32a28bc84051f597220a6c8154ceb97be3eae09e90809b1f22ac7b44dcb8a96373295bcba1256e372c6c78fab19d647d46bd814b1f9d4a0e04b818506ea4aca8facd8f19d6314c6d091f5250649fc57092b71b962cd494a8d8f19d649fc5708f05256e372c59a8ba922da08e48ba8e1323be2ed47d58d8f18ee33ac90e8f2318a636848fa928309da343c93e92751f220e3c2f691db1d6236b47778d33256e1cec6e58f05175245b494c8b35047245d47098cab24fe2b8412d92971e9a402c84e82290caa2eb45d88bf1232a2f8c787820d1cc236647bf833b24623ccc6f1926f04a60ed46de51df97e2468294ad295047245d470991df17e2468294acdcb1f9e363a8efd27d24ea343c1c788ab0bda477a6d6cd8f19d6372c59a92b71e0a2ea48b6823922ea384c93f8ae117ba2fc48ca51f59b1e33ac95b8dcb0a5e3f3a675cfab0e5610ac7a092b7252e372c93e92751b1e343c6518c9b197a32ec253833d019a35ec6758ed917ba36848fa92831f2236b493f8ba915c2299c8b692952542439c32a81211c2608a48cf909d22ca3ac445584ed0bda402c8ed8f4d1b8241147b48e9719ce34cc38c884f1dca3cec6748d991f4e0fe45e34dad975236b2675cfab256e03346bd833d197632f4651927d24ea343c6758db70d0e180c74b8cd718063e8476d8eee980749e47b44cd799ae35c27d0cd8f1b96326c5d4916d21ce384c93f8ae117ba2fc48ca4edb9db63e846744db79a1e49f493a8da123ea3e446758fab256e03346bd9299067a32ec65e8c9b19464a5c6e58d8f1b6e49fc5d48ae114ce45b460190e71e9a384c805909d0452195494a8bf1188e313c93c8bdd17d62f8c8d08f691dde3c3c75884ed0e7634cc76d91db109e083479d8d9899d74adc2538da125053eae6d08faa99d333a467580a9223537565ee8e13233d339e6478ceb19ce1cec6ea52b797424ada7fcc18521c54a1e7a19050a56f4adc76c9287252e372c59a8d8f1ff23bb45c78f83195632a464d8cc519822384312917518ea2ed46d092830efa2a7c74b927d24ea343c6748d0b19d63d348058d711e3242244158a1f1dce3cec93c91d51ed234cc7f786b71ac531d663a927e9f07363c7c18dcb1f9d3e0e95b8b8f250e3fe4776927d24ea343c6518cbd10a63e0c74b8da125062a7c3be8bb51e9a402c6b88f1923aa213c79d927919653e0e5c7871d1ff23bb495b8ed9252e372c6c7927f175245b463a90e699673da46998fef0d6e32cc7c14b8fa56e3b649438ff91dda2f7c6e58b351b1e35ec5c78ced193649fc5708ea5250e33046628cab256e273c5da8da125061df454f8d0f24fa49d493f8ae11d2e3b645ef8ce919d63d348058d711e32422450f8f3b17e249e48ce92191ed13a968ba8e1317e24652676cdcb1b1e3f3c5c78e97250e35ec95b8ed91ff23bb45ef872b08563d0494b8dcb1b1e2de46768ce7194632f47528cbb197a328c9438d7b256e3b647fc8eed17be49f493a8d0f157a314c93f8ba91f2236845708dad2506))) (q (q (ReplayFast.packedGroup 6 0x206474e8d69232145467468f4d1d3e454474f8e8d1b8e07bc087892f195e3d5c01588cb20c945466c6906f1e5e390c7ba89bd1d71407e2c38e929c0b383c2dd9084a2b72e3476c8bdf1bc637bc70e865f1c262fc45f9919506a6151c478900322b6377c878902b184638128e6c13d133e47326c1cf571b47152c4658dcd16eb2dd400852719c263c1c9388ff0a283384c8a052739c2649cc8ca52ab9b2e340c7de909ea28305f4087919524e248c25d3cba1174e43a48a08d9b1b5647545d892ab18d236c46d191d916e63e3c19e9060a5572dcc7c78bb11b4e392c19e9014a01b38445ed9005201a472294fcecd21323d3c5d4916e9b473f345b28b6b1b45479e68f8f0a9f6734dc36a8fb2a1d343a48728b731f1e426479188b923122e745db8f6724c247628c4cd5123b2439c8f691749aa342647918ba923c545065d08ba723aa2dcc8a08f8f19d62dcc7c791410e3a369a91fd1e919963334815923f124e33448f583b71e854a763be8a9f1ed24a746b84ceba3b21c74830522b8e9648da889cdeb2225401e8e88eb2a3ab08a432a909b1f5a45cc8f68f8f1b8a3f748ea5141a2822dcc7c790011db22f7c752922d176a491c6df8f4d17623b646cd8dab200e31a46d38abd18d2369c7198b0f171a2ed492381791b7e3d3476c8bdf1d0248ac67591850fca2c2c72f8689225233f478f8f871a7a246c3a5906b1bba37ac87781ef0fca1fc46e38c4723a235546a8918899d72c3c5c68c691db22f7c915902b19d642048c28fd31cf228e441c868919fa3bfc75a83c7222a2fcc8f350079b62413c7259061157a2ed46e38bdf200e4a7c3f892ab1d2935061048f1c9b1f47a46888da124f2363c8f551c79be6471a69dcd3b1a8242c25e3cd33178d41a68e88d81213e315c8b18c531ed23ec46818fbca55747a46888ecd21322ea46d092ab24f245bc8f58e071c2222ac54f8f4f1ed241a46b84e2f826a0a6488a4d5191563aca6d3d0991e4636945d48f66a28336fc752914116e640047c78dbf1d4a31a45dd8bb51e9a369c6a88e2f161e2e34740922a9b4f31a45b990011f1e3b645ef922d1d62369c5da8dc7161e2e3476c8bdf2456159c6c14da7a30a27ec3448da71f0e1a2472f8f8f1b7e366c6d5891b05560b844d990a9161e3b644fd8da70f8a3b9c80f8d8115c21fc46488b8d1bde387476c8bdf1d0232f481590811d2e28bc4639195218e37ec5ec90bd1d1a1f2a80fcbb51b8e27ec6d38f33067639946488e3b0f8a390480f83c722163ddc7748e33161e2e346348bdf1d0232f481587e500c244a48a88f1f1a7a1d2c67785930ee213ac86e91b51a723a1c6a090ba99df1d2c71d89fb1b4e1f14720923720fa35043a589fb1b4e3ccc19d83c722163ddc77487c51c7631a480f91b5071a437469b8d3921c22a8485d5141976a3d345dd8b731f1e2ed46e38d9b176236ac6d8904f20023b645ef922d1c96450455e9060a2833ac45ef929f0fe2401c74a8dbf1b3636ac8a08cef192239946648ccd1c9a45046998f50a0cf3bfc8b75061a1323c8c45c8fcea00f2c4427192aa9ea343743114e9597622f7c81592b9171a18545d687e6a2833a5c18b8e4d249235c2726cc571a1a249c1c38d7723d5392e5d4921e9c5f4614823c9fb0d12369a67ec9fb1b4d35466df8d9b1b561f1455e90daa30b42647a791849c7f0eec85e4e419a5a349c86e51b5a0d63a4485391b5161e31a483590a71d3e3a3c55680b720763dd474683bb1b1a41d469d8d8921c146d66908aa9236534f68bb8eff230b2ea47e94ba797422e9c90c8b731f1e42647918bb919362ebc8c28625200145665878d84a37f1b848df5113877643ba80fce97124e0c5c1c3915d1ae249247b4841b1eb63c9e6048c6299db234c676523fa10240ac73c8a39070e19a46b886b71ed148ae76c8bdf245628bc05a9081247e403c030529fa3d2315c6888d0d1b023d648fb91eb253e3e4278fce0b239148de1c48eb8a30b326c84b8ed917be2dcc7c78e8b245a46145cb9237230a3b645ef8b731d1648b464d90971dfe36fc7c78bb51e9a42647528f1f1e9e273c72f8b9719b2334c7588ed917be2ec46cd8dab1e4e47648278dc91b62157423a868913f6407c6d387c5078e3ccc6688fd12226445474791591c1645dc1c0907d1d7219a47dd8d3d1a42390c6b690e1249e46d48c0890f237d48de4e78bb5248e36845f88eff1db22f7c6df8f4d1b8e42645d88d9b1b563a9491b8f4f15da3c9c8ec904f1b62157423a86891b4e0f1c88a83291d6a390446991771c1638fc8b0915c9c7f159c54f91951fb240828c2ced917be2dcc745922d1936425c6df8f8f176a3d3475291851db22f7c5b98e8b245a3ac46d08c5718a6326c84b8eff1f1e2ed46e3909f1b7e3d3484c8bb11b3636ac7528e911e3e3d3c71d8e5f139e3c9c8ec904f1b9236c45c6855d08ea1a244fd8da70f8a0f1c7998cd11fa2442c88a833b1d1e407c8ac8e0b162245dc1c08eb920fa3eec71f8d411a422aa48b190e12366305c69b90dd0f0635445c68ed917be1fc4815892718c535468e88eb311563ec41c19092a30b491c8c289cf246d461677f90991e9e273c5768bf11db22f7c5da8dc71762366c6d58f2723b2413c6e48db1171a157423a86891b4e0f1c88a83291d6a234c72091771c163a048ca8ae106a6474480191851d65) (ReplayFast.packedGroup 6 0x48648ea4ba7974e366c7528ed9176242645da8f231b8e2ddc8ad8c691a2247649128fcd1936486484b8eff175a2fc45f98da1244249e46c287f102ca1cfc5708d6924ba3d3c8bb900d029640047098bdd1d024652806ce7f23f22f7c30a900d1ca6488c67291e91992333474088e121024ae48f58b970efa3ee2806d23f20013f36912915b23b23b345da8dc71a2231a484c8f2316ee2ec45d38d9b1d4a3b648ea9061175a36145d48bf11b42488493c916f0fe205945708fcd019a40045ee8e8120893f366d58c691b623c8c5bb8d9b1f9a2f7c30a900d17be385c913500d9e9e3a046488e6523d233246668e7f208a4ae48008e59244643746998f690efa214c8f5523f8cbe41127dccfb921b935a65ed8e17244d497670783b524b93a1e74391d6a44b2ed48ad91d921323c8c5bb8ba71db248945f8922115c235a40a590011c262f7474091949ad32b840b287f11a2249e46d08c5317de2fd45f89219174e37bc76c91f917be2e348638bd91d022e3476c8bdf1936425c6e391e918ae332c7918b771b7e3d347528d69210240ac8228f4f11a6400472c8d71032648fc923900d1d2e1df494e8f69066e48bc925500da01a47aa912d15b174e475474091d924422b847668ba922de314c5f78bf517e23a948308c911cca42647918b771db2489406690011c2648b2912cae102ca37bc5b28dab18d236c462b8cc9199a3c8c5bb8e7f1b363b647e68bdf171a35a482290c71e9e40045ec8e59244940367a1800b1f0e360e5cd8e87866e33d2917cef719e948b65ee9194a36f36ec75c80bd236d456e84c8f23176a2ec45d38d9b1b56456c64d8da5243a45e48278dc91b6248b480a8e81245d456e84c8f2316ee36fc5da8f4d1b8e2ec45d38d9b1b563a9476c91d51b4e392c7328c91209e37246d88def1bc6456c6d390991e462ddc7438dab1b362ec4725904f1b6222dc6e48de31d4a369c6488dbf176a371c76c8e1317ba360c76c8bdd1c2636ac6cd8bb11c96413c6d88dc91b4e2ed4806865b248e3a045f892852329403676c8bdd1c26378c5b08ea519222ed46e38dbf1d02129c8068d3d07122fe45ee8e13116e378c7a68dc71e0e267c9388ae102b20d4c9398a6d1b0244048ab8e7d17822f0c7ab922923360a8c6d19247150a446c38684f50f1a318c81b841b1ae23da45568b751de12fe65f8919524e62b840ac88f123a243ec8a78eb3234a2c7c8254d83a30a1a241388e81094e2fc48ca927315c223c473e91d1229e3acc8258a85163e360c9234e87819a40028add01517be2e348ad900117ea2fbc6298c571d0e2fe47438dab1b362ec4725904f1b9236c47468c5718a6311c5f78bf517e62e3476c8bdf1bde369c6488e6521323c8c5bb8bb51b8e3a0465e885321d6461471d868923ae4a5c3e2924721a63b9c720901f17b234cc8638d5520d24744815877d1d652fe685e90bf21de43048e8815f161644c45ec8bf9230a38ec72c868923ae1f147748e4121ba2d342c98f431d023acc840902b124e234c3be92471ae23e4c834522fa1323a949178c5718a6313c6238bef17e62fc423a8de31bde3c8c5bb8dc702964004709904515c20d4c2a388f123a2455c878914f19de3d3c8b5924724622a142978eb2a2d71a2471d8c8f0a96196c6e68b55002207cc7748eeb1de63c947228e4122d533be8cd8c1b21e5433e70b8de31bde44dc86091312266307c867516b835617cc0158d131a8a35349558ec121463aec8b58f7b0f4a2b847b48113232d48be7918b771db22f740a59000a45b315c6298bef17ea378c6f790991e462ddc5da8ed917be2e3491690bd217e43bc86091d102be151c585913117f23d3c74086891db22f7c5f884751b7e3d34840902b11a641148008cbf1b8e238475989271d6b491c75a8563245e475a916cb8d1db22f7c62b8c53188e2fbc5fa8bf317e237bc77f90991e462ddc5da8dbf1d0243ac7a7922d0d1232fc6618e81171a3b645ef8c57188e11d484c8f2316ee3d346e38bb111c233bc923856323ae0f1c71791151ae23a3c46588d31eae42043f8876f161635548e890ff220230848c38eb31f921df44bf8db4a45b40049168e13232a0d4c2a3900317ae40ac610801d230d33be72c8b8d1db22f7c6d0866518ae314c6278c471bc642647918b770f7233bc956825b0d26474480191b4a55b412c7078e1b255a45da74ecf6f18a1407e3e5901f04653a1e6d58d9b1762392c8278dc91d0e36c25fcce172336306488150eb971a3b645ef8de31bde385c6b4815f224e43ac80890f10fca28c461091872056412c1c383c317f13a1e62b8c53171a3b645ef8de31b4e42647918b77176a371c74088531d0e311c5f78bf5171a3b645ef8def02ca057c89391d121de40443f28eb318423a72743cd69230a158c9239297217a43bc8e88b0b236b3acc493902aa52f311c5f78bf5171a3b645ef8de31bde2ed46e387b919de4a5c12d8a310d2620ec8e8913120063a7475952979cb236843328c5718a6313c6238ed917be42647918b77176a371c8258e0f1c3634f414892ada1e62c2c8158927070e3acc8ae8caf23b633e467d92ad252e3d6a677ca8507ee3acc81587f123a135a65c68ed917be378c70b9199107242043b78b0b1aaa440c61090ee9d3b461c3be902aa23b3b5c7288d3f20de390c73b8eb921c63f4488e80ad076e)) (q (ReplayFast.packedGroup 6 0xa4472890ed230a38ec2b1900d0f8a0f1c7998ee91f0e32f44298cbb21aa3b5c7208fd1095e2d3469d91512322438c7bf8d5f12ba41bc3378f569f373bbc87a8f9b1dfe3d3c83a91a30bbe355c8008e1d17d243dc8609155225201847f68bc5210141d65b38f8f21323e6c5d390f51e9e3bbc6d58d9b255a413c6d88dbf176a371c6f18b9316c2369c7328c9123a2472c83a8be917da400487d8e591922399471d8dbf1e9a371c2e0800d07a6491c6c691e5197a32e48068d33254a1f1473b90caa1f742fc6ef90ef21f243ec349837b1d3a491c7409136a0eb378c77791cb174e2e4c8c38e81205543de7778b931bde0bd487b87e517ea44c26abcca119be1a246f18ba7172639646ab928722ee3ba47028d830d26491c7afc5c11bbd44de14d8ba9257246ac8d28a8510a63aca8d2cf7f2076412c1338e0f23493a7662b8c4f188e38ec80687c51e663ba4720833b20d22f1c0c28e9ca39732447328e3b1b7e3d346e38ba717262d9c6d58b0b1a9643bc5f48bed1d1a170400683d32002491c6c691e51cb2158c8068a791a6605843e291cb21a63b9c7208e9311b53e6e5d38b671f1e43d47778dab1b364ab48278db1176a371c84f8dbf1e9a378c5c98b651b02368433292131fa6425c8c285df1cca324471d86891f3638ec6488e651e9a378c5c98b0b00c243bc8a78e8d0b82003470292471b1a34f42b18a791c6e394c5cd87c51f0e435476b8e411a76438c73b91269f373e6c5e88be917da400472c91371cb238ec6488e651e9a2d947468b470b82003495c92471b1a147c8068a791c6e35c43e28f331dd23e1c69d858721aa3b5c72084af21763d7c73b9074a26f42fc8aa8ddf226e43fc57980130d26381469e829117820a4472c8e3b1922399484f8d810b1e40343e28f331dd23e1c65c8e41095e2d3469d90e3232206143358f691f9a3edc7f88e1b1fce3e5c7d88c4b22c52f06923829b257239e428f8bc11ae23f6c8428f7f0ad637f454288a32352363462c8c41188638dc7e592a518fa3a9c8119273228a3eec54191630d6e31ea939c00b1a763d0c85b8cf9195d31ee7b48c7b1f614a963e28ee91f0e390469d90ba9fe3177c7f890851d3e2f047af8e971b3d3e6e34485df1dde378c5b38f8f174e2e4c6f78f9b254a420487b92470bc639e45e28bc12182377c939869320023814842900d1a7a37dc1e38291226233445e58280a24f41bc83ad0750cde3dd287aceef17ca432280fcbe51c2e3bbc6f18b930bbe407c2ef8be51c2e378c5b0876f0fca018487a9127229e403c8cc501fa102407c5e08ddf0d264212807ce051d053f265eb8ddf075e40aa865c1851ea933be70b8bdf1b8e2d9c5d38b931bde2fcc5fa8bef18a6315c8e890cf19de432c7c98fc8a1972f7c8159081075e20e4865900f233133be62b8c5317de2fcc70b8de31bde2d9c3f28b0b224e33bc89950ed9ca20a441c48f4d1726378c91b8b0b21de00346c68e370b82491c1e98e8d00c2453c87687e5225a44ac893876f220243fc87e813d0bbe2f7c6e38b611c2e46648cd8ff1249642141518ea71d3e3d5c5fd8e7d1786232c6318b931442025481b90571fb630c481a849504f1318e63181051e86002c3da91451ec244748328c791f754ab65b38f8f1c9536d67b98ba69f93197c800518797de2fd45c98def168e178c8aa90ca9f273a044298f8ba05646de5108eb29a972e4c5858d551b2f0bd487750c9972637bc5b38bf317ea2fbc6298c57219e0bd41e991032191430e3f88b952186255c8154f9b97220a6c5de50eb9a9e43ac6a1858f1d7a310c75d51f1988247c27a8cd331ea22f1a7ccc41b1f323af675e8c411f353e666258f991b2d356e6ad8d4b21d646dc7c5510d96aa3b5c3de910d19e741d4679906ea03f2f9487b529799a20f1a875c41b0f4a365c7ac511b9cb231f26cbcc0f1b2e3e425d3cba7213a48348054fd59faa424a706ce0d22352dd63118d989fab3f548c8511b948235e26d1c4e308aa48d28abcd3324e312c46dc4bf9a5323f72676cbdf19d932ce5ef8e970b0e32ca7e6d09f1816303c7de8f5b1f9946de6218c4b2535441e8838fd1236d4a166648ccd1cce48b669c90dca2b7332c7c38e8722b5492e8258a6d210947266058c62a2d30ffc8b491c8a0db3dd48364f09976a373c7a6504fa09e2dbc784529d9fa241f418c910aa3672f6c8cd4c0397b6300a885d10b1fa2445483e8d2123653ee664f8c9d209e36c2806c6891d0d3f3667b8f28987b3b645ee8d7b8fe22b846bd4f5f8ac63d7c7cf91e0a3a7474c7664c7b9a124aaa906cbb51b9e3d325d3c2290caa426c5d38b3511723c8c84c8f8f1b8a3f72902c2290caa426c902920d1f1d4a1e4d48b4d250d48de5ef8b8d027a177c8404fab97be2e347d54d579cb21a2471d8d5719c232a46508cdd1ab6338c66f92371cb21a246708cdf025231ec4d45237a46e39643448ce119be002c63d8b4ca46f4a1c64788b71de61f141e390dd19a23f4469b86691b7634748704c7b9f0e35fc8eb8c7b246d30e661c8c3d21e1479e439873b0ef6479c8534ba797422e9a950cc8f0a961d449508dcca44b383c1da9084a2b7332c6348f8722862dde71691d69d0f39647434bb396322eca75ecd810b1e106c7ac8ebd2146351c6a78c491ef53a965948c7d1e6645f27cdc58f1f352e9e5d38f8f16e6) (ReplayFast.packedGroup 6 0x426c7ee8b35252243a45da8dab1b36413c6d88ba71aae3edc8008bdf17261fc47408f3f0fe22e4c74091df1ae22b845ef8f1f1a7a33cc8c2819f0e96442279fd18f248d3e2e7778ba116ce3e3c6d38c911c6639946d58d9b255a413c6d88dbf174e2e4c6f78d5715c23a0438e90011c3a2fa467991851c76397c3448cfd1f162f2c86382f519cd463e14d902a99cf2b8485e8bf124f737ec8ca510982f238bc1e38cfca3bf2f7c09291de99e738445f89194a523402c84e8ba116ce3e3c5da92ad1b4e2e9c5c98b631aae36845c592472522405467980cd201642745b390011c263bbc2a58ba1255a3e3c6d58d9b209e36c432d8da7191a22dc6e680111ee23ba45aa8ed70f7a44448848cd11bc639945da8dc704b63a0465e8cb9094e49ec8c286891fa6339c792918f0be606ac0158a831e7e43847858e2f1cfa412474f810f1a7e363293dce131bc6096c5f192311d3e49ea679d00b213a2e849568bb5174e355c5c5924716c64a4480a8ae11fdb2e845b38f8f1b4e3a040668fed20014a46805909d252236346f18b93217a3a345d08b671f1e369c71b8e651b56366c956904f1b6236fc3f88e81197a32ec6db8eef21ea2d1c8c2902b1c762fa48008e59201a1f1495290d51dae39dc6794db7972637bc3f88bdf210240ac1d788c71b6d355e6ab8ba11aa1355e784900b213a2e846d58d9b1f3641d68278dc89aa3354484e920d20154a06618882d250139b67369180a2a3413c6d84d3b9b9a43060088edf1dd23c940d590c09ebf378c5c98f5ea39b146c7fe4d519aa2473469d50ed9a5a34a40494e059a5a34a422f51cd96ce3e3c19e8da69a771cac2158f4116ce3d1432a909b1fba2cd469d90e8a14722dc7778c8f1c7609c434482810ae2334486e87bd140237327bdce1317c6466269dcd511b56366c7cd904f1b622d9c7c78d3b116e369c7328eef191e2e9c06690011ef63f4c8c28be321923bba7bdcb671aa23e3c6d380cd2002129c7408f9b1a762ed46d58d9b209e36c47098eef1b8e35445d38f7b230a311c62791d11d66428c5f590691ede3c0a7e9cd291a5a38ec3448e410ae2117a7b7cd451ede4aaa851cc4f17ea2fc47779003214641a4781c68904e222dc647873b1e063bc486587bd1e4a0a9c7ef4f7b9dde2f8c86450a39c3a2e4c6f78d452556428c7bd8fd3186e47348cf52399e4e457485092389a7734ec5b38f8f1b4e0cf46a84fd3871e17b47bd50cb9dd20044628c8b71b9942866818f3ea227340479f4d3b8e5610ac7a08b671e8a195484d8fdd166a43a47408d3a99cf067c7298d829a7735445b38f8f1b4e378c5d38b931bde03348008e1d1c262f747f6815906a6151c6ef8c39184a0f4c8814fed97ba384c5f891949aa32e846a84bc58b8247d48aa806097ef39647438ee9250d43166f38b95218a40ac58590ef11362fda862cde7172a07f45a390c49aa3354484e8f0920152fe65fc8b34a17f0f4c88150f99dde2e4c5b09081205604945a391ab21f242fa5deceef0bbe38745f48bbd2102178c5e291cd1fd935465dd8dab1b363e6c8278dc916c640546a88ddd1b56366c7cd904f1b9235445b38f8f1b7e2d8c80a8db1174e3edc8008bdf1b4e38cc7328bb51e9a2e4c7ec91851c76397c4fd868917363ba47c3891b1a7648dc923829b19ce170470e8bdf1b8e2e4c6f787e5161644a48898c2521de36346fd8d5517b230d45f88c5323a242848cb8f9118a23ac473b80892379339e740902aa0233a0473c8d9e9f3f12bc82f8f9f218300ac85a4fe59f0e3f9463e802b2291401e5da8dc7200e2fa42e0829b172640ac3f28b0b225243bc6fd8bf1232937766d58d9b1f36413c6e48b671f1e369c5da8dc7174e2af46ee9001200e2fa470e8eef172637bc8608e1d1dde2e4c6f787e5161644a45fa901105ea43bc6fd8bf1232943068158b470bc647345f891951bf6339c86051cd86a62fd45eb4ddd8e3a369a91bcbdf1b4e38cc5da8dc721323c8c5c992371f56474492152379d221f945859129246e37748358e810e963c7c69e5237972600346f590ee9fb32f7c5da8dc721323c8c5c98fd918a6315c8e892132485358e5ef81251ac53ede38e8da6a00f159c803506998a6313c62390691a8e34247bd8fb6a00738745c98def186222ac808854723393e2e3e2922d25493eae2718faaa4873a049218f8aa4272e4c5b3876f1aaa30d48814fd99c222f7c4cf84e3232a3f647d54f9b8452195484d8fdd1c962cd47c791d516e535466cd8dab174e2d8c5b38b931f1e42646a88f231bc62ed4956904f202a36c47cd8b671f1e35445b192ad202a36ac6cd904f1b622ed46f190991e462e9c5c992131ee62e9a909d21320062d9c7c78d5116c64ab480a8bb519de369a801cf4f2006337c65091a3246e4734585900121de39642e09287248e3ba4806500397be36ac6cd92ad209e36c46f18b671f1e2e9c5c98def17e22fd45f7900323a2369c5ef8dbf176a371c6f18b931f2639647328e3b1e9a371c5c98b0b1aaa43bc5ec8c31186a170400691e5248e36348068e370f8a3ba47c38d3b214242ec73b80892195400e800865f208a0d4c8018fc8a42736ac6cd92ad209e36c46df8b671f1e2ed47a68de3174e2e4c6d0866524263f4c84b92370bbe47347328b0b00c24004877914f1d1a17040068e05248e363469e8e370712))))) (q (q (q (ReplayFast.packedGroup 6 0xdec585893d1b6a2f5c349864f176a371c6d391d11d0244da5ebd00117d2197c8fa50f5a01642747cd8b671f1e2e846d38ba717262fe487a8bd7174e3e6c87a87f1201642745d08b671f1e369c5c98bf91b6e43d43f8900b213a36ac6cd909b1f364ab48278db116ce3e3c5d38b931bde3f2417a8b4717ea2fbc8638bdf17ca2fa48c2900120223c226dbd0e91d021c748008be919ce2d1c8154bd79dde2f7c5eb8b931f923a046db4bd7a1d21c748008e811b6e339a87ad00b213a36ac6cd909b1f364ab48278db117422d9c7c78da717f235346a78ba721ea3bbc5eb90e902f248dc7cd900b213a2e845b38f8f1b4e2fe487a8bd721d23bbc5d38fd90e3a400291bd1851cbe1c747f29001123648da5ebceef17be426c7cd8b671f1e2ed46e38dab1b364ab48278db11742369c6d08ba719de46148e88bd723a2371c5c98581201a39647748f93169a35548c88c31186a025c8f24bd7a002197c5eb4cef9f363bbc5d08b671f1e369c5da8ceea1eb402c84e8ba117f22e9c87a90e91ee6377287ad00b213a47445d48f9b1bc6426c5b38f8f176a371c6d58d9b255a413c6d88ba11b4e2e9c5c98f7321ea46148e5909f1e1239e47408853236e367a84fd00117d2427a784c6890b02403472c83c71dd233445a68a831ace464284dd09b213a3c24805509ba13632946538fbd1b92413c94c8fdd166a48645b98f8f1c972e847254fbda1363ef484e900b19562ed47a650bf97262d9c3b78b0b217e43ba955ce752301365e7778b931bde365a898ce1d1dde2e4c6f78de3213e365e3f28b0b17ea365c89850699442159c815509f9bc6197c87c51c991f236627decba11f79444e88991c8a283444c7ad915c9f7b426c6538ca5255a413c6d88fbd09fe2d9c7c78bb51b8e426494c8fdd166a326c5d39097188e313c76091411dde323c84f906916ce2f8c0a59000a0d33d3c34482710472052c8c4900117d641a45c592470a964a846e68e4500223f4c7748f250be606ac01592ab227d41a613886891dde41a477887bd19a238147b78f02a13f3ef484d92ad16ce3e3c8a08eef189e311c5f88ca7194a413c6d884ff241a402c5da8dc725323f7459a8ba7213e052c80082392312384c878916b17163df2878d1d12269427e7778b671f1e326c84b9099174e3d3c864823923114aae6a28ebb25561e947b45141a1363ef48a092991fba2cd45b38f8f213e08e48c451419f7a426c5b38f8f25323f7459a914121362d9c7de8bb51b8e2e9c0a5900117ba474489a51418472462284fcae116ce2fc40a590011c262f74740919497af2f745f78bf517e22e4c6f7904506a62f5c61a909ea26b384c6f18c4717de2fd45f98bf1172637bc740852f208a3acc1a9854711e244d48a08bd721e2453c61a8cd720ed3ef65d08fbd10fa426c6538ca5255a413c6d88b671f1e440c23a8eef25323f7459a921923f22ed46e3920d21322e9c5c98c9b1956368484b8c4f1d8248e45f28be917da3d3c80086890c4a064c8c48b8b1f92491c1e98865168e158c7438cbf11c20f1c75a90a119a244545418e8f11963aa47ab897f1b2548e65b38f8f17de2fd45f892991fba2cd45d38b931bde431c17a8fc91d8646227decba11f7947268e492389f7b426c5b392991fba2cd490c91f91f7a30545f491aa982b426c7de8b671f1e4a647ee8b35243247e45d38bb52132474462b8c531b8e3c8c5c98bb9182a490a8d5c62520013ede5f88dc717263a047db92429f7b426c6548b671f1e326c84b91d1194e3294956904f1b62440c23a8eef25323f7459a921923f248348058bb51b8e42646558ba723123ef45f28be917da3d3c8008193235633943448eef1d0e3a741e38cd319a20a028d5cf7d234b378c5c985c121de24f4585837b1ebe1a4c3278b6117723a044708eb314422a148d291ab1b3d3ef65d38e811aad4ab65d092aca2072e84881909b25323f7459a921923f22d9c7c78ba7195e462491dcbef17be2e4c6f78bf5218e2fc4761cae10fe22e4c5b38e810c4a40ac80083af1dea4652657cbef17be2e9c5c98def17ea431c3f88fc9075e3a0481550a198ae311c332915d2142444c6578eb31eb649e475d8ec31ed1427e62b8c53213e48ec7948cf719f233ec7c88fbc9f93378c85e51039742426c94c8fdd166a48648fc8b671f1e2e9c88191d1225d440e8c48b671f1e47445da90991e462ee49094bc597262f12897cb6718ae314c5ef8ba717263a048978a2120561dbc6aa8c35220544be7408de316ce313c6238bef17ea2fc45da8dc7172637bc75988e1200241148978fc906a544be5c987e51aaa44a48978c31232a3f048ce4c1597262d9c0308d55186a30527dbc7e51a9644a493d521398ae314c5ef8dc71726484c9214f6f989e311c7b74d5796ce3e3c5c990c52312378c6a591872055426e7cd8bbb21353e6e784900b213a36ac6cd8ba11b923e6c827518f9726463a7c5cc35218d3c7e5ee8f1ea34729f48d1509ba41a426a69dc54b1a752fde1488bf6a5232ca451a90e0a55f30c45f092ae9f3f12bc32d84c10be63e7c0b58dc2a137402c84e8ba116ce3e3c6d3872b08563d047a2865521363f7459a929121d20cf4805909d17422d9c395842b1e823d1432a909b1fba2cd494890e9255a2d8c80a8f8b201642745d092ad16c640545b38f8f0e5610ac7a08f450caa) (q (ReplayFast.packedGroup 6 0x48848638c351e25430e5f48b931bce115486150bfa1323c8c45c8b35174245d2898cf9b1b8a3e3c84c8f2311722cd49478c6f18d236c463991311f3637147c790991e4622e459a90e91f3637147c78ba719d6400485f8be91c3a2e4c6f78bf51cfd42fe91091d89cff3e2c78950c3a18642f2770cee10cd14a3e947909d2016373c7a6528fa51e3bbc7cd8c6f18d236c46e28c731f1e426479188b9166a39fc90c929317be3e6c6e28f8f1bc62e9c5c98def23b22fd45f79221218e1fc485e83af1d0240aa73fcf9b1b8a3e3c84c8f2311722cd46378c691b6231cc898928f1dde2f7c7cd8dc51f1e2e9c5c991d91cfe47648308eef1d02214c6f18dc7217e3a5451090c49cff4004709865f1af64882862cda123d54a3e5d38b931f36371c8f48c571a224a3c6e390c51cfe42748058dcf1e9939fe7408e7f1aae3e6c6e28f8f174e3a0484c8f2311722cd46f18b9318de31a46d88c73174247549498bdf1a96461a862d0c5213a483480550c59d023e6c6378c691b6237146398ccb199a2e9c7c790991e4622e459a90c51936330c66092192526407c6cb9001225e3a1c1e38cd1050143167cd8dc51f1e426479188b9166a31bc6348db118e62e9c8628bbb19ca3e6c6e28f8f21323c8c45c8b351b7e3a0473f91d918de31a46d88c731992332c5d38ba123aa41849498c911972407c94f8e591b06488c94283c7254a44146688ff4a18b40046cb9130a51f491c9478ebd23ee47447c8512fa1323d3c5decba1212d44c69498ba123a9365e70e8de3172637bc5f48d97177a44c27fac5811fe9407e6f18be5203e42fc87c4d579f3637147c790991e4622e459a8c6f18d236c46398ba724324a4c5ef8d56a30f461c81550bf98ae1fc485f8ebd23ed3e6e9068f9aa2d3382c8b44f9ba532402c84e8dab1b363e6c64d8bb9225e402c84e92ad16ce3e3c5b190c5202a3e6c76e909b201642749568b671f1e32bc5b190c5202a3bbc647921320023e6c6d58d9b209e36c423a8bb51b8e2e9c5c98d4d1a9e378c7af8eef17c643227afd0f504e21a2469d8f7d251e3d7c3498c5318ae47447c88f5b22b93b7611c9188a25f3724827912f1f1e2dcc7ee8edca25f2e8490f515d9d0214bc9188a8522b94316805909d16ce484c8008be91f363e3c6578eef176a2e9c5dc9131218a4622909d00b213a4ab47cd8b632426426c805909d255a2d9c7c78caf1f3644bc84e8b671f1e36ac6cd904f1b6211d47778bb51b8e2e9c5c9913521ea3c247be928f23a24692897c6252311484e0a59014a26b2f94864523b9dee36e2657d00b213a4ab47cd8b63195e405411c900b213a2d9c7c79189201642745b3923b20022f749568f9b16c632bc80a8bb51b8e2e9c5f88e81226a411457091d0a477402c84e92ad16c632bc80a814b1f3532be5d0900b213a2d9c7cd8caf1f1e2e9c91d91d1176a42647918bb9242532be805909d16ce3e3c7cd9189195e474489750c597ea2fc48628e1d16ce3e3c84c8f23172637bc5dc8fb723a23b0c86350c588aa431287ad0991e9e49028c4d2991fba2cd45d091889f37402c84e8f9b16ce2e847c78da7255a2d8c87a9015228203348008bf9067a43a47098eef1f362d9c7c78ba11b4e03348008bdd1c3a2e9c5c98def17f20cf48748de31fda0d4c2a38ddf184a30e41e990f2a2833e6c84d900b213a2e845b38f8f1b4e4ab45b190f5202a32346d58d9b209e36c45da8ba717262fe46a68d4f228222dc19e90e9251e491c32d9009230a1a2469d51419f36426c805909d17422d9c7c78da7255a2d8c87a901517f235346a78da1174e4504805909d1f364ab45b190f5202a2d9c7c78ba11b4e2fe47938ba71f36402c84e92ad16c643d480a8b671f1e2e846d3911317c64322889d00b213a03348004f27867a43a28a0d1852282402c646909d1b56366c956904f1b622d9c45b82710d1234ec7be80cd20022ed46e38de31ebe1a4c1a98f26a2830cf48744f279c26360474084a724622a14793914122263db47818f68a013402c84e8f9b255a2d8c87a901516ce3e3c5d08da717f24024805909d1f364ab45b190f5202a2d9c7c78ba11b4e2e9c066900117c64322804c33d21d143d684d900b213a3e6c5b38f8f176a371c6d58d9b255a413c6d88ba717262e845fc8d4d1a86353c87a8f7d053640247778bdf1ac6163c8aa900117e22f14805909d1f362d9c5d38bf921ea3df48048eef1ac645548008f8f17423f6467790e8978b46143448bc521d233f4799833b2252138c2b38c571d962f6461b8c31186a3aec8f28c531f223acc1608a87211a3d6c1c98f28a25317045c9918f0fca2c2c894927b21dd2f166f1865f1789358e5ef829b17261fc4740902aa2ab402480590f51efa427484d8f9b17422d9c7c78da7176a2fe45d391552012402c84e8f9b17422d9c7c78da717f233bc38e90e8a2ab461472c91550e3a43a28aaceef17be170414d8dc71726378c8779155178a2c2c579853b13fe358c7ed8d710cc647445ec8c31186a3acc8f287ef1fad40265d38f9b201643d47be85c1213a2e845b38f8f17262fe480490e9200e36d48008be91d02339a803cf9b201642745d08b671f1e369c5fc900921d243d47be8ba71b6a400455e90069b6b1c746d35009974e3e6c80590f51efa170484e909b16ce3e3c5c98ba12012378c9478f5f21de) (ReplayFast.packedGroup 6 0x43ac7df91611f8a34046818c0918163d6c8e88f909b0b364458792991fba45b47d68bad1b0943ae8758f98a0c30594805d1d12479483663790991f1e36849194f9b9ffe457c700ccf71f2931be5da8c6f1c0208e47cd4fc380c63f0a5cacb951bce49da5ded1771dfe2ef27cdcf9b241a402c84e91d920c135e6863821f1af14766700833d18dd38067408e011f36476464d8dc519563d34805909d1f1e42fc930922115c231bc777814b20022f745f89044a44338047cd91d91b8a32ac7a6900b213a3e3c9105261a4c2491c7cd8e01193637146558f4d201642747c78bad23b242fc5d88c6f173a371c8f48d11174e052c80092851992394c7308da123ee3e449108b8b0fce48c40be852f23d548c612d923108c2311c7d24cc99c0232ac7a6900b213a3e6c6e28b9d1f1e476464d90bf24c236846648e811f362eb45d88ba7248e2e2c3f38a6701e2096c6378dc71996378439d8d071a6611ec5428ccd1efe3a9c5c38cf520763ccc44d833b212e40ba683c52f23d537867cd8c6f248e371c6f08f9b1b8e47a46888d0719fe2e9c66691f324f23da26f0c52f23d5332691091d8a50b38046558f4d201642747cd8dc5174e31bc5ce8f8f23b2326c85f9261029640049238bad1762371c9428e531b42332412d8b8b0fce3a0429791eb150a48c67bf9231076a37848bb91eca50b323c94287c519362eb48ec90bf1762332c67a8ea71b42332412d80f117161f9c29791eb02fa333623d8a851efe2e1c8204cc9a4424762930cf9b23b2380464d8dc519563d34805909d1f1e42fc6378b9d1b8e498463787511f3632a464d8dc5201642747c791d9217e32ac8f48d11199234346658ccd174e323c0a590011c2633045aa8011250a438c7748c5b1b063c947228e471c92398475385f321ba3af43aa804d079244346c68c4718a649e47c88f6923b6044c7644ebda4424762930ceef029640049308ae11d022f745f89044a4c348848ec4cc18a96323c6608dcc9c03380479188b9166a3e6c8ec92611f363af48ec8e011e4622e47e75261a4c243a4651908a999f39cc9264d4197d6374c6a0919e9d7b3af4570825b18de2e747cd8dc723d237146888ba7194639946508c8d1e9a402c84e8f8f17622eb406690011b42333c7098c8d1cca2b846648ccd1ea22b845ee8bf11d0241127a8ceef094e47ac0be8bf123423ac47a88d8e999f491c5c587e7199e2b845ee8bf11d024112667ceef199e2a1425391ea999f2fc493c8e8123b23b346888ccf199234346658ccd18d248c47bf90451bda37941da8beb1b1a419c7b48e531a663cb48a3910721621dc473b8d5ca23f394c88f4ebd9f36371c8f48c571a223af48fb91d11f212e765ce8f9b253e326c6e28cab1e9a402c84e8f8f225e476485f8c6f029640045f18ae117e23a048224b9d9f364a7c6e28cab1e9a402c84e8f8f244247628b7d1d922de3b32830cdc51f1e418284bceb11b314a7e94f909d241a402a94fce011e4622e459a8f9b1b8a3e3c874929f18de3e6c6e28f8f019a418294fd00123b24a7c5f1909715c22fc47409044a12f48848ec5067a2ee2ea483352559c1649528b7d16f173a425a637cbb51f3631bc6348db123b237146398ba7251e380479188b9166a47546558f4d201642747c7921917624a4c5d687e720d233ac31291d4a0d340048348be9172218545bf8e81210141a6777922117e22fd474090c496ff47643f8922099d74a3c7cd8dc523aa32ac7a6900b213a3e3c5d88c9b175a1f9c5d38c6f18d236c46398e011e4622e459a921925262e448ec90bf19d63e6c8ec91d5193637146558f4d201642747c790bf251e2ec45d687e718de31a46d88c731c023c8c45c8b3524324a4c6e391e916fe41a45d38f9b251e47546558f4d1b8a402c84e8f8f18de31a46d88c731c023c8c45c8b3524324a4c5bf8bb1175a1f9c5c88bdf0c2a3a048405069a0d247d45f28bed225e456c72c9223001632a46558d111a1a064c93c91911ff23da28facba71f3637146558f4d201642747c78e8102ca2e4464d8ccb199a42048fa8e791702491c76d912f1d0e064c94b5069a4424762675d00117d2197c67591d90fe24882675d0810c2a3bbc5f88bf5218a488294bd29705013fe604b8ff8a3db3bfc84b4b7fa3b21fc49105061a0c247628eacf9b1c023c8c45c91d51f9e47628eace011e4622e459a8dc71f3631bc6348db11b8a31cc5d38ca3176e3d34805909d1f1e47549498b9116fe1fc48f68ceb20022fa48348da1157a47aa8f6cb7f15c23e6c6378c691b6231cc7008f2311722cd45db8ca31e9a402c84e91d52526371487491ed2002384c5f4865f17e24652862cbe915c21fc45c8902b232a178c6fc4b7f9f36328c7a6900b213a37147c7922123b138067cd8dc521323e3c84e900b1b9e3d328f6cce5174e4a3c7cd8dc723d247646e28d11199233346518bb71e9a402c84e8f8f17622eb48f687e7239e38045c88b7f0fe23fac510885321892dfe91091d89c033bbc6488e0116fe2f945f6929f1cb2488c86e8d3324f23da25bfcbf517de3a045bf4e01a44247625bfc25b0fe22e44840902b16fe178c8638df91c024212898ce7321614a3e947909d241a402a947d28f174e2e4c6f78f9b18de31a46d891d91b8a31cc7c790991e4622e459a91311936486494990bf0c4a400470e8be917ea))) (q (q (ReplayFast.packedGroup 6 0x34ac46d512793660b848934e47a56e391c6498c7d21b137a642c8de91f6937ce7f990530a0e391c836515992721b548c14eab9a02340c25890e31a6206148464d979b2e3b6280ece7b1d564072924c3832491422671181d1211145a65ee9168971f397c5c74d919b22456282dcce11be6416a8dccce11be646e2614cc2917fa3d728e3cc9719c2471a695cd2b19163a4a602cc0518762ffa7dfcfbf1aee45827accfbf1eb245827c0cd770cc93d1e7ac866496f34adc5bc8d531e8d3dfe5428f7ea53b395c94e50f9a1f23b626bdcbdd1af531d65ed8c749d0b3a147c04c0b902a302a851d0a31db13bee2a58efaa45739549154cb397da32ca61ec65f187949565ee9254a3171c348c552b1a5621e927e4cb8d1f9149f640a927ca4532f8c9145251a4a242628b7d16f24213ee66ce8fb8a1234adc39188a51a9a353c8488d2f0582423c31189cd21c23afc6b65091a56e398c39188a51a9a353c79b909124123f7a6b6c6051fe54246452823703b242446b68ff29e6f2294565860521223cdc7f94daf8e1a356a90bcfad242e45ca7c1cf8320d54ad695a8ecc9d73325464b8eb89c0336047008dae99f731bc67d8d0325154a666378cf91a024a2a7adcba11e1e36945d48f669f7f3efc637d2b718dd49962f992069fbb439c8ba9217993645b2937ce5324dd494e70a9196a40f2bb49034f8b9be23e2a92bc19b20653f1e0de91aea1d730d48754c0b9cde34c49264dcf9b9e302c7e392571f2a340490b925298ef373c92952a59b9e4a92905cc7724152ebe7ee8bae9f9f31dc7e74f499b9e1cac7a4926522bd36be6e78dae9ed33da47ad4cb79b9e32da854cdcf2151445e6e79116a2db31dc8b64f0fa5323c3a85bcdcf216d42ee6e790baa173373c85c4d5d9b9e3572871cdcf21c542b66e790aca2e73f748b950db9b9e436a6c0cdcf1f8d45d67ee91749f233e447ad5277972649da8f8ce1117c6466a941cf5b1f224a0c7b48dad1ae93e8670c8fa0a5634ac40c2809723e13fbe6d68fef1b0131066238c4f23b536063d28d8102ca3e846ba8c411892476a776cb511dd930f65f48b8d0fe23f24709902b168e30f28ecc6d5230149b66c4926c9f133e1c7c44ea59cc239c47524cb3971a0e1c81551c99a66472266bce1b13fe335a8e7c291232143ae711832b07a64712943cc1d07a630849434e0d97b638328c5d18b1db22e4c93b8e031ab53bd677a9052a41339c4697924c96ef4a4c6e452879db22f6c6fb4ce99bc642f2938cdcd19b249c26fbced91bde05948cd91af1bfa37dc10f91c516fa431a7ccce29185a258476dc13723892db63dc92009f8b0f4c6f585311c523ed2736d0d11cd9481e72f8e989c4b37ac0068e24974b2e2c79e4e259c4a263c5d24efb8cb63bea7d1cc2d17c225b40b2851b204a0a8c8d74f9d99a619a268cc6910846409275bceb71a32414a609cbe70a36466a608cbe7233541ee9018b4b07d241ea8c5c7b902ca2f6c386919b1bfa37ec5b7d1c516cb2f5485e4d5b83a2342a65ad19107ce33d26eac17d1ba93c8613886891e4948066168e2324014abe4d292ae9e5f34c48494f898f86414a89dd13b1f123dd479750159b3a4052929cfc70cca494c7ac4ee19cb23b848c85275a2be340c7ca4dc798ee482c5d08b731f1e369a7adc41b1eb634046e3927518de45847df4f5b9b8e49d46378fbf18ae3d6a7eecb3518ef31dc94c8fdc9b8f2ed46e34d539aa619947908cb51f8d354e6a98d5a96d72dac5b28b0f16de462a5bccc0d16f231bc7df8c1118263e747d18cf70cca3caa7cecc1118263e8c8b04c779b4231da686cc7718ae34347ac4c7798ee3e746374d6f9a6e33e46488c9f21a63b9c3e582330d6a3a4a751cd6f1d452fde5fc8f411db231bc6ce8bf71752481c6ce9015171a37bc76c8bdf18de2fd45f78da1247a47447e490c718423f12903cb0f240e3ee45b68edb1e8a19547cc92991db22e8491e8da523a23d9c0b28f2319d23c3c7c6829d05224a1a89ccdab1b3641d2943d28722723ba45bb4bf79b3a2fe47a08ed917522fdc6ce9015171a378c6f78ed917be31bc5fa8bef1b4248f48e890bd218e30847e24bf7961e481c7dc8b6d1e8a3b6c5fb8f999fd243a65d08da69db7383c1da8b371db61cfc5f88bf320b12fde94c8ba11b4a3d9c7918f0f1f1a0a745fb4ef5a30217225fccf4117f23b646378bdb1dea2fe463790e917623e62874d0e9213a4a348738e8125323f7476c8bdb1792367480a9209175245b487587f102ca2e845fa8bef188e313c6d0923d1b52473c3328c91197a2e348408cb3218e20e45ec9199235e37ec70c8ea7183242f48ed8f2b1d1a39c43e58fb3109d3bd677a91d917623b646c28e171db22f6c7a08c6f255a3cf48758165233636848304d8597523b6c0b28d849deb43a479e928d21ce367480a92091db605945d08da1239e3f145c6870d0f723bd48cd4edba1d631ba830c70d1f89476676c8c6f1b3a40548ec8e171db22f6c6378b8d20c23b6c8cd821f16ce2fcc5f78c5318ae368491990cea3b3481c6b4816521d548ce60e8fc4a51b4a647ee928ca43f31bc5d08ba91b42487c9198f451fd13e667cc8ed918de2ea46c2816521d536166b48d849f3331bc7cc816521d53e666f18e171db22f6c5e48c6f233643ac5f98bef1b42433460d8fc4a0cb41944f6905ea1d7) (ReplayFast.packedGroup 6 0x47247b48c2d026e3e648e28d8b1c1210ac82a86051b9d3fe63e98a4f1d3e340c6808f4707a630047fc90171ed212c450d908e9ff3402c68883d3068a30345da8f8f18ee4624911842b1716070461590011c52384c7f04c019ec637ac60052239a22402c72591891f92405280bd00b251e427479e8f99202e456e6c591f598ee10aa600d1d51e823d8c2158e291b0230047da4b7f991e22dc1ac8dcc99d70f24805506992da402a90cca672015475616c900aa51f131c805512f81e2402a94fcae12015441e39f900aa28f23f48054f2d82ca402a833c25b2015363e3f8900a9ea3324c64a906aa117152c6284ca399864642764c1c716322a0a75ecc6718ca1c743128cb698a3323c62850b388ea064c541528b8d124a2a82dce591c76416c6a28d112166351472c8ca11c761f147c3800b18b63af46c690e2a16748545948a351b1a3f7a82dc3c7242a2ca451a8d8d1a22351462b83b718b632746508e65216a3d648a48dad216e473c7378cb920b642ca700cdcf1c0136366238c4f20753af67328cb923d9316e377925aa3db3e1c00587c51cde378414890de9da73b4c62851f39a2239844cc8eeb1d32321c86c87c4a21b29e471b910c99ff391474c50af9c7617cc3a890af1e4a20d46e64e8581d63a1271fcdeb171a38fa92bcbed1862495a84bc23920e145466889150a1532c3c80a8ca71b3a31cc9498c9f1b9142fe4e790be9fcb34446338c651cb23f9447090a8a077351c6a78d0d9d823aea6a6c4590c6620326a1cd431a9a3b1277ed00b12da3bf2688cd1124f234327c8cd330e76366294dd29b1f21373e6e78f909a8b35147c84fef98a63fba6a0cd411f214a0e6299282988331047c84c6d98a631b2959d2b31f213c7678e8f9099e333c47c84dad98a636b293fcc5324fd3b166298ec49f4b3e947c84ebb9d763e42780cc531e01476e8ed8f909aeb314c6ba518da31a19a2683ce6f1a7213748de50a990a642a26f0c66b2321332e72891cea547388495150efa4a23c8c90e8d1124f23432867d1d3219e478a879c8b720393a0e71d90ae9f23314c3d28f90a4eb49d48f78d0121c52d866298b9316ce2d847418a9d21e60f4c877522797be489a8a8cdab1b364ab48a850639e6612bc83151eb80fa4602838d047067a3e1c7aa4bbf977e467a7bace6302a2414a5dfcbbf232d41b640a88a521c5435676b90d520da3dd42aa9070a463330c8c84ed58c56414a837d0531daa41ba5ccc291173147de74c875120a13fae5c8829b1fd5332630282ff1fe54a165ec8d33218e2fac7b44f07a0162b847834cfb99f6315c93c8d02974f402c0b28bdb1c3246628f4cd271eb14a6e04b818525352e7672b812720a932266448c8521b9329672c8e8716ef0f9c8c84f5598ca319c8544b759a6a23e45ba8e7509ba3d52653cb0f194e32945bb4f1fa0162b8478f5247961e2d9c38e9000a443115c6cc52619f0e002c8c84c4d80fa3132768ce5924b63b4492c4f659a623d927aece771a6205843708f5d1e6a46f2615c5330fa630aa85fc6a5157a31ca7a6ce6124b132ae72e925aa0db435476b906ca2bf0e4c6cc4f659e660cec91e4d1997c2346291ec2a709624232637ccc31c66371a81ec5c1150a40f293ad27518dd430695b90c09a774adc69d4bf7a56e2fda6e3d2b71b8d483695b920c9f373e6c637521fa56e487a5fcd2b717f14a4695b92909e074adc7814f9fa56e3e7a956d2b725593f9695b8fe4a40b4adc9024da198de36843328c4f188e48f47b2915ea4d34adc9345263a56e498a715d2b71c553ffe7ff8c6ea27b4adc89e4dc5a2be31ba7a2d2b71e8942d695b90b49fbf4adc7ef50e1a56e43828a4d2b7229144fe95b913e9a274adc68950a5a56e4292795cf2b18dd36ce95b8db2a1b34adc86c4f8fa56e3e3a800d2b7200148ce45b91651e7a196c80e50dfa38e437a867c807202941864208f58a1cb3b34872833d202936162c5903ca2e327ec8b84ed39da63c82945c5631e49330632d8cc0a55734e436a92aa998b058469982c11b7140666629018a4131cec8ab4f119c7a3c42917ced911420f9c917908ca3b334dc73891d89adb28d47ac4f118f6a3c4464bcc93192e437a6e0c16122ad313669b8d8922f9448e95b91229bb706ac7ac4c45854e3d62933cca7252636c2891cc9f193a448a8eed2b7194e32948914c55a27647c2816cde704ea40b26a2cd4d1a8a311c627929a9c0331547004c0f981e312c62191dc9a07340c6374c5598de4a6462a8c4524cd47466378de31bde2fcc5f78c57247a47448668ce918464a6467d927924cd369e6d490e71f71482e95b920b16e63d145d08fe91b4d47be8f78c6e98e7405495a920b18d231cc9498dda988b1e946228c4d1b8235146a6929a9b3b329464e8fce9e5f4adc47c8d331a8e351450484dd237a3cd48a48d991a2e3cba908cc4b1ed231247c04d77a3a63ee46d28f671a13329c6529150a46b14bc25392349893312461f8d471a123b1282ecb0f23a641d47dc9234a27705948054f719ee244ec28c905ca2c30a0c7378e63068a3ada83acca7194a41d2681d29924cf3d1c9338f589f23315c7c88d091a063d62805d00b18dd2ffe420856312562f1c61dcef71e49301e6008c070ad5373e6e78c45189a4a6a749cbe5065638648cd4c518cb631427aecd31030a36625fed0d31dce)) (q (ReplayFast.packedGroup 6 0x2fac874901520b6487a6d9cdb320d2340461a8b9307a6301c63b842b1e823cf480b81371ce638dc8198eb11d2936ce5fa90c71c3a416c8004de19a8a002c62d81931bc242da874cd11201630347a28b0f20e203348008fe91e7a2e2c8c44dab9a22340c6808f471efa37145dd8eef1cc24964799833b1bda3da43e28ed90f8636ac934909d252e43a4688900b20d244bc73092590f8a4a5c9348f33067630d46068f451b663d040e8847b085636045d18bab180e45b45e78b911e0a40549048f691f3204dc7b190331ce63ac475b8e9f1ed543a66b9842b1e823cf4874900b1a8a3b643438d03186a3bbc6f88d010f86002c0e88f99026e356c6ff91dd180e31dc2158d8b176a2fac7f48c5b216e34e4370866b1a1d37b66a28d01096234cc6f6908c976b402c5fa90c6a3bb402c834912f026e356c7048687186a2f3c8198eb11d6e3a7c7b552979a22327c64e90d8a26334445d08ba91aed301e9478c069bdb205445290b698d7402c7308e3b18d647f46f691311b153df66a2900b1a22419c6818d011e8e1f0c1558f7d1e5a34448058d03181a34047a38e9f149e1f4c1a2929723ba2ed47c78b7118ee392c8c48ed9085644e487a8e17231646cc6158c1b1fc13df66648f7d1c76398485f90b71c0233746508ca919c22de4617842b22de3d0477f8d231d6224543b08f69195a427479e87b91db63e647a58dfd1c0638246c5909920e642c47918507117a38d4786907b22ed3df66a287c3199234047be8cb1122a1d841418f69216e2de495a8dc91e463c3c84c8fe9227612248f84cb19a8a3df458787c3199230346808ff31a3a32c47a28f4122c210aa658c65520ba32c4688905d0f86332468092051e5a402c3e18ff3117a332468089b305c241743868e071aa64ad42158f231b7a383476c8eef1b5e3bb47048df31b154816386909d1c0e481489c4cb19b9242dc703851b1ed22ed46988c77211a10ac3118f411e7a36aa656d29f1a2232a4650916f1dfe33846568cdd1962338c66f8e61181a3e3c90290012132413c5f58f231b6224ac6dd91771c1649548cf90a31b4640526ddc8bd1b75348e6a28d010f86332473090bf216e32a4650916f1dfe38042158f41185e30340058ff31d6e22f468e8d231c12361c6a08ca91942338c66f800b0252246c7a18cf50f8a0f1c7998f1319a20cec84788770cd231e4640906b20fd35067b48edb1e7a3e3c8bb929f1a2232c46569205209e36c46068f8f21323c8c6548ca119c6337c92c8f43078e40046688e0b1a8219a46d188b720293b6e8058c2d0f723b6a85fce6f0506414a617cb0f1e261f147a64dc99a2232c46568d531b9210ac8278f411e7a48128b0cbb51b01381e6a28f2d20ba1f0c85b8e6f1a0e414c7778e0717b646b282ecd111e1e2e845d4905ca56b34446588ca1195232b46e492b5209d3df680587c3181a3df484e91611e1e43d46b9842b1e823d1479e87b9185e398c7a58eb71ce6362c71f90be985f3514805929f1a223df43e18cc922c235cc2158f411e7a1ee46068f4521ea3c3c6808c2f1d6224543b082831ed23fa485b8c2d026e2fac6508ca9238a480c6fe8bbf2346467a617cd1120163df43e18cc922c235cc2158f411e7a43d4787909d1a0226cc1708ff30a0e3c346178ca11952480c5c583e922ca47747398df2985f35148058c0d1e8a1f0c85b8e6f1a0e414c77791651cba2e4c7f48e1d17ba2fd47c54f4ba01641a494f8eb1122a1d847b48fe9185a04dc5f591c5206640946fe882d232e069476c4df38bba37ca8b0d00b23163cf47a08d7308553df6688900b1e5a303468087c3176a3e3c63b90f508564a1c8c58f411efa45846508ca922de3bfc7a5929f20d2402c6068eb1122a1d847b49001185a2f9c28d8e11232e40946178c611e393d2e7f98f4b117a46248bb8ce9200a2da28b0cd451a221f0c6648d0122c2402c7968d4523164a1c6808e1719d2304c5c98f6922ce245447c8d331a0e3cdc85b5161a16e45848c44f4ba016398c3e18ff31d6e22f473991771b163d2c79690049e9747f476c50f59a22392c87a51dd9a0233dc84e91dd1e96402c8ea8d11213a0f4c7fc8c011e7a462c7878bb518ee10ac6c58e291bd22ea48f14f4b9e9610ac5da8d809e97402c8ea8d11161e42747a08d8b1e7a3bb45a88e291bd21c347878ba91aed47768ee8f4b1802459479e926323aa402c6f58e291f323ed47b48ea1239223e4699862321a23b9c73587cb172e42f2931cd8b1ae610aa8eed00b1a223cb476c909d161e2ed463b842b1e82362c8b28f3d1f323da48e4833b23ba448c9318f5b0e1a2f6c7e34ff9a0160f4c5c58c011e792dc6688900b176a3e3c63b8e4b231210ac89c8b71172633a294bce610fa6340c6808f4724b21f1494b8e6124b23ccc19d8d031a023d1c5878ff91b9e1ee40f78c2b176a47d26e7d00b161e398492c8ee900223ccc19d83450fa63a7c6068d011802373c5da8f8f18ee488c2158271116e2dfc78c91671b163e647b4887724e14a5e6d592971ed2366c805909d1e7a2ed47cc915a9d2b35147308e3b1a02415430288bd21c6399c86f4e399a22324c71c8c9f21b139fe73790549e2734446588cad21b14a5e73092591e660cec52784b11436423a6cdcf4108562ed46c04dab9a2236ac6cd90d89b9f402c3e98a4f0f86427479e91651a0e) (ReplayFast.packedGroup 6 0x405c21590892489379e6f18de722e9429e2ae89fb214d34c66a28d271a62493a80dc1611b82406c6284b6fa016388c6f187b9119a2dba6ffd00b185a3b645f0851b1bed307e6fe8dff183d2d8e8ea928f1bd62e4c5b18e2916a230d42988fc5101a42546a68a2b1852454c60251d98f1e4762798cfe921e9417e19481790982417c25780db1e623b7c79d906b190249c2861d0c32015427684e8f1e98db351463688ab1ed1334e6998d991d7a0cea78fd29f1a22351478f8cd31d12491c8008bbb1c9645445b38f8f255a22dc7408cc3232a46846e38beb17c6129c87a8fd324213c7e94f8cd31d12491c8008bbb1c9645445b38f8f255a2f74740919499a740046698f1f1d0240b278fce811e3d40b66a28d1120022eec7258def248e45445b38f8f255a40b45e58ed91726486c7778d2d177a2f8c87a8f031a8a49e47b44bbda53e2fc48ca521ba01638745f5921aa4233e049084cd39a8a344492390011c9645445b38f8f205a2f2c6968cd3116e2ef41c48d791776392c5b38f8f248e40048a88e81253e2f749568bf1232935e67778d791d022d848c48f7b21ea394c69d920d078e3ddc8658fd119a244443bd8a831f0a103c885907d015a1cdc8f34f859a8a4a7c6888bbb1c962d9c7c7900116c246247bd90f51db22e4c9239151255a22dc6f78dc7094e3f4c7c28beb1f023da46e28c6d17e246827c2d00b253e351470e8f85218e374c8cf8c5d186236ac908cf6918da37127bdcf2d2016378c76c8b931bde38747bd4b619a22491c11c833d1b8d3dee5f18b611ef548367298ef29b57351481d8dab1e8d40b68169247241a3c8c91a4f819f02353c9084d799a223cb48058ed9172637bc70e8271100e43d48c48be31ef6378c5b0cf8516c148d66a28d1117422ea462b92791b1a3d1c91a8dc4983f402c7968c1f183635e2816cbbb1c962d9c7c791512002491c8168bdd255a2fc4855502d9a222eec7258b671f1e45448009247205a384c7089189212e43d2816d00b1a22351494f92472002392c76c902d16ce3e3c8a8920d1cf6428c7328e671b8e08e45dc918902fa2fc45fa8c4724f241148d08c6917d6400a634cbe31d6213b47b490f51f4a09c46348ef91dde3c8c7a791d3041a43cc80a50a3a14643d45f18bf121554ab66888e131c22462487a823920e142ae94f90aaa003392c5b39001248e052c6889247019a371a908cd451ed248447608f00a48f392c5b39247253e34447408e4b255a40545f48e791a22392c95690151d0247445f48d8f1bf62ea487c4e7997e24652923d247200147466888e811c962d9c7c7915123a239e487a8e5f208e1a244fd8cd7078e3e1c7e8891b1f0634448e886250e3a371a7c1d0011e3e2ef43a58f8318de41aa73ccd111b1e3cb48058d451776392c956901517be3a045c68b671f1e45448e89005205642045de8e971cf220e44638e55071246645d391af245237e46fd8ea7183240045ec8b45217a0a449418e8d1d7a473c19d800b169a36648a28d7f1f7648ac7c08e4323063caa66bccd70cf2474266bcd111c9645445b391d119ae3aec94f8d1123a2335c7259151255a40545ef8e81171a2d9c7c78def1e3e2ef45f8919d201634446a28eb10e9638743918eaf208e3ccc19d83c70f8a27ec3448bf524f236346d090c7252222ac5ec8f69211a1adc17d88a125393aee800862520b6371a66bcd111c964ab480a8bdf1d022d9c66b8d1123a2189438e8dc699af40045f88d3da53e46548ce8e15202e37141c785ed23b52ef66888bbd193634f263ecc1919f548fe6228d98a48f3444725915123a23a2c92386251b8d365e6a2900b17ca3b645c68bf517de315c93c8f8b1a054746688929f1c962d9c7c792232312474487a92ad202a45445f88d97247e402c6a28d8d18ae49e47a38c4f188e2fbc5fa8e8d171a37bc0c98c7d17be431c5ec8c211e563a948ed8cd711c2371291fd00117d248fa6cbcd451a22402c6c68c5724f23d1c6278c4717de2fd47258b671f1e474487a92ad202a2e34911918922a237bc6e38d97201634445f78bf51c962d9c7c79223255a40545c68def17be431c6108cfa9b2f3b647778d9707a60bd48008f2b218e416c63e8bed23b616047b48cd71d820e4c94d8dc516ea3aea63ecd452016363462b92791e8e313c6238bef17ea39645c68def1db23bbc17a83d3218e3cac5f68f6907264a6c9308c7c9c9748347918e4b227147466888b67255a3e3c80a9189171a385c8e84e4b9a2245ec7258fad16e63e3a62cd00b241a45945fa8bef2435405e6a28d75202e35146ba8c59188643a49595017a3b63e946258d471e8d335e8338de319ad43a66a78f469b674a6c7b44fd39a2235147778c911cca3f4c7814ba5a0162e948b24c77972a402a603ce710f1e3eca6d5cf011a87350c7604f819a8a3da46078f80a0db3514699906d211930368058d111a0634047a38f7d1b8a2eec7308c0d1db23bbc61a92591e660cec6f68f691b561a1c5878b9307a6301c63b842b1e823d146d990e917da2fac80b8f3d171637847f4921f231208e480a50179a222c3c956900102964052874d00b1db230d45c98df117de2fd48634db3a016340476c8d03186a3d1c7be8dc517763bbc73092591e660cec6f68f690d0e36ac5878b9307a6301c63b842b1e821f146068df10f863d546d98d1117da)))) (q (q (ReplayFast.packedGroup 6 0x1a246338c6500161ed47c3914521b6425423a81931f753d067a08eb99ae610aa725ce711f531ed472e8ccb19563ea280dd01b2029390e4f2841d0bba3dc282ccd4d1b2148c693487b5246137d66fa9058a51f4a5c6448c9721b545f62da89b5223146f621c8dcc994b3ebc7998ca51ddd397e72f92589ceb37947da5169a2d24942697cd2f07263e1c7998ee9067642348af92451cea46f48be8e8d251d35de6278c57188e36aa84cd0991e462ea45d08d76a42f2e8490b5173974245ca736cc310d0e40ca6c4c77d206547ae6c491eaa44339c467b8f3324421f147c387c321c238a473891811cda49f403c9052a07f4104269903ea2d345a47c64dbb8efe2e7472b87711c8636ea93ec7c51e663ba493e833b1c95346e74c8d1b173542b66328c67215939462c08e511d7133262998cc89d732d346bf800b228a3b8c0e3877f1ea63ae48564fd398622f8486352119cb228946c14dcb9f9e4052643cc87190a372a641cf51214a42b46418e3320d53de657692071ef24192831d0631d3147b67209148a54b33948f692a49dff3bfc8bc4dc795f649fc7b452198d0e4862947ce971d42198494752ad9b1229bc8934f8f9c46363a8a8c8b71c89392e922908c9d9b39c49104d139c82344a722c689191e4a8472282710d12422c71d8b551c824302920c3d3240141c611c9070a2f345e47669240a0031a1c6788cdb986240ca71ece3d1a6e336a923cf691aea3e046e28edf23aa02248f04c819e564a6467b8fbe9dfb269477e4b8998da37145c48f809dbf3e047b48dc51aea4a547624f319c32385479851539e9a3b443e28c059e660cec7554fa992521724829905511523ea2910cd2f067648848be4da59ece3692614cf51157a436a6a6d02b25722e4430a8ed8a12b4a4488d4eb79ce61f4c75b4fc58b1633c48194ef398ce319472c814b019a3bcc7bb90ac9e2339c4788510797aa40ba6ccc48d1a6636648468661159649f48714e25971a27fc8154ef99df23c3c7a791e3177649426c7c3d31a154a7e0c2809721c535162b18f3d1e8235cc2154f07a02a3c1c8e952579cce38ec7308e6f21bd2d962b18bb29f1339cc7c44dc1908237026d7ce171b5e1c348d98ed8a3ff1f0c7be85331fe533d61538cf4971308244988daaa36330b476c8be11bde48044db8b7d204a0c8c8634cd39c4626dc3c2907897772eec6694ba5974a3c7a836cbbb20d937865dd8de09bdb2eec6f64ebd97763af2796cf2d171246c26f5d00b1bd62d948ff4e3f9c7e402a834d06924ad3f965dd8d451fc9489e7969226a4a74a7c9295275977649d27aacbbb1ea93fae6c78feaa3373cb48cd50cf9a22433a951d2a320154a16942900a98233cb460851b39e5a46ca68cd0691a3141c65dd90709d572eec7554f5b9a223d6a797cd111e5d391e6888e469e1b3c3484e4daf9b5e402a891cd11224535de6888d769df3344477c520b9a22482a749cf2d1d253e2e7c5900aa46748cc78f50919a224242674cce9201547568ea8e24a317462c8054d0b9a16402a875d0eb20153bb6776900a96db2db48055089a112402a900d20120153e667cc900a9f433cb47d04b95972a402a860cd451a2243027f7cd451fdd2fde6888bf6a50f4a1c80552839a8a4a0a946cd112519356e6ad900a999b419c8978ccc9967363c65952b19a8a4ac261ecc3d2015462668891889c1b3cb470652919a8a344494852afa0d24aba940d069250145a694f91689e0735146888f02a00b3cb48024c039e5a300a7cfcd451a223e7a93bd277201548968339224a54b2eec9524fab9b1e3eaa676cd8f19d9480e68892029f933f2480551d39a22474a925d067249535ee6bd900aa31f363c8c74d699e5a35a2822d29f20894976883925c98eb31d48054b8b9716402a6d6cd451b5949fe6a2927ea4d334449345295a52a402a927cd45249d34166828f1ea4f3351493c4e2b9a2238aa935cf2d24d53b166a28ec4a56f3cb4802513d9a2244f285ed0bd201547f68fe900aa02747fc805502fa38a402a8f0cd8b213945968b28f1e996f2eec65b51179776445a85bcbbb1a8a42da85dcd45177642ea85ccbbb1a8a42e26aecd4517763572871cd451776438a5b5cd4516d6478285acd451a2242d27efcd111a8a3f7a870cd451a2243828a4cd451a22452289fcd111a8a44fa689cd451a22344a856cbbb2159429668890a49f4f3e9c84e4f3d9e7a3c7a86dcbbb21b5436668890d89ecf34447b351799a2245e28bdcd1122f54876688921ca3c734448f14f019a8a3c02866d0cd20153c5e78b900aa18f431c8054d759a8a35d2842d067210946be79691aea35b3cb48d651a1a53e46828ced29f233942066c7908099d73cb48cd507999d641e28cbd29f232d465694f91949ff733ac7fd5059a20e41627dad1d51f69412e833904aa08733ac8215041a25e410281fd12f207d40d68349034a06741a48195219a43240ba815cd8f20554a3e9478458a05344bc8145027a25e409a78ad0691e2940968349024a28f451c10250219b1e408295ccd8f257135f66c78d7c98a734446a28c53256e404a6ead29f18da37526c2d12f026e3612607ca251cc228d492f8f870f863df42998eb69f1328d47a68e610fa63e227dfcd451f7e303c7b44e299a2235146938d2f21c149165dd8d451a520b0485d4f49a0163c7c6e28f491f36) (q (ReplayFast.packedGroup 6 0x369c92f8ba50f8a3ccc6c88d35199a3ffa86fcf951e5538c67108e5d1c7648c46728751194a3a643e28f87001632ac69a8d771e554a9675c8e9f021e392a69accf91ce242e469a928e9c433d045d68bb11cba2e648b28eef1c7645cc918928d1f9e339480a8e211cba2e647778e3b246233946528007254a38ec00587b51f0e38c47208f4d240e45246bc8e710c5638e486f52a5995646441f38d830f8a3e1c78d8129254a361c82987230a664142710cf3d1c1a3fac6c851ed801647b43da4c93991e38ec72e87511d3247cc64992a4a17738ec1f385932176497a788ce3b00161ed47888f871c823d348a44e4ba0a639cc8f04e0d9d7238fc5c58c7723c238d46d44f759e823ae45d68bb11cba2e646458f3d22e648c47e790151c763a2c6728ed91b4a2f7c71a91e11c7e364430a8f7517be38ec72e8ce51f0e497c7a683e723221ed47888e0d22920e1c7208b971af93dd60058cab23223a041f385932102497c5cb90bb8f8a3ba472090dd1a7242ea788cd371e2138d67398e351eea437c2e44c8b9cba48c47458f791b4a322c7e79015172226647c38f4d1d02392c706819b17da40aa645c129001632ac8288d07253242da725d1d91c953de64cc8e3b1cba3394903872315da1f147c38f771ef2246c6418a471912322c4278bd91a4e34e47108d391a6e349c57681f3190e327c28490e121c606ac68f8d25240e0f1c6688f530b024132710c7c5240e06ac4cc84f1060e47bc62b8f591d8a35d4710929516463b1c7508f169b4b3ae49468fcf17ee369e5d08da69897312c6d28b9498933c046a78c491d813d5630290e29b4b36947aa814b1b493d567a08f551fee2c3c67d918b1e7a422c777916517b62e4c6394bcb97964a0a6d2ceb9161e319c6328da5215a4a045e59282a5034a048a28c40a15b3d548568fcf21b63cd4771914d202a2f948fe91e11eba3ac49418fef0a3630c40cd90351a053d767a08f5d1f4640127aeceef1d4e3d743038e5d1ce63ea47ba8eb720a13d766ba8b612316146c79e8f69198a3d749595035984e40d25e5c51b179545167a08e5d228a3cf43868cfa983f39cc7ba5281961e36945c98bdb18e535e68298ff31cde39c487186052291369676c8fa31b4a35e472e92769af33d040c9919100161ed46bc8f35161e33ec60b8dff25023d048b28dc124f23da2940cd8d21c135e679e870d19f536968568ee3200b332c8028f8d17422ea47918da49f473ac49418bcb1f46402a5e5cb611b5a315c6815277988e313c8ed4e0d9e6a45247958d291a4e42347c04b9598962e54753814b1c192e565ca8c4b1d4e2c3c7069277172637848168bcaa4ef40b47a0819322ca312c7538b0f24ee002c7c3911b1af149de8c88e5d18812e567778ed9205a2e52706cf551eb63e1c88d4c7397ea2fbc7c58cfa98973d046258b0f18ce31946398e0d1d624a0c5f3927718624a048198f3d1d2e307c7778c510f7a052c88b52779c1a4a0c5878dff19f531ce6258c7324ee3ac49418be7186239b48128c2721da49fa60fceb117ce30c48128c271cda307c93f4e0d9e823ae45878def18ce31947068b931b1a31045d08bf517de49e46bb8e5d196e3ebc7064cb79dde466c7b48d330e76052c7eb8f55251a32dc88b90b91fee3cd473791c321160ae49248dc51e7a36a4682912f2079466e5f392039862431a7d7cb0f183e33ea706cc6718ca3b647068faf1e463e3466587b50296436a7d7ced917b63ebc15c92031c2e466a93bcf4118e62c3c6208e5d24ee2c3c60f8cfaa4ef365c80a8fcf228a3cf493b86251bcd43b65878b93250e363c70190bca28b11d40c99191001645148768b4d1d7e0edc3da8eef23b2452458c86971d9242cc9278d1d1cfd307e5ed8b931bde307c6c74c73961e3b646398eb1250637fc84a8e1e98e73b647068c6718ca31cc7918c571b1a31047c692791cba0e2466582910f6a2d3486d8d7f081e41f445e8f5898e73b645ed8b0f1f5e31cc5c691af1d0220e484050959b5a37de62b8d029f5f3b645ed8b0f1f5e33ec5ea8df720153ebe8bd8b0f19f64a1c6748ba10c4a36a25b0cd751886340a625cc4b16c23bcc0a58f5a96c32d848168b9496c340b475c8ed9161e3a2c6bc8b611e823ae43448e59161e11d40c9919100163ebc84a8f87228a35d46c1911b1f763cf46218d031eb231143dc8d171ed237ac7708edb23c233547048e27237e3e925b0cf551f9e4a347c3904717ee2e846d44c4b98963bcc0a58f5a98973d04587916517263bbc6f0902d179536666939148a4ff340c93f8f9a9947002c7aa8e59194531667a08eef17c231626f0cf0f17422fd45f78cfb243a3e2c5decbdf20292f2e7a086891cb22c3c5e58f551f9e3e1c80a8d8317be3cf4740918e972b3d045878b95161e2e4c7878f5b18ae36346208193177a2e845fa8bef24f233ec72e9191243a3e2c6f087b5202a3cd45f68d991ed1387e5f08def1aea310c6818c2d204a0c8c21191db1c3e389c8638b7d205d310e6218c4b23b535e66f78f0f1eb6315c6c68c4103262e845fa8bef24f233ec72e8de1232248747ac8f350f6a40545ef8b8d218e30b47b4848d096241b2816cc4720592ef66c692791eb12e5672c868917963d549468f87208e360c5ca8f3c979739640c99191212a31025cacb8b172a36a2816cc41189e1bbc3358d0ca12b) (ReplayFast.packedGroup 6 0x36a461e9014a027082481d4f99a2ca1f0c7318c09182e307c8f08f9920262f646198c491ed248bc6f68fbb1eb131266248ec521c239bc6909054a1872c3c8618c09161e2ee423a8baf1cc21a245d08bf524f236346bb8f59146a49641e38f3319a20cec5be84b11f852df66048def17de3da45f08c2d218e2e345be901521de3ae484e900b1c1239cc8e28d8b17aa47ea877d0ef22ea303c6ea8dc49f87423466a8fc31a612ebe5d08bf1175d3566731872313323562684cd091e7a34dc7388e631e1e487480a8e3f23c2054403e8ef50b323da47408cb29a1334dc7388e630e461e3c68450c39f9e4a349059015218639448b24bafa2e62dcc7a290f51e1e3fa490e8baf17ba405432f9044a1872e4c8618da91c26197c6bd4e51987a2e846d4502da05a3102665cccb1ca2002c3da8f351d55342636a8ef49b4f369c9468bb91a122e847ee502da05a39747188c4b22e648c494691af1d4e304467d8c1b183a1c3428d8f3d0572369c5e98ed91dde3a2400587b5169a3cd475f8f911f023da46248d791d3e18ac29991e11b8a14c473a4e89999646447408e891bfa36446458e17129248941da8df49bfb2e4c6fe4bd3a2e648c49468da71c2e2f246b48d911bc633a45e98bf3219930466258e31235e30447188c4b1cba48c47e7901517ca33ec95b8b9118e54ade8d7851b183245cc72e92311f9e40545f28ed922ca4adc9138dfb032e34446c8861517e22fd493c9131228e3da47918ea902c234cc7c682911fa9489e9138d91171a2fbc63a4c119e7a1c3467d4b8197ca2e4463951afa2e63974918928d235e33ec5c08cfb235e3974918928d0572369c70b8ceb18223b647778eed0a964784739862b24f23da41fc8d3324992e0679e8b812316364470b8daf24d6380c5c28e8121092e0615c8da69bfb0f4c6744ceb9c2e46ca8d7d1731cba48c47e7901517ca46bc6758dfd1bf633ec6888d91037a2e0476c8eef1722342c5a38d7c9a232e3494390bc9ae731147b44ba597c24002923ceb9248d3d067a08ba49e1b35cc786520b9e82482a919cf4124652fde75c8bf6a43f3d04688921e97f33ae46888bf8a3c33ae48f051659e8245927a2cf411e893d3e7a791789f4f3ae47d34f3d9e823cf26c8cbb1175a364277fd1771dfd3c7e75c8f391e3d2e6678791309c6331047188c4b205a3d0472e8ea722e648c47ad8b9919f6305c60d8c1d1c42441c7a08bad176239745cc9231251a33946478d391e223e546559191057207047408c93191642ec6d38dc51e7a3b645c59066a20f441c7a08eb922ca39745cc9231251a33943a89053194a3a648f080070f8a3e1c0058cab057207046d38e391bca495c93a8531254a3ed2883cf3d026e441c82591531f0207046e24e2199f630247538e211a723faa64bcd5f192d366675c84230fb23b047d38d6522f9441e7a08bad17623cf4918928d05723a046458da7174a419a825c1c123dd3fae6c692791eb134e671d8e5d246233946808f4d1da21f148718e6f1a724a3a8a4cf6918923efa7ffce3b1cba48c46728e711a6e4a3c3e28f4d1f5138c68168c4b18823d045d68bb119ca45cc72e92311eb64a3471d8e311ffe266451a820d1e7a45246658e8119163fac15c81c11b4e47bc54290671bc61ee482590bd1bfa441a7f5cf41175a2ec48b98fcf202a3fac5d68bb122e63f3c80a8d991ab607445c8829b1c0642f46c892b91706409a7f5ceef22ca2f7c7f5918f1b213ffe75c8f41175a2ec47188c171c7645cc72e9231251a33945cc8fff1e822eb45d88e5d173238c48b99231251a33948408eb91c62305c72e92311d1633947bc905323c23bb476c8da51cba3bac3a884eb24c23a62840cf3d2102323c7888cab23220ae40e08e812176369c76c8b8b199a3642840ceb9175a2ec471d91731cba48c49468fcf19ca40548408eed1ab6074414d8e0d23c237f47018d911c6a2e1c6d350819d722eb45d891731cba48c47e790151c763a2c6728ed91b4a2f7c71a91e112c238fc8098d9117aa185474090809fff45947108eed23c238d48298da71e7a2e946c881c11d0233327bfcd611abe4a3a6c4cbed1b11353e8f78dc51a023d1a959cd471a9e4aca833cd91076a419c7bf4c8b9f1a3c8c8984d99975a2ec48b98fcf202a3a2c76c8da517be291c8f7892719b235346c84cd9971a40aa8a4ceb9182e002c3da91ed22923364624928f1ed239cc7cc91e0999b33346bb8dc4970f409c5c38e812109414e71d8e730c56414c3e185c91f0e4a3c7a68d989c6338c48b98c8b1ffe28d45948f951e553ffe7a08bad1762323c71d8e5d24624a346728f111956464415c81c11d0242ec76c8c931e7a369c5c58d91199a3ffc67b8e711a6e4a3c7d44c8b991628d45948f951e55322e7a08bad17623ae46458f3d22e639749188fcf202a38ec9468ce517323dd414d8e0d1b2241047a08eb91e7a0a6c5c88e3b1f0e3cd48a18f4d1d3238b471a91e114b6409c5c189ef1afa3e9c94c8bed24923efa820c7c31d024ae45c19041204e3a7c52d8e4a9c6338c451a8b2921bd38c67a08bad176245947778e3b22e63974918928d19ca38847188f3d24be3d045d68bb11e7a459400587b5169a3e1c75f8f4d171e369c5d28d911a6a35cc67c8e711af2415474f88a9207e15647864d359f2a3caa92fccab23220ae40e08e8107ce))) (q (q (ReplayFast.packedGroup 6 0x3b649178eb1205a45cc5b98f4521ea3c3c7ad8fe9188245ec5ee8ba117e2311c6279279243a46748cb8e131b5208e46e59014a40740b4901927698ef2c3c8238c771e7a376c9455203961e2e4c6f7906d161e2e4c6f78bef24a2482c90f8f2317422fd493c917b242a3da46189203218e40545f084ff1dde39148388f3d171636a290acc4f188e4852901cbed240549165b98f4521ea3fa4620906d97ea311c627927924363da490ac815114a34326b6ceb11db240b45f78d6d17ba2fc4740919c9adb3b645878def243e2fd462b92791b1a40545ef8b8d218e35b46c6927922ca48543e28f331dd20cec8368c2d19f541b67b48815248a41b26e5c5671f360a0c17f8d0ca45f48bc5cc8dcb24de49dc93c8f4ca4df49e4816922f24ee2e648988f2318ae36346b68c5724de3b627a6d17316e63d1481690991fd23d347538999146a083479e8c571eb23da4416901317d6336a7a6d02d1e9a40b48988f231fa245cc5b98f4517ea363462b8f4721323fa45ee8e6117de3dcc6a787c5078e3e1c86887c31eaa43847958a251f163e246e288ab22d2477495788bd1e7a45f47d34fd19ed2363462b8f471ee6353c7aa87c5078e3e1c87090d11fa21f0c7b28f8921c637146dd91689e9b363462b8f4d1a0e3d627a6cd8d18ae3d347ac4d079f0e1f0c094891b0f8a49a47778c0d1a0e1d448f98c951ab2420a683cf870f861f146838cc921c53e265128e611f123df473487510a663a127aacc171ea9353e6c68c571e9a3d627cdcf9b1812353a6e5cc4124f248bc8b98b991b963b646538b731e8a40b484c8fe91f9e2fa45f78c5717ea3e2c6814fcfa2e640547e78d9d24cd372e8168dcb24f2329c8b98b731e8a42647f48bdd17de2e745fa8f8a973b315c6814dcba05a372c5ce8a3524f230246c68f58973b49e4604926f1e4644c26e5d27918ae340a653d17317262e446538dca9eab315c68151ff870e3532937d1651b1a49bc7ac91691e9a353c3e28f8723fe341c7aa526fa2ca398471d926f0f8a0f1c7c38fd10f862e7487088bd1b7639fa5ced2691ce234dc5ce928f1cce438a809c93120252ef690f8bbd18e548be93b922f19f6305c7538b0f18ce31948b98b731e8a40b460c8e7b241e1f1486d8e05183a483c7c387c3078e33443e282710d12398445b8c171d4e391480e8f3d197e330c09b91151f763da47df8c491a42347c7808c3f20323b0260ed1651726307458791651726305c6048c6518ce483c3e290db1c0a3ccc29792791b1a31cc6a790e117c22d8c1948f691f3e478260ecf41047246247f48bdd18e539ee816922f19f6306445b8e7b183a30245878def22e63c3c7ad922117723b647778ba117263a3c8678de32179306660c8c171d4e2c3c6338c65198248543e290db1c0a3b2475392151e660cec7c387c5183a306c60c8c1720523cf409b92791b1a3da46f690e09d9345945c98c7317ba2f7c90f90149c0b11d490a8f870f860f1c66887c50d1239845878ed91c0a43847648381198e018c8e38b6521c63cf47338eb918d64272764ce0515063b2468e8e7f9cfe438a93ecd3324f940a690a8f870f86246c6328c670f8a436c5878def22e62dcc7a28bef2052488c7f48ba117e62fd45ee90c7171a2dec80a90cd1c2645d2660cdef22e62dcc7a28bef21ea3c3c7f48ba117ea487480a8b8d17d2431a8c0cd370f8a39c48c08f330676457c373927ca45f48bc6608ed91d2e2c3c5c983d31b1e380c85e4e97998240b474b9276a45f49dc5878def18ce3194816922f161e319c632902d19f6430c75f868913f6411c3e283c71f0e3ccc86d8cd112361f0c19d84750aba356488a8f3d0f7236349488c1f1f323bb48f04ebfa18630245878def22e62dcc7a28bef21ea3c3c7f48d8d22f62f745d08bf524f23c147ac9015171a431c5ec8c2d18423da424684b1211a273475f8c1f1bd64782917ced91dde2e4c9178d090d1227ec82387c5078e3e1c79990db19a2246c3e184750aba38146ac92911e7a307c8f08eed1c7e405490f8bf524f235dc90d8f2b1d9a3da2814c9fb0aba3562747cb731e8a43d47f48d8d17ea49e490d8f591ed2123480e4e979dde323c76c88b718ce319474b8689241e09c43e283c71e663ba486d8cd1002232fc6618e051b9a44545418a0108ae347c75290b49d2f2c3c5c98e7b1bde45cc5b98f4521ea3c3c7ad8fe917722e845fa92791aee486c7958f690b32407432d90cf1dab2e2c79e4cc1a4ee2c3c6338c6522e62dcc7a2902d2442483c3e28f8721b61f0c660920f18ca319c3e2823921b5330667d8cc122ca2e4c7768d8f23c2382476a8f4123123fa45ee8c729dab39844cc8ed49983305c9078ee900223e1c3e183c719a21f141388689116e2c3c6608c8f1e7a373465f8cc30f723a5c88a8fbb1d1e4a4487090291a423a7c7f95221a2e62dcc7a2902d21ea3c3c7ad8fe918ae45ec5ee8ba117e249e49108e13215614bc6a75221847236a2676cb8d19d931de5c58c771b5134265878b9322e62dcc7a28bef21ea3c3c7f4917b17422fd493c8d771e0a40545f48f8b1a123caa917cb0f1db22e4c777922f24420f4c6c78e03217948867778ed922e639845878b931bde2dcc7a28bf524f236346bb8f2b1a6e2ca475292151d1a1b5491192211fd2486c7b4522fa2e62dcc7a290f51e1e3fa48bd8ba11e0a) (ReplayFast.packedGroup 6 0x3b7a774cf3d0ea2152c7798e591c7648bc15c8ee90382369c9088e9923de386c04a92311d4e264c83c4ca39cb2339471d922f1db2422479e8c091d5e328c7588d8f1b8e4ac49178ed921123cf47778b0f201a3e3c3e28f331d4e0cec93c8e291b823da2958d2b11a0248443e292691efd4ac68a492b11b1a3d62651ced9194e48bc8448f3d1dde305c6518fcf1da23b645f68c729da348c468081ab24223b4479990b91eca49e47b4520ba4a23fa4905921f1e46426483892791b1a11d483a917b0d1231dc7ac83d31eee0ca48539222a1eb48bc67d8f051db2422479e8eef22e62dcc7a290f51e1e3d6c82e8b991fd22ee47c783d31742311c62792791d4e26dc90e8f6902964a6c0b090151f923be26c7d22f1c4626dc6c79069161e3f3a918ce592462339471d8f3d245e3abc8a48d33178e17cc19d8623139a3ccc8908ed721c24a3c644913d24ca47dc6a390391932177420e8e9b1e3d3c1667d8c09245e45cc5b98f451e0a45c476d8d99223648bc8448f3d1cb2339471d8eaf1de6052c61a8dc723d234049088f7f0f893b6e60b922f1d5e459476d8eb121a6311c62792791aee343494d8dc51ed226dc6168be1204a3f143ec8f3d25423e9a869cedb21a63ac49178fcf17be311c62792791a1a4a6c7cd8f690efa26dc6169032a2e32fbc7f4920b243e42645fa92791b1a41d47ac892b22e242247c78b931e7a351475389b7177a3da427f84c121823c9477b9270a2e3426449590751be211d48b89165213248bc11c915123122dbc79e5171a02a2f7c5c690c71842488c4fd90470aba0f1c8b88bb3016e33da782ccfb181245cc5b98f4521ea3c3c7ad905d1fd236345d08bf517de311c62792791eb23c145c9814b1bc13c169178f051d624a6c8d88f689e0b064c8b2917b1e0a48ec6f88bdf171a431c5ec8c2d18423da47e484b11b52396c7ea8161070633da91dc14b20293dfe94f8f7f1dbd47a63a88e591812452495885f3098247a47ac8e991a5248ea61aceb121123cf461a89b724022f8468c8ba5204a40cc7808957254634326ccd11b1d6248bc8448f3d1cb2339471d8c171d5e45cc7b98d99194e48bc7118df122e626dc62c8d8f20d23c8c8544d999b3244146728e3b18ca319c80687c5078e3c6c72090db21c211d465f8b64a20b3f3c5ef8a21220a2eb45d889ff1c4a4162882cda7220a46f40c280970f8a3ccc85c8f1b1c8138a660b914921c238a40b08d291b71446e88d922f1812344c8448f3d1ee6329425787511d5e26dc9008be11dfa40047468fa7087233440d589b51b8533460e091ee9a2749e46c68d131eb12e9675789b71749344e6028f68a37b2bb49328d1b2291446e6538ca31f9e2f7c6394ca3a45e2c3c6518f8f1f0e3a9c88d52a18152323c72c8ce51c761d4495091bd144a2d5468981f2a20b2bb43128dc71cb2339471d8c17229228940d592110f8a0f1c7c38f33220a334448d83411abe33546b090311ace35946b5917d231936666e38dc51f364ac47c04f01a3de3e6c51281ab24223c046cc83c6a1a748bc7118b0f21a63cf44668b6d0f7240bc6198c4f24f236ca76dcc091be2305c9178edb17ea2fbc93c8d8d1eb230147b48c2d17c2431c5cb8da5057247b46d38f3d1c3611846694da5a4f230246c68f59180a3da472c8edb246245949178fcf1b4a36248ff8f3c9a87350c7804cd398123abc4db8c2d17c234647e28cd31b5607046e251eda2ca39646728e3b0ea2152c77492111d0e47b45bb51ffa45e2f7c8b98b6d1b223a048ff4d8995da39646728e3b182e26dc6168d191b12496c00587b5169a3e1c6ec921123da47bc64288e31851496e72c925b148e3b047808f9a9b13264c6c44edba45e388c6048b0f19463e1c88d900d1e7a3b6c93c8d8d1ae533de79e8ced1f4d33e667c8cf71f7e4ac46fb4ee9991e33943e28f871e663ba4720800b0022464492d8dcd217228a49165071961e3bbc76c907122a23b548c44d5f99124a3c86c8d5f1ea2275c8dd4c059cb20a9c7688cf5180a32d267aca2519e932d672c87c50f6a32d2773d1d523c13f4e5f78bf51fa534362b984631a19434e3448e5922ca319c6328563201a1f141e38f871e66434c77390d721b63344005819308ea3d0c7dd8cbf16ca38bc7ef8d2b1a6e1b5401591eb2556469c85c82331ace3e728cdcbc91726466a917d22f22e62dcc7a2902d232e42647f48e1117c62fc4740919499d72f246758d69183636446f190cca32f48bc8cb8be31c222fc47409194a0c337fc67d4e919d2241849195197961e48bc8b98b731e8a40b45f78fe92416487c6bb9277232e48546fe8b0f17262f6c6394dfd9dde08e458791891bfa2e2c8fe8f2b1e7a47843158efaa42b48bc5c9901517ca31ca8cbcb0f1db231f46888239231134465f98bc91c2e33ac6f18cfb1836433263eced917b62fd45e49015171a431c63e8dfb1a2233ea63ecc7d236548be8b98b731e8a40b49178eb1232e42647f48bf124f249dc90a8f6917d63a048ce5197a45e40b48b98b0f1bde465c5c992032489465e9178eb1205a3b648b291971ada49dc45b8e45191e41c41388689161e319c632917316e63d149078cfb0f8a0f1c7748c171d02436c6688011197e330c6e691151f761dec870929d090e3c3477f8fe917ba2fc48ce4eff9dfe46247078de3249535b66b69276a32f)) (q (ReplayFast.packedGroup 6 0x2c3c7f58b931bde315c6c68c47189e49e47e9929b180a3d627f5ccb91fd638646048cb91ade3cf482d8be116da405c5b08c2d026e3f144298dc49c33311c62792791ed24a6c6024feb98ae3faa806ced91dde403479e8c41211233ea838d2511fd2487c7a78c5724f2363467d8f5920e2326c6048d8d18ae49e47ac92511e462c3c5d48f6719f635dc5f78bf5243e2d9c7a28fe91bde38647b98b93177a3f4c646833d054e46247a084c11da5386658791651c3237148a88f3d17be302458787b91bde2f8461690c7171a43945428d8497bf3da4781901517be249c7408cd8a0e33b647779071172631cc1e9901524462fb44fd90471ed230ec7c382a71e7a30348449276a2a32c3c6f7856322a230ec80a8f6917be2e3461690c6a01b30247328c9120b638ec587900d0f8a3e1c7998e4106763f948708dc11f0231049208cfaa1c33e5495990e11b8a00ac6268ee69f0330247b48f81248e3b7c6ba8dc523aa478471b82e31cee449a5b6ccb91ade3cf45878b6d19f54ace9598c431aea3d626b7d279181235bc6808fe50ac6459461d905b161e3da47cd8cf118ae31046818bef236132e65db8c09161e3c3c62b8d8d175249e467d8f5919722edc6048b0f1e1e2ea48e98cbb172631cc5ef80cd202932ee5db8c09161e49e47878ba923a633ec6278c4717de2fd48b28cbb176e326c8b28c571b1a49e47ac8f0f1752474c67d8c4f188e3a446048b0f17de2fd46f78c2d17c2431c5c680cd20293a467b48161253621047488ef917762fda65dcf3d0f7232ec6048b0f1bde30b45f090c7171a033480a4cbb9ed24a6c65d8bb7161e33b47e48fa723c6492475e833a9977033480a4cb99db22e4c63983d319722edc6048eef1752474c93c8d8d19762edc5878bed1f923da48f184b11082396c69981611fae34cc6dc8bbb0c4606148714cbb819a405265ccf3d17161c748f151b9993a30247328e591c760a748dc8cb9197642c47418d271a2a42d28ebcc09252e1f1455a868d1d0e475c917c0cd0e3a38b271ecc091cca324471e8e831a4e42d270ccc9b1812459455e9189094e2fda6b7ce65181240343e28e3b22ca324472090e10daa32f46b74fd3a4f23f4c7b44c9b993630225dbcbb71811327664e8c089ccb39946044c9f993e30266048e19245e31541958cfa9c3348bc6048e191d5e45cc5b98f451f9e42647e78f05161e30249178c0321d633ea84cd0991fd233ac8d68d911e5a0ae48b98c51235a36440a58c09245e369c6238c4f18ae49e46c6913119f64a6c7ac8f23065621049358ccb12923e32796cf3d107a3cb481f84610dda369c5238f48a35b33ac604922f21d633ea675cc09245e3b6470c917317e62fbc67d8ceb0572369a628d22f1812386462891ad17ce49e47b44c51981248bc05c832b1901300e604922f1db24594601873b1e7a31440f98f3b1b82315c93c8d8d1eb13c165878c091e0a2fd45f7927923363da2782cb0f1e0a41846044f05a4f23da27e7cc091f9e30245878f05245e43ac67d4fcf9f9e2f948d98ca718e546ce604922f1c323b648d9832b19f5314e94c8b73108224e46294f05a45e302470c8ed919f60cac8d94c819f023202604ccfb181248bc7828d17194600940d3903b1eb2044c7b48df1188a3d6c2768f9b10ee3ac487a9173144a12c4847911f06763ccc5c78f251b4e1d4479e908916de3b646c88bf117e644c492e8f8d1e45345e6f88f5b19f6305c782922f1a2e494c76c8eef0e7642246478d331e7a1d442f98c3b1a52438489f8b550f8a33fc8575253a4f2494a694ce3b1a5a34a46dc833b1e6633fc8924c3b8be6289461d8dc0a4a73c149178f6917d62fc492950f59be233ec604922f1e0a385487a8eb1022613b401281a719463e6c81d8f691eb2311494550f59e0a43d47ad8df119f63c14917915121263cf48448ed8a1eb43d47774f5b9be233ec604922f1e0a38547ad920b1d6213b401281a719463e6c81d8f59188a4a2c7e78c6517d2457c72f8da70cbe2fc48224c659e0a48bc70a8cfb1be23d6c9058eb1194613b47cd81a7004a40ec6048f59188a4a2c7e78be922ca329c639528b89624a2c258892b161e31947118c172392457c5ff8623046e33d47928e471e7a392463f88cd0f723cbc6f5911921c64784756870120863a7c86a528ba2ca422479e8adb25163bdc847520b9e0a482c67d922f161e33947c78ea721123cf46f88f5b182e3c1487a928b1dde1f1479981611b1a438419d91569eb73c149178f5b1e0a482c587905d19f63c1470e922f1b1e46c282ed2791ed13d6e0898ca31ed1482e7e78be9241533967828ce51db137c69178cfb1c4637c47828e151c3a3c3c7ad905d22f62e845f990cd1bc636a411c922f20ba3c1470a8bf11d1633045e88e812329328e01281a71a85345e5ee922f17e2494a849cbdd245e2fc4929515f91f234cc3e28f330676457c8e490931a2e4382672cbdd245e2fc4929520ba45e2fc492950f597ba48bc5f892529e0b48bc8b98b731e8a33ec6048f051db2422479e90f5241638ec9178ed921123cf47778e23182e3abc6728e5919463bcc3a892a11f4e3ba475891e9245e422479e87510a9639647118c09136e48044d28f151d1a226c02c92a31a8640ec6ed82b920c6369c74f8e1b20f147a68f48dc71a02289490890c10f8a321c94f90d9192e) (ReplayFast.packedGroup 6 0x3a045f88e1124a246546048be324a138466048e1124a130269288c091bb64a5c5db8e1d24a2376c5878def1e1e302419e8dda9e1f3c3c604925117e2315c93c8d8d1cca129c7818f6917122fac740919c9ccb302470e8e6524a2363493c8c5717ea2fc471d8b0f1bde3234777916517ba2e4c8638fd317b2311479087c51e66437419d8783211a3a04758919c9e1f3c3c6c68ba917e22fcc5fa927923c6474c7098de3219a38248228ed924a22c3c6f78b931716486c79e8f6921162d540f98f3b1b822dac49c8fb29db33b645ee90ab246941169288bf11dde2f747409044a52f4a5c5cc86231d16369c7098bf118ae49e46c68f9b16ce4944699873b247e3ac474091a096cf3da45f58e8120893e6e928927917e23bbc5ee90ab1f36129c6044e8b867a30226edcddb176e3874745925118122c3c5b38def1e8a326c65e8ed91dde2e4c5d48bf117ea49e46bb921b1ed247645db9251175232f47778b0f1db22e4c64d90151c3a30249289279161e37bc5c98bf524363da49428d771b1a315c8238abd188a3ccc7cd8f8b17a248f48369277211247547958c4d23c13e2e70e925124f22fd490d8f6918ae36346228d7717e242ac7c58e151e5649dc8369180a02b3c3c8e9901517d231ca8eccf3d02f247643448c90a3b33c3c8e9901517d23e2c8ec8f2a9bb72e646ed8c09193e2edc64e92511b623ee45d48bf1242e3f749498e1317d2197c8ca4ddba4f2327c6048c9d24a24a5c3e28db11752315c6c6921725262fa46ed8f3d205649445f48b9118e540ae76c902b1b22481c7cd89270ace3532903cabd1811376e6ed9206a3b3476493b8f3121562af47cd523d9e660cec91e8d2f216932f69288b0f17ba32f45c98c72997b2edc604925117ba326c587916517522fc493c8d8d197a49446048c5717e245945ee8c9b02f23d3c3448abd19222e24740919c9e9f2edc6048d8d24f22fc45d4916519363d3c78791d3202a2af46048e8b24a22c3c5c6817917ba38cc7cd90210ace45a40b08d3d1cae1d2c39183f920d6302c8488d5d142532f679e902b202a474c7879047157a1f147cd90ab1c2a49dc7408cbd25224674758927d18d940ae604925117ba2e348158abd1f3540ae92889270ace40aa5c4cb8924a140869288bdd1f363da42b38c6d0efa46745179020992330246488d33187617cc0b08f251a521f141e38f33216a0cec9558cc51ab9326e64d92511c3a30f47778b0f1db22e4c9468def17e22fcc5fa92791aee486c7b4928521ce30249288e1d1dde3b648fe91e114f238dc5c98def1c262e2c6f190cd1e7a42f47048c2305c6449c8ac8f2aa1cf439c80a8e81218a402a61ed25117ba2c3c61e8b9318e530f664d8e1d24a245945ee8b0f251a37bc61e8f0f17e22fd46238c4f24f235dc7409045232a439c6fd8e15202a476c5c690c7250a42f47468c211d4a3caa61ecc9b176e49449468c3d21ce478c7d59014987b49445db8c3d1e0d387670e92509d173a2c928cc0924a232e40668bf91752485a5fccc9f193a2fe49288db120e22e049494bf99812494465c871d193630248b29251197241c40668bf8a4a3326c5878b671e8a41c492890711ce22c3c7d48f3d231633ea928d2511fd2487c7918ba91ece301c5c98bdb18122c3c5f78bf31ee6365c80a90e518122c3c5c98bc91c2e2e2c6748de323fa3cf474690cd23c2422c704910c97b73bbc5ed8c72980f363493c8c57161e45946038f3d20c230245878bef1db234448c48e631c6645946bb8d8d24f2315c0bc872323b23cac7ac8dff0d2e3da482f8c7ca0c349dc8308cfb1eb23da474988412035301e8c58cfaa3b3327c64d87231cc64764603878f031a0d2464190649f532c3c5c98fa91dde2f6c6394fa99f5230c47d68c311d5e4a0c72e4fad9812326c1948b1919222c3c9468fad23fa478453c82e3188243ac6408c531a6605846e084b10c46273411b911917fa3dc47218ee5221e0a6484383251d4530c65878b93186236b45f38fa116c24a1c8e64dad9b5a39766048fa90d2e397458791fd20de47826d6ceaf17ce3ac46d68761179639b47cd506f94f238dc171862b1ce641ba7d4cb0f1f5245249368c9b181205846998f95251a3eb453c8e37256639741ba83f90c56333a959d2b321d63cac62992aca4db47f48f052ada4da4ab27d4cb0f17262f9c6188fa925324a1c28d8ffca5333e5494c8d369f533e849594d379a6e3caa738cc091ce21c7464d916517f241c2738c0cd181134de36a8d371cba4764738878f0f6a3ea48bf8c5b0cd63572838d071173232e46048e59252e1f1491792111c5a346a917cc9d193e302491792970f8a38ac005913d214a448c71e8c9d193e302472c92970f8a44f48918e2b23ae46e47438e2d173538f67778e3d1a5a42d460b92951a5a42d460b8f951cb2301c6c1802b2566120c6268f43232247846e28e811d6233e4298898f24314a5679e929518123964715800b18b62ca485b866b1ffd4a56959929519f23ac44168aaf1e2a309c93f8f58a52b302472c92970f8a38ac00591911c5a120c5cd527fa4fe1bb494a8ffb18be350a716cc09252e2ad4066871d1c5932e6604921f1f7148be64e8c9f1812459476c92970f8a2ad489e90a5224639648eb8e3d242248bc68d5071961e2d9c7a29071181232e482d900d1972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180020000000000000040000000000800000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180020000000000000040000000000800000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j6.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  exact peel_all [8,34,59,102,161,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b51,b80,b87,b88]) rfl
