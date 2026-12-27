import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53331750363153)) (leaf 70926620696633)) (.fork (leaf 67626206978075) (leaf 5021748))) (.fork (.fork (.fork (leaf 54139323) (leaf 649)) (leaf 64328209031237)) (.fork (leaf 437334549187) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 140204444672215)) (leaf 114912455172233)) (.fork (leaf 1049843277800734667185862017064) (leaf 478410187567))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 29139004465157)) (leaf 4309293)) (.fork (leaf 35738356211759) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1049828770395719859609753681960)) (leaf 134702322458677)) (.fork (leaf 113811198697607) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 58384681) (leaf 62125695688749)) (leaf 74225826193411)) (.fork (leaf 59928820162629) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 114912724066501)) (leaf 4358509)) (.fork (leaf 58022805) (leaf 4456873))) (.fork (.fork (.fork (leaf 4538769) (leaf 7129)) (leaf 96218744414255)) (.fork (leaf 4309317) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 57809787)) (leaf 46732801122309)) (.fork (leaf 4292909) (leaf 475322802985))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 58384737)) (leaf 599)) (.fork (leaf 70927023611969) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4489713)) (leaf 58384685)) (.fork (leaf 131403384741935) (leaf 57826173))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 99517815234611)) (leaf 141304224751809)) (.fork (leaf 80823433846787) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 52642485)) (leaf 44532435656719)) (.fork (leaf 136905641205941) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 66528037642313)) (leaf 89620063739907)) (.fork (leaf 4555201) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 673482905652448238364382052364)) (leaf 55958169)) (.fork (leaf 464449839883) (leaf 734096635537178628))) (.fork (.fork (.fork (leaf 442301211343) (leaf 138003542139035)) (leaf 132507191861423)) (.fork (leaf 812149115899509316028228730888) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 55974555)) (leaf 123705863938193)) (.fork (leaf 120407060602907) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4522395)) (leaf 250)) (.fork (leaf 138004481728715) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 127008828350631)) (leaf 4325661)) (.fork (leaf 134706081079523) (leaf 55990941))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 62129454243913)) (leaf 1178595087991454503742496538716)) (.fork (leaf 52883652708) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4588003)) (leaf 4309253)) (.fork (leaf 457201197817) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53331750412305)) (leaf 970605442699177659059233914888)) (.fork (leaf 55073325) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53221707)) (leaf 62128917192777)) (.fork (leaf 439213826761) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 33538661785629)) (leaf 827006209390692394298373619726)) (.fork (leaf 822053845287203943693542785036) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 466060649233)) (leaf 140204578857083)) (.fork (leaf 141304224751841) (leaf 4424141))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 117110136348821)) (leaf 67627280851043)) (.fork (leaf 53959077) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 87421577420827)) (leaf 4210999)) (.fork (leaf 56187573) (leaf 4456897))) (.fork (.fork (.fork (leaf 4571561) (leaf 56515293)) (leaf 123709622067353)) (.fork (leaf 792339658304644129070137081888) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 70926621089889)) (leaf 107211175518211)) (.fork (leaf 4440475) (leaf 4227345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 57629541)) (leaf 4522465)) (.fork (leaf 105015105871919) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4366867)) (leaf 103915996995637)) (.fork (leaf 130303739076653) (leaf 4243757))) (.fork (.fork (.fork (leaf 42682916941) (leaf 4456849)) (leaf 140204578398331)) (.fork (leaf 99517413531813) (leaf 4391277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 48934106603545)) (leaf 29140078370853)) (.fork (leaf 1129066605497276867736515969096) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 123708011454617)) (leaf 137996964552795)) (.fork (leaf 4506031) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4489645)) (leaf 123705863954577)) (.fork (leaf 95115071037453) (leaf 4407751))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 132506252353737)) (leaf 4506085)) (.fork (leaf 1059748007188411278803332268172) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 119311441764563)) (leaf 52822711)) (.fork (leaf 4334095) (leaf 54729219))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 106115557138605)) (leaf 455590388467)) (.fork (leaf 4424129) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 625)) (leaf 124802288115811)) (.fork (leaf 53823291506) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 136904835899561)) (leaf 4555191)) (.fork (leaf 615) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 78624276406403)) (leaf 137997233119347)) (.fork (leaf 42334217707533) (leaf 55777923))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 125908377215173)) (leaf 112707257376845)) (.fork (leaf 136901614297269) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4243741)) (leaf 51944013910)) (.fork (leaf 85218258542619) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4424185) (leaf 62129856897071)) (leaf 114912455598217)) (.fork (leaf 86322065793051) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4243717)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1168683104938148213610415063128) (leaf 4276553))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53762445)) (leaf 87421577486363)) (.fork (leaf 593) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53331750395921)) (leaf 111610833232003)) (.fork (leaf 4358441) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 4587973) (leaf 56924943)) (leaf 137997233119291)) (.fork (leaf 96217938911367) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 95118293082253)) (leaf 4587977)) (.fork (leaf 732911281978543932467369525284) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 55040553)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 66524279136309)) (leaf 46843117578)) (.fork (leaf 53008689) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4440523) (leaf 66528305913909)) (leaf 822053845287149898848545570828)) (.fork (leaf 437603017411) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53332690001999)) (leaf 85216110796811)) (.fork (leaf 53795217) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4268551)) (leaf 106113677910169)) (.fork (leaf 58384761) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 62126769446957)) (leaf 96214716899343)) (.fork (leaf 136904298930329) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 1030033818471898054197563752480)) (leaf 4522419)) (.fork (leaf 35737416605737) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 133605898084451)) (leaf 44535388905541)) (.fork (leaf 812149115309177476872504115208) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 54696447) (leaf 53025075)) (leaf 4505997)) (.fork (leaf 99517816021045) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 123709085556937)) (leaf 822024830477183337389646970892)) (.fork (leaf 1143928535577249675705230868558) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4571585) (leaf 54499815)) (leaf 54335955)) (.fork (leaf 138004481663099) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 136904835670185)) (leaf 693292364427837485998026178568)) (.fork (leaf 127008828317795) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4506057)) (leaf 141303956300009)) (.fork (leaf 48933703852101) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 15971647750865510403)) (leaf 4571547)) (.fork (leaf 52212482138) (leaf 4440469))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4473257)) (leaf 130307497681093)) (.fork (leaf 54494462076) (leaf 124801482776643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 127004935774343)) (leaf 4505993)) (.fork (leaf 107211712913411) (leaf 53002939))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 30239724216359)) (leaf 129207851311203)) (.fork (leaf 68727597867061) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 57990033)) (leaf 1138976170883411369896697167948)) (.fork (leaf 44) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4374849)) (leaf 1119161876109595754168954421316)) (.fork (leaf 141302345244833) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 26)) (leaf 139103322218701)) (.fork (leaf 100617059377319) (leaf 4358465))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 128107668906183)) (leaf 4473301)) (.fork (leaf 56908557) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 454113813233)) (leaf 673482905652376172523805573128)) (.fork (leaf 4489725) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 70926889590881)) (leaf 15976151900248694787)) (.fork (leaf 24740152582149) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 762606125262424593148619816980)) (leaf 54876693)) (.fork (leaf 4473317) (leaf 4235779))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 138005018534011)) (leaf 18144022437905)) (.fork (leaf 132506789388457) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 119311307448473)) (leaf 4522491)) (.fork (leaf 35737416622125) (leaf 39192829977))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 89619258433539)) (leaf 119311441764553)) (.fork (leaf 16516663028425121947) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 911196409186092210183895384112)) (leaf 45501833335)) (.fork (leaf 57662313) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 66524279119897)) (leaf 16476099295160590435)) (.fork (leaf 101716973494325) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 445120127705)) (leaf 653)) (.fork (leaf 4325697) (leaf 54548973))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 62129722695761)) (leaf 48185458718)) (.fork (leaf 124801482793059) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 43891023967)) (leaf 99509627953173)) (.fork (leaf 7194383321030331514884) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 46734412161093)) (leaf 95115071070253)) (.fork (leaf 132505178595533) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 55630449)) (leaf 4292939)) (.fork (leaf 55269957) (leaf 44025258081))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 110512261243017)) (leaf 435857973953)) (.fork (leaf 635) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 55237185)) (leaf 66526426865737)) (.fork (leaf 647) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 124806046703747)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4497955) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 67627817787491)) (leaf 58383297)) (.fork (leaf 88521223381137) (leaf 16512158879041937563))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 53975463)) (leaf 123705863905425)) (.fork (leaf 66526426767385) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 881482221023039860632889884708)) (leaf 124808194449539)) (.fork (leaf 123709622509781) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4227393) (leaf 5021876)) (leaf 56138415)) (.fork (leaf 1030033819615609698666218127392) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 127008827564131)) (leaf 436126442177)) (.fork (leaf 45636067449) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1105924)) (leaf 673482905652448238364382052360)) (.fork (leaf 72019286728707) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 114912455614661)) (leaf 4440573)) (.fork (leaf 99515801968661) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 54352341) (leaf 99509896421429)) (leaf 732911280207620468745741565960)) (.fork (leaf 1163737994057491022556762914902) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 96211495673871)) (leaf 99513654485013)) (.fork (leaf 1158785629363652716749034520660) (leaf 51272843340))) (.fork (.fork (.fork (leaf 53565813) (leaf 841863304062557166928214392852)) (leaf 18144022437911)) (.fork (leaf 4301323) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 16084238292916330507)) (leaf 66528440279095)) (.fork (leaf 817101480593356629586108497930) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4506029) (leaf 577)) (leaf 1049843277800734667185996464168)) (.fork (leaf 76425118900227) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4522453)) (leaf 136904298930377)) (.fork (leaf 117111747322053) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 58384705)) (leaf 55433817)) (.fork (leaf 4424149) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 124807791796355)) (leaf 911196408632676376074215096368)) (.fork (leaf 4276505) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 55450203) (leaf 46173003905)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1178586625400023222798062420060)) (leaf 114912858317001)) (.fork (leaf 31339638497305) (leaf 470624609051))) (.fork (.fork (.fork (leaf 57056031) (leaf 106115288703129)) (leaf 85221614641283)) (.fork (leaf 35736342732817) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 51132727140421)) (leaf 58384717)) (.fork (leaf 92918464454791) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4243781)) (leaf 53332287332425)) (.fork (leaf 67623924883483) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4211019)) (leaf 87421443301511)) (.fork (leaf 68727060930605) (leaf 466194883345))) (.fork (.fork (.fork (leaf 58384741) (leaf 132507057823917)) (leaf 16512106102483017787)) (.fork (leaf 4309265) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66526963769429)) (leaf 4538785)) (.fork (leaf 1134023806189555049689116655690) (leaf 4571545))) (.fork (.fork (.fork (leaf 56367819) (leaf 138005287166179)) (leaf 46440415236)) (.fork (leaf 138003407855771) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 127005338443943)) (leaf 56628003282983)) (.fork (leaf 137997098901619) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 55531042086981)) (leaf 1049843277800734667185996234792)) (.fork (leaf 53331750395977) (leaf 121509793800333))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1238016210762704572061983604852)) (leaf 1015176725534081272640691126410)) (.fork (leaf 72022507954179) (leaf 54172095))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1247920940039705221737177874552)) (leaf 4555235)) (.fork (leaf 96218744217647) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 438945358537)) (leaf 4276521)) (.fork (leaf 112707257344069) (leaf 4440565))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 1228113899115955198962762645616)) (leaf 39033669476355)) (.fork (leaf 1228113899115955198964373258352) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 139103322218709)) (leaf 67627146567723)) (.fork (leaf 4587981) (leaf 42414448713))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 693292363247137775041065943048)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4424089)) (leaf 85214231765019)) (.fork (leaf 4456905) (leaf 463107498759))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 103916265447477)) (leaf 4538755)) (.fork (leaf 102814739554331) (leaf 48930482233367))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 137996964552763)) (leaf 98416693764227)) (.fork (leaf 673482905652448238364382035976) (leaf 4473289))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53332287234073)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440571)) (leaf 141304224555201)) (.fork (leaf 136905775308983) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 931005867666333557036501762104)) (leaf 96218610196615)) (.fork (leaf 940910596906454227163330347068) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 45099130993)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 476933612333) (leaf 120406926254107)) (leaf 72018749874179)) (.fork (leaf 101716973658265) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 44535522664463)) (leaf 30238650343447)) (.fork (leaf 135801968418967) (leaf 24740957921293))) (.fork (.fork (leaf 88521357598865) (leaf 14844413698051)) (.fork (leaf 4456887) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4456951)) (leaf 1183547452611514839355532492894)) (.fork (leaf 123709622493337) (leaf 4473223))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 85221748859011)) (leaf 42336097181701)) (.fork (leaf 121509793800269) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4489633)) (leaf 439079592649)) (.fork (leaf 58384725) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 47380054034)) (leaf 4268551)) (.fork (leaf 4440461) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 58384753)) (leaf 40669405231)) (.fork (leaf 44535388905489) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4489723) (leaf 86322064891931)) (leaf 4440493)) (.fork (leaf 88521223397517) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4555237)) (leaf 138004616012003)) (.fork (leaf 4235779) (leaf 58384765))) (.fork (.fork (.fork (leaf 55220799) (leaf 53332287348761)) (leaf 4325657)) (.fork (leaf 55401045) (leaf 16476112489837125755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 39058595863)) (leaf 54430456635395)) (.fork (leaf 51407077454) (leaf 4522493))) (.fork (.fork (.fork (leaf 53598585) (leaf 72018481422339)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 123705863954585)) (leaf 72022507970563)) (.fork (leaf 141304358969569) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 119311441666201)) (leaf 35737416605713)) (.fork (leaf 1129071441495703231432567619656) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 35736342749209)) (leaf 138001394393243)) (.fork (leaf 106113677861009) (leaf 53401953))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 643)) (leaf 1129071441495734758279361364040)) (.fork (leaf 55530505150469) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 2163392811492445440261135065858036871672676356)) (leaf 101717107974313)) (.fork (leaf 29138736029701) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 4424097) (leaf 109410601984131)) (leaf 57731139264581)) (.fork (leaf 139100905971885) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 101717107974297)) (leaf 57645927)) (.fork (leaf 56548065) (leaf 4456919))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 56875785)) (leaf 139105067163771)) (.fork (leaf 105015642808479) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 118209782145159)) (leaf 16480616639220310139)) (.fork (leaf 99516339658901) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 633)) (leaf 110510650499207)) (.fork (leaf 455456154355) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 85222151577731)) (leaf 105015105675311)) (.fork (leaf 4522423) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 140204310323383)) (leaf 53582199)) (.fork (leaf 64327403610181) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53328528744465)) (leaf 4407799)) (.fork (leaf 4588017) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 980510172086854270676569718796)) (leaf 136905641074869)) (.fork (leaf 122606352326811) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 47830836387863)) (leaf 4440531)) (.fork (leaf 62125695672361) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4440501)) (leaf 132506789159081)) (.fork (leaf 4211023) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 14844950634499)) (leaf 110512261111943)) (.fork (leaf 138001260109979) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4260113)) (leaf 56351433)) (.fork (leaf 54532587) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 85216110796819)) (leaf 4555181)) (.fork (leaf 464852542219) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 53332555702301)) (leaf 54680061)) (.fork (leaf 4432411) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 140204578889967)) (leaf 861672762837928402911926845468)) (.fork (leaf 4588027) (leaf 886434585716887172541300916262))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 55089711)) (leaf 742796666782183246296282071052)) (.fork (leaf 58186665) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 70927023743041)) (leaf 4506061)) (.fork (leaf 16480603444543774819) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4522401) (leaf 4571571)) (leaf 4456953)) (.fork (leaf 141303956250817) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1257824460501553204927940493436)) (leaf 53332555767885)) (.fork (leaf 4522451) (leaf 16084264681195659291))) (.fork (.fork (.fork (leaf 4407775) (leaf 137997098901595)) (leaf 4522389)) (.fork (leaf 139105067245805) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 688339999733990172990103502854)) (leaf 35736342749201)) (.fork (leaf 141304358985951) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4588005) (leaf 4366867)) (leaf 25839664226311)) (.fork (leaf 48856629288) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 767577834835439091427274276902)) (leaf 445254361817)) (.fork (leaf 641) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 458677773053)) (leaf 43488321625)) (.fork (leaf 434515632827) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4506059)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4571573) (leaf 43085619283))) (.fork (.fork (.fork (leaf 470893077275) (leaf 65427854876743)) (leaf 96218475782191)) (.fork (leaf 655) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 61029808201775)) (leaf 47833655336967)) (.fork (leaf 128107132035271) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4309321)) (leaf 4243821)) (.fork (leaf 56531679) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 131403384938543)) (leaf 53331750412361)) (.fork (leaf 4530727) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4456857) (leaf 4440525)) (leaf 125909315919971)) (.fork (leaf 4276533) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 1242968575382764907675556167798)) (leaf 53942691)) (.fork (leaf 123709085556881) (leaf 58384657))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 4489665)) (leaf 1247920940039705221737177612408)) (.fork (leaf 4407759) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 441898509007)) (leaf 132507192058031)) (.fork (leaf 58384665) (leaf 681))) (.fork (.fork (.fork (leaf 42817151055) (leaf 137996964618331)) (leaf 61029942616163)) (.fork (leaf 58399683) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 970595771292620742025836265480)) (leaf 4260161)) (.fork (leaf 911196409186092210184164016208) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4538779) (leaf 4292941)) (leaf 57269049)) (.fork (leaf 4342093) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 40266702889)) (leaf 128106595147973)) (.fork (leaf 55528894341157) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 57285435) (leaf 135804250415303)) (leaf 470758843163)) (.fork (leaf 130) (leaf 137997233119339)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 16084304263614980227)) (leaf 70927023743073)) (.fork (leaf 4432411) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 473711993635)) (leaf 38655893521)) (.fork (leaf 4538839) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 451026428647)) (leaf 134705812644067)) (.fork (leaf 461496689413) (leaf 4440451))) (.fork (.fork (.fork (leaf 4260137) (leaf 88521357615247)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 72019286745091)) (leaf 4456879)) (.fork (leaf 44535523123217) (leaf 4456913))) (.fork (.fork (.fork (leaf 49796268086) (leaf 732911281978543932467369508872)) (leaf 62128917192781)) (.fork (leaf 4227373) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 56154801)) (leaf 1084509830362490931464203714614)) (.fork (leaf 54909465) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 140203907735783)) (leaf 58384669)) (.fork (leaf 136905372803273) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 136904835915945)) (leaf 56892171)) (.fork (leaf 95117218521101) (leaf 55417431))) (.fork (.fork (leaf 4424177) (leaf 117110136316053)) (.fork (leaf 457066963705) (leaf 54368727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 478275953455)) (leaf 53778831)) (.fork (leaf 703197093815532109814848192524) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 139104664461493)) (leaf 55056939)) (.fork (leaf 1228113899115946189564484649072) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 76424849481731)) (leaf 4530727)) (.fork (leaf 140204578660475) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 43756789853) (leaf 125909316690019)) (leaf 56630151028807)) (.fork (leaf 473846227747) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 139105067032699)) (leaf 965653078595662189055595044870)) (.fork (leaf 58203051) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 51809779796) (leaf 812149115899509319876720754696)) (leaf 57731273269289)) (.fork (leaf 30238247673863) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42334217674757)) (leaf 140200686117039)) (.fork (leaf 127007083520135) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 40132468775) (leaf 16079760531812474907)) (leaf 55827081)) (.fork (leaf 4522421) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4473305)) (leaf 132505178546321)) (.fork (leaf 453979579121) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4506097) (leaf 48934106112023)) (leaf 911196409186092209084383756336)) (.fork (leaf 458543538941) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 107212249784323)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4407767) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 1129071441495734758279226654792)) (leaf 4260225)) (.fork (leaf 132507057627309) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57072417)) (leaf 443509318355)) (.fork (leaf 575) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4309357) (leaf 4456841)) (leaf 139104127393965)) (.fork (leaf 4325725) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4538831)) (leaf 67624193450011)) (.fork (leaf 129207986053219) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 4440533) (leaf 112705378295877)) (leaf 1148880900271092483463989821520)) (.fork (leaf 5014110) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 67623924949019)) (leaf 4497955)) (.fork (leaf 792339658304644129070137147440) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 455724622579) (leaf 133606435217507)) (leaf 1153833264669796396540917596242)) (.fork (leaf 62127843385361) (leaf 124801751228515)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1084509830141125496230477217846)) (leaf 120407194820635)) (.fork (leaf 1079557465668652625655670014100) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571523) (leaf 437468783299)) (leaf 35736342700049)) (.fork (leaf 35737953558581) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 134702859460661)) (leaf 70926620958785)) (.fork (leaf 4571529) (leaf 4440517))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58039191)) (leaf 4456945)) (.fork (leaf 4424105) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 141304224686305)) (leaf 105015105904687)) (.fork (leaf 57613155) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 30239724199943)) (leaf 472369652513)) (.fork (leaf 141304358772929) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 55531042054213)) (leaf 57731273482279)) (.fork (leaf 16516610251866202171) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4563499) (leaf 121510330736797)) (leaf 136901614280857)) (.fork (leaf 473577759523) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 46574649350)) (leaf 53330676293649)) (.fork (leaf 443643552467) (leaf 4424081))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 70922862534689)) (leaf 5218911)) (.fork (leaf 103915460059181) (leaf 4391285))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 57730333745221)) (leaf 4587989)) (.fork (leaf 48051224604) (leaf 133))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4465183)) (leaf 4301323)) (.fork (leaf 70926889525345) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 4342041)) (leaf 4596271)) (.fork (leaf 4391271) (leaf 4440549))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4555257)) (leaf 125907840344261)) (.fork (leaf 141304358985975) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 132506789388489)) (leaf 138005018599603)) (.fork (leaf 130307497500845) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4538837) (leaf 4563499)) (leaf 58384743)) (.fork (leaf 4260169) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53286355050)) (leaf 955748349207967563039883952259)) (.fork (leaf 50601672770) (leaf 88520954929289))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1158785629363652716749034913876)) (leaf 41877512257)) (.fork (leaf 66527500755017) (leaf 138001528610971))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 65427989127267)) (leaf 57088803)) (.fork (leaf 132506789404841) (leaf 58384695))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 443777786579)) (leaf 31339772813337)) (.fork (leaf 133605897822307) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 92919001325703)) (leaf 931005867666333555936184696888)) (.fork (leaf 128106594902153) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 657)) (leaf 440690401997)) (.fork (leaf 114912724033613) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 88521223397525)) (leaf 98)) (.fork (leaf 53205321) (leaf 53746059))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 134705544192197)) (leaf 70926889394241)) (.fork (leaf 112711552868493) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 1218209169838954549289179250796)) (leaf 629)) (.fork (leaf 15940171481205268579) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 122) (leaf 87421711769627)) (leaf 812149115899509319876720771140)) (.fork (leaf 80814775779332) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1163730740281207899548793618518)) (leaf 58006419)) (.fork (leaf 140203907735727) (leaf 56498907))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 123705863938201)) (leaf 792339655980340863884071403552)) (.fork (leaf 121506572230797) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 58219437)) (leaf 134705544077493)) (.fork (leaf 58384693) (leaf 138004481400955))) (.fork (.fork (.fork (leaf 55614063) (leaf 4407779)) (leaf 172)) (.fork (leaf 135805189939383) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1030033819615609698665949691936)) (leaf 464718308107)) (.fork (leaf 1252872095844639916863203786938) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1049843277800703140339202981928)) (leaf 4571537)) (.fork (leaf 140204578824383) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1138976170440675999679115264076)) (leaf 114912724066449)) (.fork (leaf 57105189) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 48453926946) (leaf 57432909)) (leaf 1064700371882249584611865968782)) (.fork (leaf 57449295) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 109411541508227)) (leaf 56171187)) (.fork (leaf 827006209980988204657079271438) (leaf 4522461))) (.fork (.fork (.fork (leaf 4407727) (leaf 118211393151111)) (leaf 136903762026697)) (.fork (leaf 140204713140347) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 461630923525)) (leaf 136905372803301)) (.fork (leaf 120406926319643) (leaf 4342033))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 585)) (leaf 114912858317003)) (.fork (leaf 68726792233005) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4473337)) (leaf 55253571)) (.fork (leaf 106115691372719) (leaf 56711925))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 141304358904033)) (leaf 473980461859)) (.fork (leaf 83022322917507) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4358445)) (leaf 4358529)) (.fork (leaf 124805644050563) (leaf 4522489))) (.fork (.fork (.fork (leaf 4506083) (leaf 127005338427527)) (leaf 476799378221)) (.fork (leaf 4210967) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 35738356146207)) (leaf 35737953542169)) (.fork (leaf 1247920940039705221736103870584) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 464584073995)) (leaf 4407803)) (.fork (leaf 665) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4571575)) (leaf 1109271653573455062324326301760)) (.fork (leaf 631) (leaf 84122371432583))) (.fork (.fork (leaf 57465681) (leaf 4424117)) (.fork (leaf 645) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x281c5058a0d0dc12ffe5e489c115762acc123817d0d022f4a5fecbf90d3608bc4b48553132d2fee5f6833101621ce434d85530bca265c584822f17f324e45fc89fb13fa22dc24c807b08912fe65e3886101ce1dcc03d88b7140612625fbcbc91382091c0be868117b12fd613b8afd0bc92fce3178bed83ea2fc63f5822f12722fbc5f889fd14062fb25f8cbf105321c043f58301045e260c03d8ad109312fc6073844910c22f1c4fd88b715922b2c24c89830c0a0c043804bef93fe28145f6c9b5178e22dc5f5c77310c12fa6160838708252f9e10b876697cb280450386e1033d2f8e1648bad05f12f865008a07136a2f1c45b805510c21dcc5efc3cb09312f6e49a8bda97bb18045edc71907cd2f665ce8ba517af0fe4556872c97ab2abc55b8bd387f22e6c3964bd197a22d7c5ce888f15620fe25e8c2c915022abc4478b9f07f12f3e53e82c916be29ec4474bcd92ae2f2e4778bc993820c6a5e3c6770ad92f1618f8510978723cc2884bc1849614425dfc7270a212ef61fb851097770e2c2884bb9806a14425dbc6530a212ed610f85109767144437781ae976314441dc81ae975f144403281ae975b144449281ae975714442f881ae9753144414381ae974f14443af81ae974b144421881ae9747144406b81ae9743144442381ae973f144428981ae973b14440d981ae973714441af81ae97331444207875c972f144405a875c972b14444b6875c97271444319875c9723159c2f74b8f841e17ba5c6c6d90bdd2e2e1d385ee9713012c2f74b87935a17ba5c2c75d0cd614425c1c75d062214425c0c75d0fe614425bfc75d098614425bec8910eb92dee0f6875c96f300ec3ae4b778fc21d725bac92f0eb92dce2fc875c96e30a443ae4b6f8ed21d725b6c43b0eb92dae06f875c96d31ad43ae4b678eba0d3c2174b658eba20e42174b638eba14142174b618eba068c2174b5f8eba245c2174b5d8eba09e42174b5b8eba032c2174b598eba261c2174b578eba191c2174b558eba0b9c2174b538eba1f342174b518a22072406a4b4f8a220db406a4b4d8a22004c06a4b4b8a22278406a4b498eba1d8c1ad4b478eba10d41ad4b458eba03641ad4b438eba21341ad4b41929217ba59fc0d50c32144259ec0d50566144259dc0d50f1e144259cc0d508c6144259bc3890bdd2cd62f7803305092cce2f782f105092cc62f786ed05092cbe2f783b705092cb61ad809b0eb92cae1ad89550eb92ca61ad861f0eb92c9e1ad82bf0eb92c961e980d4964701f406a4b219276035258fc60901a92c761b780d49637005c06a4b198d56035258bc34301a92c5641780d49627107406a4b1181aa25f44224b0f81aa0b7c4224b0d81aa125c4224b0b81aa04cc4224b0981aa22c44224b0781aa15a44224b0581aa08444224b0381aa1b6c4224b0181aa0ea44224aff81aa01344224afd81aa26bc4224afb81aa1dac1ad4af981aa10f41ad4af781aa03841ad4af581aa214c1ad4af38d3217ba578c32f0bdd2bbe40c85ee95db0d6c27480d495d70d6c0c680d495d30d6c48180d495cf0d6c2e680d495cb217c1ad4ae393c60d6a570c6a906b52b7e19f835a95bb20a41ad4adb86b604c40004ad986b6229c0004ad786b615840004ad586b608140004ad386b61b440004ad186b60e840004acf86b6011c0004acd86b626940004acb86b6199c0004ac986b60c340004ac7835e1af42884ac5835e20f42884ac3835e14242884ac1835e069c2884abf835e246c2884abd835e17a42884abb835e09f42884ab9835e1d6c2884ab7835e10a42884ab5835e033c2884ab3835e262c2884ab1835e19342884aaf835e0bb42884aad835e1f542884aab835e23542174aa987be0a12553c08905092a9630a828495470ab41424aa18f160a1254fc42f08ba06ba54ec42f01f206ba54dc42f0a6206ba54cc92b085d2a5e3b2842e952b10dc2174a9381b610ba548c84f085d2a3e28d842e951b14042174a8b833a10ba544c5e3085d2a1e3a9842e950b10bc45a875c950710bc2b5875c950310bc33a875c94ff10bc3fc875c94fb10bc264875c94f710bc0b9875c94f310bc38b875c94ef10bc1f2875c94eb06bc096884494e706bc2ae884494e306bc100884494df10bc211800094db27441424a6b908a0cb40d74a69908a205c0d74a67908a139c0d74a65908a06240d74a6382c60a12530c8d90509297e2d1828494bb08cc1424a5b8e160a1252cc3d90509295e4a0828494ab18441424a53854a0a12528c7830509293e14280670bdd29362f9828494970a1414485ee94930a1428a85ee948f0a140da85ee948b10241424a438e9a2112520c84507ba035251fc845010e035251ec8451286035251dc8450552035251cc8450f12035251bc84508b2035251ac84501ea0352519c84510e60352518c84503ae0352517c8450d0e0352516c84509ba0352515c84511660002514c28505f617ba513c14f050928964638284944708a41424a218dfa0a1250fc3c50509287600085fd1089286e0ae8000943316740004a178e0e000250ac0190001284e000847106b52846000888706b5283e000854106b52836000803106b5282e000865106b5282600087d906b5281e00084a306b5281600088bb06b5280e000857d06b52806000821d06b527fe00083b506b527f6000806306b527ee000892306b5) (ReplayFast.packedGroup 6 0x2b145aa888f0b72016c09c84250a0e215437d8a0116b20a3c2a480a9102221ec38a89b10f8e244c0e6807f008a0b5c19b8885156a328c1fc872516da2f6c64f8c79187631b455e8a6914ca28ec6138d2d158a2d544478ac116ae0b2455a8ca307f22f2416083870826156c2cd844f068a2db45ed8c9f18f230ec2dc805b0272109428388550df628045ac828f0a9202a4408887b0e2a26c46368a6914ca309c4bf8ce1083e13ec2c683ab10ce10fc46f870506a2051c3668757184625c43e789db076611bc31084cb0b7e029426a82ef186e31346954d2d85f22ea43968cdf100e16fc177846f0f3a276c05289710d9a1c1443384fb0c7e0eac2d988df08be051c3488c230e6230dc08b8c4d0b1a10fc1a887570f9e0ecc2658d2b8a1a0d2a5fec43f0d7206ea5fdcbfb04ee2bf457f8b010bca2ff44c14bfb97da2fec34d8983160e1792694c0430f51349e6618177020e1ea41118b870bc2010a570c50d15c20a02692cc27197201b460c8c23028d348e1a585bd0a19345e1a588cf0b7a345a690cbd11305345657881a504c6127c68a4d1199163444528834a9a3f31b45c78af1166d347656484989a37154c39c82769a331e4c11685bd15e231b4192864b1a0606aa68bcc6d108206ac648801f1a2b1d54689806e99e733cc4fc4d13983a28946138503183134466138c391916320c1a581bb120a15d2687cc6d1972140c038806f003e203c1a58a5d0f5134365128c270b261bfc03787550a06307460c4d0386ba340c0d24d0b9a0222825f7cc9110812f7e5048bdf17dd34262de88409a0f192c0d24d05959e2b545fc4d03921e0702680c35513f133fe3d0896a99fb0dcc1f54cfb921e0d8267cc96b0f4227c267bc4f70a3d33d63d081e699e70d540064cf193f233be1aa89ea99db25a42a94bd1932e08ba60acacd15a62fe25f1cbe3182a1d74105842e982b30542888493035d30562178617035d2f8e5f18c15085e0abc0d74c158a221f0c0d74be38eba15942174c1198222f8c675841303fe304460a8cdf14f6223c5aa8b6117620be45598ce5180a13ec31f83ab0b66117c3488731022e29fc1474be397c62d7c5d882c9157e0be25f1c88f15022b0c5f14c058b36301260acc15174e2ec43968abb05f130564478ab915861cb45d482f899d733ac350846f15022ae460a82c1070e2f4416485bf174a339a675c88f16be2e7c5d38ceb19be1cb45568ab719d133ae350846f048e16fc160838717a133a61fc82c917920b041c34ce799be1cb2608cc1114f6223a608c15b16aa2d8453f828f022e1cc4348845f0b660eac20f8c110689339612382c1070e104c1cf855b12e2223c4ed8b9f19c711bc2df83f899c307bc054881110f61c544d8897f09f6166c607844f068a107c1d585b308be1a44398811714fe0a3a66fc9c10d012f265e4817c97972f2c04e4bf390362fca5f6c0b117d92fc644e8bf099bb19dc4714cdb8126253266cc61b0569335e3c8846499ab03f443e4cd386fe009a668c9cf0d29333e1958814999b13940c34ccb9202172a664c2550e69331e1ff80ac998b258c3154cc385961ec2660c47d023532fe1ca803e997b264c32e4cbb85fe1f9265cc4af02a132de464858e996b0f2403a4cb381ca216a658c521038d32be1b4800e995b277c3524cab8676208a654c90d0bb5329e133874697b713bc5ed4ca583262f6a651c90717b532862e98bda993f09845ed4c9d8e7e2f6a64dc6770b0932665ed83e30bdd325e5ed80910bdd2d065a08bda992b14dc5ed4c9383ba2f6a648c37d17b5323e0128bda991b27345ed4c8b8d262f6a644c32917b5321e4098bda990b138c5ed4c8383062f6a640c29717b52f765ed876d17b931fe5ed844117b931f65ed80e317b931ee5ed885717b931e65ed81c517b931de5ed836517b931d65ed89dd17b931ce5ed86a317b931c65ed833917b931be5ed84f117b931b65ed87230bdd31ae5ed83f10bdd31a633b807298cf24c45ed4c658bf62f6a631c29317b5318633b89d298bf19dc44d4c5d8cee154262dc677091e0d6a62cc6c917b9315e4cc8bdc98ab0c145ee4c5397ba00a41424a6d94da2f72628cbdd0d2e0a12627c96517b931363168bdc98970b345ee4c498f662f72623c47f17b9311608e8bdc988722645ee4c418a9e2f7261fc1f317b930f61cb8bdc98772f6c3538bdc98732f6c19e8bdc986f20945ee4c3597ba13d45ed4c3397ba1d245ed4c3197b610545ee4c2f97ba02fc5ed4c2d97ba25d45ed4c2b97ba26845ed4c2997ba096c1424c2797ba1cec1424a45948a2f72612cbdd04ea2f6a611c42117b930864c08bdc983f19045ee4c1d85c62f7260dc7c917b9306633b81ce982f18a427085350e2a08ec43d8147102222941fd806e97ff1eac53f828e982b2f244e082470d0205f45588ab917a52f365e68bc9138200bc29f82c10592091c0be868117a9304e5b08c130c7e13ec6078b650ab6104c60a8bc913822f345b28b59048e05f45ff868105f22f5420f82c9068a14fc132812b02b6304260ac2c1070e29f41644c1394f6223a608c60b1805303e5ac859b1809303612a8735168a2d244374c0b979227040be82c1070e104c2ad8c0709f61f1c4bf891305f230245d486cd0e5a25c434089db0b7e11ba604cb5b0e0a03ac6014c078b362d6c602c77b180729dc1c84c019402)) (q (ReplayFast.packedGroup 6 0x351e5a58b5117622b144478abd156a28ec5608bad059234bc1d588df17420fe45d4872d19be16fc23789db12e21b3438288670e2a26c43e388311226073403f804501720b5c19b879d110a1c9440380eb00c20504250898d01a635046a28843136a309c5358a650c861e4c6a389b5184e2d445a58a6b14ca2e3c5788cf9144a34345268aa50f52192c68389f112ee25ac69287b499f32bc45c789b516a22d2c3c98cf9136a309c2c9822d00de0d2c2768d4899f333e43d489a91a5225ac39e8977121e27c43588473034a330c175849f007201bc4c88d3119b61e1c3b38b411a22347c26b84fe9a532bc45c7855503ee330c175849f0cf232e4036803900de088c0a389910b0e14b42d74d478dea28945268a4f154a1ea46a386c1000625dc13586570dee1afc69484270eb201bc01c8d130a061d541318caf0ece31b45418a6714ca34542b78cdb08ae30e405284df193e0344038812f193534a64fc841711421ea45338a65195e34a40378d130eaa098c2ea87671a2a00e42b78cdb08ae311418380a503b60d2a6a3cc6d14ce29946a3806f101e32bc6aa89b5184e34441318d230eaa32cc2768c4b0ae935563b3856f187231146914d539952330c0b7823d0f5a12dc11187fd0071354627b81b09a9f309c6598c45152b26ec54a85749a9b17840814d0f996613b462285749493287c6548cc302de08f43d682230ffa133401c806f11a60d343aa814717b631942534d4b984a308c0a38bdb094d31ee3d082dc9a5327e420b88a10d8225dc37b87a918da2a0c4078d29060e1dfc4358cdb18f601c449481471a2a344418580a518ae0d5c16d87bf14022d6414785b900b604e4212850710aa1bec2a48ac116ae0b245628b55111e1c544d887c71226073403f804505ae0cdc442872516b6067c55e8a6914ca28ec5188a2f184e1cb466f88070b7e0bbc1ac846f0f3a276c05289710d9a1c1443384fb0c7e25fc1d582f90b66237c5828b0d161e2c4422f814704ee179462d869118461cc41288c37022e31246268c4f188616344628767087e0d4435c875703761f3c1d981750996253c1a5802b0e722fc43aa88cf0cb608fc5a0800304d61fd44fc841713d60d5c16d84d301562d5c5a987af09fe15346388cdb19ae05e40468ccb1346017c1c7806e9a2b299c53283b10ecd351e4da8c271a261d5468b8cb309da352267ccaf116a22d2c67c4d498a8e1b9a6a2c42d0282018452a86431a8a26d46868d49136a34345c78af11a8e1d9c68a89b51a26098c3aa4d1580de127c2fb87b512d625dc4f887931a2935265298a511a921d9c1a58d110b7a17b436089f912ee105c37b88a11a96295c3d48b871a9229245238c6d1506109c69485e10efe06541118c7b0072343c038853b12520f4424581469a9701bc68982630ea9351637a8a5714a235126a4ca5714a21ea4192834a9a8f298452c8d458f5234641a54d43997a140c2c387129a8329dc1c84d3f86aa228269ec487024d341e5788d0699f3192c2aa8cf9034934ee63581aa9a732af451d8795129e16e402d8139084a141c42a86fb0a9202a4408887b0e2a26c4605819e982328ec5198d3719c20be460881ef0152204443d871513621f1c4898ac5147634dc67082f91762223c5608bad05922ad45d083f9157a2ea43968cdf0b7e11bc4ed89710d9a1c140758c03158a2b0455e8ab5147628dc5178b5516ae2d6444782c91a5e0eac2d9845f0d221cc408b828f17c223441cc81230b9e09dc58282f919c2156c6728d390825304658789829a6f34dc20981ff0ab6304269bcac1157a2ad4350846f1a6e2b1455e8ab51a72339269bc2c9173a2e9469b4d3999be0e1c39682c117362f241fc4d3787f21cb466f85be9a6b215428384250272016c2dc82b717f728cc5188a2f17f534ce56383bc9a5f18fc27d88670e0a1b344b889db08de34bc3968cdf19ca16fc2cd83f9089e2e841a2841f05f134c64328a49053534be5cd8ba907f20be45e4841f05820d141c3844f0826156c2cd4d2b98da2d6c5ac83490d620b6c4bb87bf0a86316c5738aeb166d31ee2dc805b0272109428388550df628045ac828f0a9202a4408887b15822d5c1648ac516aa223c6368b53156a29a45328a3b187631ec6398c79193e328c5ed8b6d07f234b41ab82db0156134c6958cd71a5e2f2416083870826156c2cd844f068a1c544d88c2717522ef417c897f19c2107c27d858d118a0eac433843f11be1c141a881470d9a1d5c61189710f9e276c1d9846f0c4216fc05284d505de132c61b8c49189a1d9c1a5850d19e213fa697c8eb02f232d405387ae9a572b145aa888f15822d5c1648ab519460fe45e482c1070e104c2ad859b089e0d145ed8c9f18f231cc61d850710aa1bec5008b59051e1524054881110f61c544d88abd14d2299451d8c271a562b045ab82c9158a2d54447850710aa1bec5008b59051e1524054881110f61c544d887c71226073403f804505ae0cdc4428ab519460fe43928bdb193e31e46398c3b14d229946138cdf100e16fc177846f0f3a276c05289710d9a1c1443384fb0c7e0eac2d988df08be051c3488c230e6230dc08b8c430b1a11ec5fe4d2b8e5a2ea417c897f19c2107c27d858d0756219c21f88df0e0a1ae40a386cd184625c44ed846f0c4216fc05284d505de30dc621847b037534b65608b570592) (q (ReplayFast.packedGroup 6 0x377e2a482269bbb15cc4dc871a949329242dc4ddb997a269c57185629acf0fe439688071acd2fd619889690e721a6c5fa4a959966291454a4bf389d62fcc5f68bf49bb332cc52281eb189a08626ebcc6d0bee01c25e9cacf1a6a067a604cadb18023024147891307260b84314866f09c2023c29a4bc9957a2ad41238bc919be2f4a605cb63158a223c5b38ac105922af455a8a3b18160fe45cd8ba105f21cb44bf8cdf09f633946034dd580be30cc3ff4dd3995204643ba87f69ba310ac63c891c9b9332dc6288dc89b9f1c7c2264dcd8f4a17d40884dcb99aa2e2c1378083133937264318c470add371e6548a550a9605ba6bdc4a11af5371646287669b87091c3104dc18302201448f4dbf96862d141044dbd85b627bc5b44dbb82ea253a6a4ccb716820e1427f4bff86aa20fa5fbc2f917ee084c0b682b10046171c44a8bff0e62304c6a44be997362e945d383f917d20b226acca0113fa35626dcc3ad0e060b9269fcd3f107d36de65b8b41098e020c13784ff133a36d669e80069ab7119c5f985e49af329dc6bc4bad9a5e2ab46724bb19762223c5d6855b1ab6104a68fc4251a3e0d2a6d9c3730155356e5d48d5b155a2abc6d8c72d0592337c6a7c387048e0b026adcd5b1a9d362653b859b0ef636241c84bd788de0fcc2df880717ad2ebe65f820c9b0b29f453b8d849b4f2eac6d38bae9b5f1c5407d4dad83de23141138d350a922b3c1474dab99b610043874da990ce13ea6d3c2c10e5a337c1234d95974636545d74da597022e142cf4d938bc20c546c94d8f97161ea268ac05d1a2934be5ec8413073e156c4b88d2f111e363c1644c0396b633ac6014da3998e27d26d0c9db0171367e27b81b89b272d0c5a28b471b16364c2344d1598d617842998d150085367660784fa9b37335c3904d998b661e341114d239a46223a6cbc0a507f22f243104d9587f22f241604d9399fa18c26c8cc0709f5363e4ed8ba71b1b11bc396880707e52f6626a824705821a841c3846f05920fcc2df880717b135e62278ceb0b360e445aa8b571af1362e2428b3502492f365e685d697ef2fdc1394ceb99d6182a68acd0b050135d6672859b089e293c12382c109f61ab46028d7500722d5c4b882c913b60e1c23787430b7e1ea41fc87d3064a235c64c8445194634526b1c4d51ac535c66b888849b1335d45ab8d8792e2276c1644d7590ce30143828b551ae936165ac8b6116ca0e4444782c901d6276c38289710d99360e1478d818a921bea5d9cb93172e0bd25d7cbaf176635e26bfc3550a8935f624380029af72a6c54f8a4c9af30b2444783871a4535de366846f13b625c26bac6cd111d35ce40883fa9ae31cb440387249adf030c6b6c13706b92bee6628afa9ad7110c2db81f09ad30d5431e4d5b956e2a045d08ba917620fe43968d5b111d359e3928971110a20825eac4d507e616fc4038bd49acb11bc6b1c3f30b7e201c5e94d59997e1b5a63dc92918f531865738c6099cb33941648b9d1ab234ba5e7cce505922f3c5ce8d598ab635641fc4d618e861ea26afc2b70d35353e5d68d4f059131ee6368bdb101e31ea693c6911a4d357613589789ab7337c2ad8d598b7e104c23786a09aaf1b343824d238826156a6aacc9911153456445830708ea1e842ab4bef98d62fba689c373054d347e09c805b11c934464bf89b097ef27a414f8ceb82b633ac1328bcd805e2f345fb82c09a531a443984d498d220eac686c5b308bd353660288310071349e128806e97970e1c5e580a49aa7243c3dc4d2d89ee19b268bc98f17ba19526a5c7570f9d2926212813900b534961b9815e9a9f2e845d883f917d3223c5e48be90ab52bee57d8b49169e2e5c0db4cf981d6244a6a3c71b019a15cc4dc4d458ef613ea675c1ff025633ac2094c7b80e2269c63d86f69a8333542264d39936a22da697cb5f17c6223a588c87b1021304651885e51822163421f83510eae1f3c1d98175158a2b0455e8ab514d6299451d8a37145e2c145888b4b169a2d3c5a88ba117522eb45d8827709320fe439682c9111e2fb42e7860519be34bc34d81230b7e0eac1cc846f0b6623444ed845f17c225c434886cd0e0a219c69c8adb1a0a08bc4cb85530e7200ac4a7819e9a730a3c69c802b0e72154c5f88997045e16545fc8acd136a309c0cf82b70b72132c02d8139084a141c35c88550df623142a480a904a220444e5887b0f1a1c5446f89b10f8e244c41881cd01d601fc02282d701720cdc442879d0e4a201c03086eb028212844c688431a822a0c6368d451a8e287c5268a4f19f212844da8c2714ca29ac50f8a4d0dd601846578d4f149e26d450f8ca91a4a1fdc11e8ca7198614a447e8485044618c416d83eb02061e5c2f081130f520c5c0374d4f8dea32bc50f8ca9184e08f44748341007230644848c1d0ea933e63b38cf91a9e0d2c52489b50ece353c294829d136a287c6548c271a4a08f460c85971a961d5423b8d511a2d29262de8d25149225dc3608d2d1aa612140598417044a01c46698325003e27243d4806f014a26a418b80f31a61292650f8d25184e25ac0f384851a96292460c4cf98ece26d450f8ca9184e299c53286f5154a1ea46878cf906960c944da8a1f195212dc2cb80390eaa345c1ab89f905b6105c1f588a11a4e05bc65387ad04461ba46a64cf98ade08f461883411831) (ReplayFast.packedGroup 6 0x396666a839c9caf334402c4e55998211a2729ccc10f2d3946656895c9c9f332c1344e4d995e1a7a725ca4f115d392665487f69993332400d4cb5996a225a723ccb50a99391666c84ce95572aac0fc4e43998e129a720ccc70fb538fe66381449c7b32b40464e3b999221ba71cccc906e938de66480f09c6b33240e94e33997a0e8a718ccbd041138be65e80489c5b32f42b14a0f941e111a715ca850de538a659680ba9c4f32d40a94e2599b217aa711ccd901a1388665789d89c3f32bc40f4e1d995e0cd270dccad0221386666881de9c2f32f40454e15997a0f82709ccbd128d384665e82389c1f30ec40e4e0d99aa03a2705ccd50a4d382666185e69c0f32a411e4e05997a16ba701ccbd0e252f3e66a877698232a0c41a4c0999522382605cca9098937ae65485b49b5b32a40b74d89998217426b1ccc104bd34be54d87109aef31b40384bfb997a1b4a5f3ccd500852ace65481a49b2b2d2c66688cc98a72d3466787369bef296c54a4a6d94da37da6dfccbd1b7d2fbe6598bee9767331c5d94d17998e345a6e8ccd91ba131a657a8c689833309c60c4d3398a634ca6eaccd91ba9379e6568de69a6333546984dd994a213b46ec4da79b4e36525f0cbe1075d2aee55d8ab30a220e9406a4ab3956606bc11b8510956721144e380d495772aec55988450d160352559c1af0b5a144255dc5110daa0352587ccbd09a226440454d7999aa0c1a670c14711be21ea5facbdf0aa62b6c5fa82b7033d34de65a87ae97e732d423d4d0998d632cc1168d0899df33bc41f4d1d86aa1cca69cc87f14a63722501c4a910f61b7438a4bd58c0a0a642248bd5140627f469c4bd59a3a2f526ddc7570f9e0ecc6dd4ddd9bba067c0e18919019a15cc4dc871b08ce2fca69acd351a6e33825e4cd3517920b046bc8345083d34d669a8b0f14760be2601cb0f1a6b34d404a861d02ea0ecc3e7875706a210fc2c68c03033d2fae3378bf7811e2b0e29a8c0f89c2282e3148d819b020f0c6ee8a0a9a6b1fec372864904f627cc14a814d1a6a303c5618bf69a6b303c53d8bb09417067c6c083c303862464066857313721c6c2338bf29b0300f437d83931b012f965f286fb0a922b64505828e97cb2f945658d3497cb2b5c0cf4d819b022f9450089b51a6936065e9828e97b31a845ec846e97e728c45178bf297a32f446c08bea97a32b545e8828e97d72fac5648d3497d72b4c0cf4bc797d62f1a508ca0d0246101c19882b717c928365068a0b9402281c50583ae97a328045038054957f2afc5e88a1113fa337a55fca0917c2260a66fc9b517f12f4e56d8bd297c32f8466f80d511b60d6a66fccdf108a203406a4cdf800223e41ad4be197c2337c00085c506b5337e422832301a92f8606a816906b537965288cb3148a241461f8574941b282c5068de517c12f965058a0d17c9361666c827e97bf34141178ad915aa198c4cb88d117be260a6f1cadb17a61bec01e862909c214d4047866f160a28ec17c82e11226378c53d8d8508de337c2df8ab507f1378e55e872c9af329f453d8d78961f2c3c5198de313052b0e5618abf15762acc6024e01958a32a46ff816f047a140c6138e0117ce309c5008a6514d62fec526810109421c6c4dc8573019a24640e183c31aee2fec080871b137215cc066891903862af45608c2714ca29ac52684a11a5e2ad46b1846f1b1213ec50089ff1a6a1bec01e862909c214d46d6898315b22c3c1478deb05f135de0cf8adb1aee302c1478c0913620be438a8c1110f61bec4088bce9823215428384250272016c2dc879513aa2b5c5868a331822260a700ca6514d629341dd88bf058623c43d688ad073635642cc4dff984e26cc4ac86f114ca29ac5264bcf815215226a1ccb511952f9e50089ff17e62b2c5668acf1306067c14784670e3626e42b980cd1232070c1e183930c52138429a8dad811e19bc2818c27140229945338a6b156a2af45608a4d07761bc41108581117e1284161895907ea09244788d2f1ac622b424d830f0b4e03b41b3839b181e11bc60c814d1b1230c4611829509f627cc13d86490dca1fec04a8de305f20b844bf883113621c5411d887b028e20440548dad0ece2f9c25b8cdb0072148c27984b91ab2350c1c789910e1d2fb65f6827697d32ba4575859e980f33642678a910cf5378e5868a31182207842f24c0395b630041478c03022e2acc55d87311bc6301c5f48a7b0e5a337c53e8bce9bc7378c3484ddd959a070c48c8bfb019a37740804dfd96522c9c0ed8c930a1937ee66c8c35186226f26fccaf11716192c0d283071aa607026fbca3d040d369e5588aaf155a369a6e7c9911b9d303e53f8c0e9beb265c2ca4dd79172375c37b87a10bee0b746ed4df392b21bc45264df18aee12726f7c49d0aee1f2a6f2cde511a12fa66038a7b14fa2fa26f6c71510f52f2e5e582c89bd725fc2a489b1162302a438a8b109bd333045a28b47057135de5b38b63156a2af45608ac51ac60b246bb888e9bcf11e461886269b1f1d0c6c74de58732260a607c59b089e0d14063821302da0ac401185c7112a1eac398828f0d22303c6f1c45f09f616cc31f83aa97ab039c2248861116e27ec5e34c0599ca2fa46734c0395b62d6c6008c03051e0d1408b87310d22117c2d983ab0c7e107c27d82f9180a29ec5d84bd997aa2f626f0c7030759)))) (q (q (ReplayFast.packedGroup 6 0x3e5e5948acd12ce1b047978b51059e31727caca2f14622b0451d8f571f262fac5b38d871ed93e4e6768e6514923e4457e8d5e9f233c5c68d4f8f954a3a3a7abcabd156a3d5a7c6cd0d1cd23c147c58f7919c13e2e6868e691e0a00246704f899e16346a5ebcbab17462f5a7c3cc9315c13e165858b031ab63c545168bec9f07324c6844f819cc227547858a2d1e1d3dfe4ff8a051e5326d47944beb98062faa7bec9a90cb22f3a7bdcc5918213de65128c231d0d3dde5198bd497af13545eb4f7594ee33aa7b9ce6514921e5457e8a311e153d765668abf1eba27fc5028f289ee32d6c2cd8f6f94ee36ba7b6ca7b16c62d6c7b5cd5714ee33e2662cc3d1ea60e0409a8eb71c4d2e5e5cb8cc49c771e9c71d4f6996ae2d7c6ab8cf89ecf3c146e7c9a91b9d3d967558bf115fa357a7b1cd611ec3353c568cad119d13d7e6e18d9715a32e6c6734f5d95ae3d727accf591abd37d66fa8ad10c86198c0ab4ad195962b445fc4f5d9a4230527adcc8b1e5d3d6678b8afd1a35337651c8a3517c21b8410a8cdc9eaf13546b24f5596022bfc6908cde99bb26d402a8cdc9b93165c6548a5f1b9236e43fb4dd7971e2a0c6eb4d1999aa345263dca83170e31ea659cca919663462660c055093222dc4c1839919812f1e02a8499116e190c0208bc69ea7314465b83810add373e66a8aa51b9d36de66a8db69c532e6428c890b1c51355656387a108ea3552707cb930f421a747074f5197321e843a28e28982330a40d68c109e9f2b1c1628d549e9b2b1c04f8d549e972b1c3118d549c972dfc3e28e4a9e932e642ec8e289a0732cc6498af118d632a4330849f10f2340c1404dc198d632cc2598dc09a1f291452c8d0e9b372e546cd4f47972a335c0bc4f4599762d140bf4a75948a32cc3734a6f94de32e406e4baf94ea2eba7a1cccd169616427a0ccab1456212a79fccab14561d8279ecc51196e1b8a79dcc51196e015a79ccc51196e0ec279bca45196626ea79aca45196615d2799cc51196e085a798cc51196e15ba5a7cb9519ae23aa662ccc5169e145a5a6ccb7168213fa667cccf169a100a797cc6b1966210269dccb31a752b866598c6b15c13cb66598c6b05012d466598c6b0a19341e6548d06997f2d1c65f8b510e9d3cae5a38cbf16a209b2630ca29090e14e46304f2980aa126445b8663198131a661287a10df231a2793ca290f420e0c6304d59984a162c6344dfd996637f264dccb91686326a54eca9d14ea3562697ca4f0e06059c6974f25949e252c2608d2e9e47293c2c185ab1a5d3c8652787f11a5d2aae61d87b7155535de5418137118635da78fca83090e16246bb4f1d95060d541128d769e372a0c3d086f71aed3c66541814b1aed352e1a58d4b0766132a6afc19f1abe17926adcd5b033d36ee6dd819e9e2f067c15b83309e2b067c23384ea9e2706ec42a883a9e2309dc3aa85cf09052fc613b87550e722fc2787c2770b9e048a6d0c2c91b421ea26a7cd4f0591377e164833705ad36be1c880390ef620c2675c391007233ac3564d459a8a0e4267cccf907212fde17c84a917ee25fc0274d119a220be25f5cbeb05c20be2561cac30476051a607c2231b5e303a6eec28f0ece377c6ee4d29851e34a408b4f0d8bca040434d4f0b80561792784c3f9014a16fc3ce4d719ae20fe26e1cdc301493c1e36e84a89e0b1bd44e580a89417282c19386f49ae701bc6b98d80979b223c3d48bcd0ab5355e6ab888e9e07223c022807e9e0300e422786ac9dff00e44338830949b1c0c2c08a4c98331c0c2288c189dfb1c0c1e04efb8e0626aa77cc7030fa130de2bb836b186d3bde2bb80ed18313bd62bb86689de715dc1264b69826e14745b44b37826e11cc59b4ef1826e27da777c1370b913bb624381bf16d13bae243810d166d316e243874b18b53ba6243882a9dcf121c1844ee5890e1012771c4870815283e1aa8603141d3b861aa80c118b53b7e1aa88269dbb0d540574edb8192261276cc94b117e293276bc94b097d3b564a586449da7252c1744c818a3208ac6404ed18a321e7c59b4b138a3213e45894ecf8a32065c62d4ecd8a321e6a765c51904ad3b2628c88fe976b0dcc2bf8bb49d8f0dcc3a88b129d8b0dcc3b88a0e9d870dcc2694ec186e6062a75fc3730d113af631283329d7718944564eb98c4a0efa75bc62509613ad62c18011186d29b62c188a914d93ace2c1886918313ac62c1892c9d5f1d5412c82d09d5b1d5420384829d571d544b48bf097ab260c321839902ad37d64c186431bea2f52754c7a1117a2ed2753c7a100162da2752c7a112663202751c7a10a862cda750c7a104e22c4a74fc7a10c76316a74ec7a10fcd3a6e3d084329d331e840cc4e978f42195a699c6c31a6538ae17b8e2a9d2b143c7154e9385de30da748c22114993a3e2508a4c9d1b12445364e8b8af629b2744c77d18313a1e0308c189d0b050c5da4e8385e62ed2740c4a5176939fe4288b689cfb17fc6404e7b878e320273cc889166d39de0cd8b129ceb24445894e7380f2283a738c5dd18b539be41089709cdb267c3824e6b839a244a734c8110151399e21f83509ccb21542834e6382020cc2730c40702452f1e25a8bc6998323445e3c3cb178d301655e8ac515822ad46024d15996634526e6ccad1b99364e6608d929cbf33544ce4e5d99aa1b2a72dccd50cc9) (q (ReplayFast.packedGroup 6 0xdec7208c7718363f6c7b58b6519b61e1c1908d851ac222046d84c1b94ce3cf2668ccd103de39a46f68d9d20012f5e7fd8d4e99a32d947ec8adb0b1a399c6dd8b651fb63dac53e8d871b3a38dc6658bdf15b22d2456a8b43180628ec668812904c63fe40778b331a2e11dc5898bd715b6399c6dd8c1b14623c2a668cadb0b1a399c6dd8b651fb63dac53e8d871c6e2f4c5ef8dc519a22c2c5d18bab17ae26347f98ff716ca3f6c7b58a7d1b0e3fcc4c68ff49fef3c2c7fb8d1a99a32b6c7338dbb13aa367471b8bdf19a22c7c0fe8b251fce3faa668cc031b3a28ec6888ded19a23f6c7b58e3719962d1456c8b4915aa2d0c73a8ec71aba078c1c68e4d1a2e0484599852d1a5e38b47188cd3093e109c5058d6114a61e1c5528e0b10863f7a7fdcffb19d1400651d8abb1a213ffe6af8a2d1f213ff66cb8dc31ff72ab46734ff993aa3c447568a2d1e15306e6888ded19962f7c5a48b4716863ab468d80ef127a306c5998d2f1a2e22347718ff91416127c6c54ff9944e25cc7454ff79fee294c79c4ff79fe6263452980ff1e76339c6198c3119c602f47458a4b1a653fd6529887f1e713fce29783211fe3339c6714feb945e3c427f3ca3b1806332c5a48b4301de270c5998bf71a2e3034689838c9c6f2f4c5828e371fce0b547e08c051b3a3fac7348ded147634427f5c1ef0b1a28c45298fe49fcf38dc58b8b1917a63f9c4b78feb15b63fa46dd8afd14623c2a7f5ce611a0a3f046028d9d14fa3dbc7f58a231fe13fae5b28fdb1ed6361c52f8b051fd63f7c375898d1fde23d46f54fe79c6e3f9a716cb45168638cc2408e2c9fe3297c7ef86eb1c0d3fbe5248fe91e623ce461c8c49187a31143c3852f0642352c7af8fef1bda28ec6884fef9fb63dac5b28b47168639a450581ef0b1a2ff47ec8d611716076c0fb8fcf1ada1cf27f5cb651fb63dac6c38a5f147a2fd47f5811910fe359479c82e51bc237aa6b2c4d50a5e0c846b24fed971634627f5c6eb14be04646f54fe99cce34d669a858c9fcf2f4c7e08a531a6a16345188fe49623344458881ee9fcb2b6c7338dbb15fa2f7c7858ead188e299c7ef898d1e61341656c8d05159e3f8e5ea89ff140a28245e34fe194623c2a71bcb1516321d0431a8c051c6d33be64788810c1e36146778fc496b32d647ba4f4f94f62d846918bd90dd63d3c52381191bd536fe6ae8ee5168a2d0c5678dbf18bf38b41678c5e9e9f29ec5b08d2317b21bac6404e379b3a38dc7b74b33958628ec6884c8194aa04646044e3795fa2c0c64b8b0519963f6c7b58bdf15b62d9456c8b49168628c45348ab5157a2b0451d8d351b0e34442c68e671b763c2c75680ef138602045618bf71ebe345c6508c8f08ee043c1c68d7f1de2344c71b82bd110238a46f18c810b422ccc7a74e37991e38dc6c28bc10b42378a7b7c59b1fb62d647b74fdf9fb63dac5b28ac11fbb3d5c6c34fdb94762faa7eccab5157a2b047b04fd78a063a1a7b5ca7b16c22d647b54fd594ee35127e9ce511fa33bcc3e54fcf848a2d427e6cb8f00da3c7a71bcb49168a38da72bc5230ffa395a7e5cb09160e3a7a7e4cc9316a13f1e4eb8e269f8b131c5a64c5b96022bfc62d4f559d5a3d545f84fc391da2d426e7ca571b9d3f0669a8dc49f7f2c345858bb497432e845d18e749f7b388c69f8d789f7717845f34f3f8bc2397a697cd731bda300c6884fb992de228c7d34fad96062c2c7d3cd5f17d93ede7ae8a31145e3d1e78a8d5b15fa2fb26c0c2d91ebd305e60b8d8096ef2ddc09f895b1e8d3e865e88d83146e37747d08f7f17ca34845fc8cdf1eba300c7db8caf147629ac5348a67146228bc6a38a1f184e39945248c511e72263409a82e50f963d5c77c8de11dfa29347d98d111f4e299c79c87cb1de6287c1728de1131a3d5c76d849b026a3eb47244fa79abe2fb47d38ca70f5a1ca47da8d1f1f7237b45058af3192e29ac50f8c2718a229345348c63198a293c77d8ab518d616f464888cf1e5e1b041ab8d7d1d461fd45c284d71a5e36cc6568c0f143e27ec5418a8b1dee30c479f8f130cb6391c7628b9501463a9a697cd2f1d8a38f465d8e2b19960c5c4c88e169f733aac60e8c471832381c5458c369f4f287c7244fb79e2a3edc50f844b10fe046479c8fa705c93ede6ad8afd145e2fb27d5c3571b6634da7b2cf171ec930de7798e1b186e0d4c7d54fb5988a3cd2662ccab0cb633147894ddf9f462fba736ca3b17d62b0455e8ab516aa2e7c5d38cf91ae2377c7364fb3980a166c6d48fb114ee35127d8cac515822d545ab8faf9b0e355a715cded181e044c6b94fad8e5213641f48afd14d6287c6138c51149a378477c8ab5145e351c7328a491e2e381c7ce8d1f0b7a3eb461c8c31187a311c60c8f1317e22a2c18987e3119e34bc5f789e506ae36cc7628e471976335c7154fad95fa3bf45348a2f143e309c4fd8fad0b7a0fa451d8beb158a2b0455a8cad1922233c2568f2f0d820d5c6928db31d8a3cfc78983131a6e391c6d28b9916f6361c75388a31aae2a0c77f867d1a5d3eb65f88c1d1c36306475a835315163eae1bc8a6e9e7f3ae475b8a6914ce28c47138d4300d63cfa7d4cccb1c793e9e6f08e48953f2a6c54f8df29f4b311c70d4fa39d8a0d5a7d0cfa1131a3e527d0ca67195e3ce27cfce490e523e766228f349f37063c79a4f999d46) (ReplayFast.packedGroup 6 0x3f9c6ae89d51fb63dac5ef8adb16ca32346828a2320022c3457e8b231fd23e445248a7d1b0e30147ef86eb0436248471b8bdf20022bf47ef898d180a32346828d5d13aa297c53988e91ede228c7888c4714ce3cc2539ca5f1fbe1bac5118e069c6f2f4c71b85591ede3c444748a731a2237b473481ef0b1a28cc51b8ab5157a3f647038a5b14c6379c6058d4b1ac2285c6458215183a386c6278c411ebe28ac5fe4a438916368a800cb11191a34145118fe71aba2f7c80088e914862c446468d05200223a45118d5d17be30147ef8f6f1de23f7c10d86eb14be3f9c6ae8bdf160a25bc5188f0b1fca3ab42c681ef1cd237b46888a35147239247d28de7142e3612778cd1b1de23c2a521cbd3148623a43a08c051edd290e68d8f0b180a3f7c7b786eb043624247fc8de7148629547245001991a34145118d5d17be40047ef86eb1c323f9c6ae8bdf0c6a28c47858acf1d59386668d8f0b19023412539ca7314e23862800cb1117a632346828a23191a341452f8fdf0dd6381a5e9cbd31b8a07bc73490011bd932366ae89d51cc23c3c57e8a311e152c466028d9c97af36642358d2699df09bc72c4a2b8616076c678cb4d19e23f3a5dcce5f17723aa250ecc1d144a3f5a567ca5504361bac56c8acf1816381c6f38a1d0a96287c5158cc09c6f2f4c3dd8fc09d9726545c58d149fcf28bc7f34b4b9aba2d2c5ef4fe79fce35744ea8f0f1d962f7c71b8bd319de30146ce900099df37b473481ef1b8a04a463b4e37980a2f7c7f38fdf131a35744ea8e3719de3dbc0c28bd71c6e06146ae89d51fce3c3c7658bdf1a3607f47fa8f0a97af3c446238a531e7533be6ae89d51fce3c3c7658bdf091231da7f3cb0517a630146ce8fe7180a2bf471b8d5d17be33bc20882d51ede06147ef898d1462299c7858bd71e793f9e7f38ecb016e371451d8b1097af311c7564fe795b6398457e8fe91b7628c47854ecb94fa2f7c71b8cef1a0a3b2c68d8cc319963f6c7b58bd316ca361c6ae8fdf0dd630146ce8fe7180a367473490011bd93f9e0f78c03147637146888ded1fce35746828e3717be23a47b787bb18ed3f9e5058fe71aba2f7c3dd8c769fcf3dbc40089510cfa3f9c6978c0f16162f5c7858d61191a36fc0858e20991b2e2c5d58ba3167a2c2c59d8a5516922d1c5a18c8d1ba628a459c889f18fa31fc0598ee31afe197c7208f42991b32342f08b4516ba2d245a38b431b16364c12e8631016614ac6cf8ec919fa344c7608ec31ad22d346f48e310616314c3478e351a6e2d3a765cc0516322c146618ccb17a62d145a18acf1b3a3b2c6ce8b051cd237b451d8d109d9707bc51d8dc51a221d0431a8ded1ede20044748d2f181a097476580b299df35744ea8cef1cc23c3c57e8a311e1533be6ae89d51c6e2f7c6828a5f19de3f7c4c68c05167e299c7988f39188e061478888a31edd2cfe6ae8c7717bd2ce659c8b3f168e2d0c44f8b370e793b2e7658d6918be38c2677cd0514be33bc7348ded160a2ec46028d9c976328ec6884cef83de16346028e371fbe26345188a671e723f940c2896f1edd30365a38b431b16282a778c6eb14be288c08c8e489b6330c47434cd1968e2d0c6684e37945e38dc6d88d5d13aa3bc47878d051f13297c7ef86eb146e28cc6058e07143e152c10a4a219c7a2f747114d5d95b63fa46dd4deb9cd234446f64ef19c6e36c456d8fdf0dd63bc40f7858d1cce36ec6d38d051bd629546ae4deb9c6e2f7c68d8ef103de16346d88a7d180a367456d8e671b76369c6828bd31b8a2d947ed8f6b1b0e3f7c3758deb1fbe1bac56d8e671b76369c6828c0b0f7604647854deb9ede3f9c52a8b0b1606381c6f58a2102323e227f3cadb03de16347338dbb13aa28ec6018ccb17be2ad455e8c7716462c7c59285591e2203bc4e180811fce2ccc5fb8f5f181a323c650870d0c26367c6774da793aa28bc7874ef19cd237b48008bd31f8236c47ef8e691de234143758da714aa35726d3cdb116ca38dc53e8fdf1cd23bc46828adb14f636746d38fe91b7627545d88b611a461bac5ef8d1b1c5a2d646098f4e9837058472f4c138ab2304c7888c8f01022f2a7a7cadb1fd236ec7a78f0a98272b6c7f48dbb13aa304c1d58ded19962f7c5b28b4916862c8c58f8b250ab23c4407789c3010233847838bcb181a328438686131b3e33d468b8cef99de2ee45a64cef96ca2d846778ea89c5b302c56d8fe91b761eec08c8f0a9de32b6c53d8e3714fa36746d38fe91b7627545d88c1307562d846918ded19962d945a48b431cc23c3c5168f0b16462c7c59285590f763abc5ac80ef138602046708f07179630346478ca119de1c343098d9f19ea3aa45a68bb91a2d291e26d837710e23d7a605cdeb148e302a6aeca211c0d36c66028db09fd72a946a04ff79aa639da5a5c5d509123fe2668cd8b1e0936c671b8bdf15b636c46ce8e3717be2b6c6688b4b1fee33445a58e3717a62f7c56d8b1f03fa2c940948fe91b7627547f58d9d20013fae6f68e6903de37147f58a3b14fa36746658c4701de24f44e18081166634bc5fb8c0d010a184c1ed8d5d19ea3bc47ef8b651fb63dac6c3898d1c5a306c29783211ebd3fde51d8d111bda39a40f7858d1cce36ec63b4db19ede12247f48dbb18ed2f5e5d58ba317ad361660e821498ef28bc5188f889c5b38b45a48b431942))) (q (ReplayFast.packedGroup 6 0x3c4c1898e471a6e167c6d28b9516f631cc5e18ea71f7e2ddc78d87ed1e993ea64518a3b1a5e29a45338d4714aa300c6888beb1cca28dc5f28bd114163ea468f89951bfa3d746e58bf9095a0fa42de8bef06ae3b1416387a71c563c845fb87ad1e2630f47358fb11eae0644016864f1a8539ae25b89511e6236e46044c2594aa283465b8fa115fa398c6018d83147634445058c2514aa283465b8fa119b62b145608afd1cc6351c6c18a3b17d639ac6018d111cca28dc5f28bd1141632f460d8d1f18d632444518dfd1eba372c66f8bf9143e12b41f485bd119e2fbc36083571aa234946d98ebf1d8a0b4c65d8fab1df630c461e89b71e260c4c69b8e471b4a31bc5cc8cd716f6256c7818ea71e8a2e3c75186831b42287c52a86eb1d0e392470381d909b21ca474a4da19eae3ec43c38da1062a397a612cd2f184a228c7d44c259a8e399468f88a3132a299c52a8a3b17d628dc5f28bd11bfa3d746e58cdf17f2287c25683e90b7a2fbc1ab8ec5058e38ac3d68f211e2630f46578f31131a0b947ab8de1184a3ec2668ce851ed329dc7b44fa9988a299c52a8a3b17d628dc51f8be517a23fbc6e58cdf1f3e12dc7d88f570282343a7cfca1f188a295479882e51df237847cf4c2592a23022790c99517de35f43fa83571b6634943608c91062634dc6d28c7318e22e6471e8ea7128a03dc5c78f1a9df716f44678bef1afa1fd450f8c2719222ad45328a6b14ce29546578f3105ca1f2c76d8efb1bc229347038a1f062e3c845458a871dee38546128fa89f5716f44678bef1afa1fd41ab8db3095a32446578b231c7a30946388c651a6e2b0c789834d187a3d4c76a8e889bfb32446028ac1157a2ad451d8beb147e3e4c7f78b29165a2d9c7b68f71187a31247ec8d870f0e3c4c7af8d610fc60c4c7d58dfc9fdf30145338f931f2a3dc44c684b71e612fd65328a69184e308c7494c1b94ce295451d8beb188a228c7f284b718363cc27f2cfb11a1e05047ab4b43945e30347bb8a0d1b0639945248a3f15fa07f468d4e37858e3b1268dcf111eba3d92731cbed1cc63c5468d8f5c96933cc4509c6c51e65306e1728ef915293ec677f8c050b363ec453b8dae97733d5c5ec8ac5158239ac6b08f691cda36847814dcb9efe3482606cafd145e3c3a7bbca2f141a360c51b8df5147e2f945e88f93159a3ddc5fc4df59efe37d2505ca0b1bda300c51d8d10a00332bc8004e53857636b27bcc0091ef12d1e52a8cc30dd22d866cc8b458f5a36b2567ca311e152c966be8f2c9bc713646d64f89954e3042682cc711a6d2e863f48f2c97fb2a9c7bd4e45989e0d6410d896107aa391461a8e1a9a6b34d45fe4ff38102386a746cc191d192e8e5328e8e9feb04f42998d7895ab29246458c831a9637945fe4c2f985e30b47474ad9988e3cc2679ccf31e5d3d8e7ec8d6095a3353c190852f15a13fee6a7860f0b423fea5ebcd0d17ae39a279ecb891fb732746aa4b658f5a3022646c6371552271462a8d329fbf31543428d3297a73cc447a8e489697288c1218e069fcf29546cec1191c912f7e6558e469abb127c5595001945e40046ae8bdf1b3a3f9c5a58bd3025231da7b7c08302c20c2c7fe4b4b97be3f9c53e8c0516963dbc7ef898d200235744ea8c8d16ca07f47888c471fb6299c79e4b659aba31dc5ef4fdb9fb63dac5b283210f0e14bc7b14c8d97be3f9c6ae89d52002346c6468f0b03fa3c446238fdf131a294c5338f30991b2f7c7f38fdf131a35744ea8c8d14a640040908bdf15b63f9c7c88c0516963dbc51f8b651fb63dac53e8d871fbe263456c8ad510fe3fd4798832108ae14bc61c8c451ebe2e8c7f48d4b03b63cb43608d7d1d422e847f94c8d9a723c427f9cba91fe52d2e5ef8fe71fbe26348008b4b1b3a06545e98d5d1a36122469c8f0a9fcf367480080b717a60b545ef8d5d15fa28c47858ead188e3f7c4c68a5314ce3cc26cecc051b393cee5298c471e7540065179000962335247105001a0022c447f38d5d13aa2f7c6468d051f12378c5868b0b15fa2c9459087bb0ab23c445678a3b180a3dbc33e895119863f6c7b58b65168a2d845a38d111bda303c5058e530e3a239c67f8d531fb230346b08b8b1b9617845dc4acf959e3f7a6f1cbdf1bc6357463b4de3a0023e245888c8d1a0a3f6c7b58b65160a2c643a08de3198630147b789510cfa28ec6888ded181e282c606873d1aa63f6460d4de39f1218d46468d051fce35745ef8fdf14623c2c5678eac983735845c58dcb0bc2306c6f14f89962232346828a551aba27545ef8bd31f12284c57e8fdf131a2d245888b21164a2c3480088a3147630147b7867d12a22d947ed8f6b1fbe26346618a55168a2d1c6888ded181e282c72988e71aa6299c7ec8f391c6e35825a4cf11188e299c7984a139aba2f7c63b8f8919862c445e99001191a341452a863f075634347f38d5d17be284c5a48b43160a2c647f28b1716322c145888bd3200232346828a551fb63dac5b2896f14fa3f7c5188d87180a26345fa8f6f14ce3fba7f2cfdf14621bac10d898d1e163f94756858d188e07bc7988e6919a223d46f6825d016634447668d7f1c3e39247d28de7143e307c66e8b330d5e3c1c68b4ba397462eac7f94f07846a3c1a71bccdb1c6d3cfe5c58f3e9c6f17845c58e5e9f132c445e98c8d1f123412800ca2f1622) (q (ReplayFast.packedGroup 6 0x28ae5e88be5146e3a546e58cdf14562fe27b1cc4b1bed359650f8a55183a309c6258fef02763b4c7588df31d6a1b7c47b8a8b1e46381c70d831706a629ba515ca1f14aa30745f78a3b17d632bc3a08a2b156a29945358a1f14aa309c0a0813b1da63d5c7598df30dbe3ec45458d6494573fbc61284b31a5e3bd47438eb31eae26cc7dfcfb11002381a77acab514ca29ac50f8a55183a309c4fd8a3b17d61acc7fb8ef5043623dc2e1872b1eae3b646f08d651f613bd66458c050b362b1455e8ab514ca29ac52a8a3b17d6379c70d8c41189e2e5411f8daf9b5e29546f98f2313220c5c703867100a23ae477a8fbe9b5f26cc7038801062e3ec477f8daf1ebe2d545ab8a2b1ec6355a7dfcf410292385a7fbc93d06f23ec470386eb1ead3fbe6258df69acb3c8c33e8e069c7322345e34bb399ea320c5d98e3f18e6329469b8ea91b663b2404c83490e1a38e45e0cbc1169938267718eed171e0c9436381f70bbe3822735c3d5199633d45bb8bb31d5638fc2cd8ca1073e348c6e18a811b0d28b66258f3710ee37325e3ce3f1092390a755cccb127a38fc5ed8dae9a2f32e46888ccb1a2e332c65c8beb037a03bc4048daf17ee007c3d38e329a2f2b0c71f8d1718e62bec4498d369aff36cc18c8cb9183a300c6888bd1141637347288ccb124e32ac5fb8fa91c8e31cc1f78e3f1b7a2b0c5c7834d0d8e07dc6978a8d899a32fa61bcc4109fa394277eca1f14aa30746138c510b2e311c5338a691e620b9424d87cb1bc23bf460c8eb51c0e2a3461b4dc9823221fc6e44a0f97ee127c3d38ab3141e00327e8cc471fa13f4e6238fd31e613da65f18f689fa305640778f311fa23e925a1ca2f16863abc6bf8be517a22b3c51b8eab159a2fe45e38f5d141a360c16a8f069d5728346c18a3717de3a5416a8df49bdf31145288de51bde3d4a502cced1cca347c5188f0c978f2f544ff8a05178d376e452828d1bb535de5c785f71aed3abe7578eab141a360c7328a490f2a3dcc5168a3d1abe3fe47ae4f73998a3d747568f731e2133167328a4914623d926bfca2f16862b3c5068d7f1b0633145068d831afe18d45f74fb59eda2ca45958e071f6a20046928f7106923522777c65b06323e7c7778e729fdb19f44a88d611fda303a792c4ed006e29d2662cf5d0c6a3c1a7cfc65b1f512cce6118faa959f07bc2c68e671cc23c3c7b98d83180236ec5674d7f9afe28346c18ddd14aa282c7d08a3b1a5e300c6888a3717ca2f445998acd17de25bc5668bef18c626d450f8a3b1a5e05546018d1114aa32bc7cf8cc5184a1b7c4d98c910b7a3b546378c1b1afa2e543fa865b1c7a305c6118eb3037a1b7c3758beb156a3d5c6ff8e6b1e4933164da8a1f159a29547cf8e071fce39246128d5b194e23f439485bd18de351c71583571d8a29a46624b3397f2372c74a8f0712de28ec5f58a55166635943758fef183d37f65fd8113197d3d466158f509fcb2e4c5cc8e7a9feb2e2c7fa4ecb94ee2ee27f7cf6d16ce33b47328a31180a3fbc7ec8f0d1ee230e4622878712a2347c6b08ecb181d368608982411d8939ae3c38fb097df39945248bed1462357a6bfcc03141635fc5068ddd1b06300c5058acd148228ec6888bef1cd636844da8a1f195e3e7a5f7cacd141a37746c18a551f42336c5f78a3b17d626d450f8f9f096e3f925f7cc25119e16f45f78d7d0b7a32446c18c0317ca2f443fa82530516223473a89b5119e2fbc3608cff1bfa2f644c686eb15e6287c6138c5114aa32bc58c8e071c92330c47a87a31e623a3c6188a4f1d0e32e43634dfd94762fac4678bef1aa20b4c64b8af318d61b045bb8dfd06ae3afc6b68d0118c626d450f8acd14aa32bc58c8e070dbe014476a8ef518362e5432d8ff709ae19cc2298ea31f7e2e4465a8b991d093fde32d8c6b119e2fbc3608b771f52391c5cc865b119e2fbc6a882d306ae3afc6b68d010d8231ac5668dfd1f7e0c747518b8f17223a9c4a98e849aff28ec6888a41141a360c51d8beb17ca28dc5e88bf91b96377452a8fa11d2a35fc4b78f069aff336c52a8d650dd62ccc60f8c0317ca2f446bf8ff715e6325c5938b2b1cbe35fc5c58cdc9e0f3994524879518ed2cce4db844b1fdd33767518556983f28dc52a8e071816287c2a58a330dc135fe66182bb1cbe3cfc6074e5f94f62d8c4008317179a3dc274aca311f2536866128f03919e335e2de8bee98df233c5f74e6b98062f945e886c112de3a82612ce651a3e3092790c34d1d0d2dde5c28b7f1d453efe71e8cbd1ce63efc4da8acd1c7a39cc6658cbb12be028c7088afb19720d345618e4317262f6c7534fbf96f6256c7a24b959e26351c612ca311ab52d0e5178b43181a28346c18e65149228fc57e8d1b184a15646ee4efb936a33027d5c34d1d6537f6661880105760c5c77f8c0f1e7e358453d8d569ca71eb47294fb59c92381c65388fd062e167c60785e11ac13e7e52a8f9f11ea02847248fb51be201426b2cf6d14f62d9c5b18bd91a4629f47b88d651b0d306e61e8f529f530c6469b4c2595fa398c52a8a0d1b0632dc7d08c2514523ea46128a55141a32dc7d08afd1cc6351c6018d83147634447328a0b1836347c4518c9114522cd45988cdb14aa28dc5f28bd11bfa3d746e58cdf17f212b41f485bd119e3eac5f786c106ae35446928db31d863b1465d8efb187a) (ReplayFast.packedGroup 6 0x35f47728ce598ba3d6a515cc8b145538de4df8e3697b32f6426a839f1a4633947378b9f174e2adc6b84a1193922b84505cd511e312eb626a8bac96872d0c6c18a0d181a2b3a5a1cb4317ca282c51b8e65147629245f58a111dfa2b345b38f5d13fe3c3457e8c0d1cc6351c5198a6714d230147ca8fd919821bac0a0864f131a3fbc7e38d1f1e2637bc0948ddd188e294c6578f309bdf32b47bb8a550a9637bc6428f9716823db45938b2b195e1eec7248c0b1ee228a433e8d8e9bdf3ed46ee4f0d93fe3bf47ae8ced14762fac5b38acd1cca29245088a3716862f945058acf1e0e28cc6608a3114ce30147ca8fd91e1a1bac0a0898d1bde02dc6ee8a53195e2b626f7cbd1159a2fe45248a1117ca2f5452a854b1bde29546258f9a9bdf347c6578af3192e3db45938b2b195a2b646058ddd19163e5c7518b8b1ac219f43a08f709f6b165c56c4d8f9b1e3a8a7f7ca5118963e6a7e3cc41068e3f1a515ca2b1eb527fe51d8efd1eba39945248a11168627fc5338f95131a3fbc0948ddd188e294c6578f309fdf26340a086eb16ce3f646028a6514d6299c6068b43184e3ddc52a8a1f1d1e293c6578a1f14aa2bf47318beb1eda2ca45248a11180634445058fef1c92381c56c8d1f0f5a37746458c0f02e23ed46978def198619f47f68d61059e3fdc7dd4def9bde3dc24ffcefd16862b3c6578f5d1f2a26346768a311e1a29945358a6714163c1c5798c971cca292450889ff016e37746238fa093ff26340a08c2713fe2f445668bf9164e2cac5248a11195a2f945ea8a55143e3fbc56c8e8f1a3e37745278c8b1f3137be6a480071afa283e7978a2b859e2d427fbcd0b16a13e865298f309dfb39945248a3b146e2d0c5f28bd11dfa2bf45f68f911e2a372c66f8bf91f4237d46578ff69dfb39945248a11180628ec6888beb146e2d0c5f28bd114162fbc74a8c9715e6372c66f8bf9184e307477e8bef1cca29245088a2b17a22f9451b8e951b962fe43c98cdf183a282c5f78af3180628ec5f58c4714a6283c5e88be5146e3a546e58cdf17de294c6238c1d13f628ec5f58caf082237bc7f38a53188e34e41728ef915293f9e5338f311fa6263409a87cb1eae3ae47798fb11e82270c70d4a0f984a16f41168caf0822299c7988fd3131a1f2c6558f571de63ec470d893d1386283c6974a2b816e377277ecdf514aa287c77e8ddd145639945248a111dfa377450f8a55183a309c5058af3192e300c51d8d1117d614947f386eb0dbe26cc02884d517b23b4c7598ef3197230dc5ca823f0632320c58c8b150e823ac45718adf15ba3eac2928a1f1fce1b7c76984b3184a312c6fb4fab9a5e3eac3598ac3145a30946358dcd185a313c54f8e3918d6320c18c823f127a39ac77f86c109760ff43588b511b4a3ea47238b4d0af2355c5cc8dc314fa361a71ccde710662fdc71c8c8319ea2ddc5d988491c862e4c6398ca51a6e3aa46d98ec901320d243868bc1199138e636084bb07fa1aec5a88da51f52391c6398b9907de382471c4dcd98d634bc18c8beb141637347288ccb124e2fdc73586c109760ff435d8b511b4a3ea47238c7317320fbc71f8e0911193ac660e8c37172a320c18c823f1d6632e47588c27180628ec6888beb1afe320c18c823f1972300c5f28c4b1e6e37347288cd310ee2a246658927195634bc5378bf7198e1e9c719841905ba1f046cf8ec91d36344c7608da1169a391c5cb8e3b177a333a6bfcc2518d63d6c36083571aa235f474c8cff1d3633d45bb8db308323f946bf8c2d153e348c2cd8eab1b660c6465c8c0317a2282c68b8de7195620cc7238da117ee0fbc65f8dbd171e07da755cd2f1f561acc5618eab1bce32ac4198fa917ee31cc5e34a2b94d629945158e8914562f445f28a371d2a372c66f8bf919722ad45328a6b14d2287c52a8c2717de2bcc64b8a3b17d632bc58c87411aca309463585bd1eb63bd43608d2f1d3233fc5bb8a8d149e2e2c7478dff1d963d5c703867d1f613a267438eb31d123d5c09d89b31db2293c7b18c2518d6322c2de8f5b0d82340475189eb09ae35246578fb11c92381c40087ad0cfa34bc6078d151d953c2665d8ec49fef39945058ff7157a2ad453383e9183a29245088beb025237746238ad9131a0b943e58f571df23bcc54a8d1f1e1234bc7d2893d09123ec2784c5bd18d62bc424f8593156627c400681c11a02340c6848d3b18ea2ddc7844ebb98963074759813b15293c260c08533003e2da45ce8ba51ed2339c7378ce31e1235c4350898d1ac203cc7994ff79492284452981291bb93e8660e8e651492284451d8a1f1f423a1c7598f570276126c4d98f631a3e32bc2de8a5514ce0fa46018d111c92381c3d68ad91bba2c7c5f587bb1f6220047d1cd2f1c5612cc7d18f5a9f43287c52a8ab514ca29ac5348a67184e351c7328a49142228ec6018caf1aca347c7d085bd163e2c8c6578a1f14aa2b1455a83e9147e39945248a111a222fac51b87bb1fee34bc2598f5b06ae36847628c0f19761e9c3d68bf71c921bac33889b31bfe3d5c75d8ebd15163c8c7d88baf0cfa21646c44fa19bba3e846238f3105ca126c6f08a4d1c0e2a2c00a8f229fef322c50f8a55180a166c5628abd156a29945358c1d184e27ec3598ff71b5e086c2e18f571bc23efa6d7cde71c3631046278daf1e252a363638a8d03ed))))) (q (q (q (ReplayFast.packedGroup 6 0x2a947988dab1e71343e52a8beb144a343c7dc4bad9ad62d0a6b3cabd156a359a746ca011b0628947468f73183a2f645f18e0699a333447c2cd211bda39a45e88be5145e337c7c28dca9f3328947cc4ef9954e3a3a60dca53183529b611f8a6c99a33c346684e67939223ec7534cd199a237b4734863f075634345008d290b1a399c6dd89d51df23abc5178d8305aa2fba668cded1cd228bc7f689fd1bea28046c1863f07563434694858d1cce36ec4ea8ef91d5e28ec5e88be51b962fe45a18cd1175a377452a8a250dd632bc7f386eb144a32bc5b28c0f131a295460d8b951d2230940bd865b1ab53f9e6978f998486381a5dbc98d1d0e299c7fbcc311e61356e0aa8da106ae31ba5b2ca55020e2d92748cc4514ce3cc277ccded1cd228bc7f68b4319a227f477c8df5131a32965178a011b062fbc65780b7153e377277ccc1d144a3a1c6578ba3944a309c3758a551c92381c1a087a3174533466688a2f1df133466908ded1cd228bc5e88be51f0a33166e58cde9f5f326c78d4ef99df239a47868dec9ed3372c5fc4b3b801a33dc6808d3b03022cea6f8cc1d144a37c26b3cb9d1ace3da26a6c5bd045a1e4c578864b1966341c73686b71a76093c6de4eff94f63bfc6a68fae9df33be45008d8317de0b546624e0d954a16ec7064e6d9a02003471fc793156535365ab8d4c95872d546a64ef98c7e0eac6868a011a5216347338dbb13aa3abc6578ef8983305ec6428a0e9df3290460e8a011b0628ec5e88be51f0a372c5fc8b43144a33145f78ef91a5e140c759849b153e02dc6ee4ef99402360c5f78aef183a300c51d8d111686289461380b71bba31446238a53153e04d4172849b0f963b6c75b8ef9183237847798cb906c62b0c70d8ccb1f5a309471f8381005a29a455a8eb51a8610345554e3f98d6319c6138c97172a29a4642817b1d6a283c61d86c115f633d403b8e3e953f294c6238a671e612cce1728ef9152933165178cc49697140c5a58ef700a129b66458a2b1a022c42746cc21144e3a3470389b31d661de45364eef990e3bba746cc21144e072c4f38e8c998b33147348d211bd93afe75f89d49f5b312c54a4cc594822f445f28f851b96337c6628a011b06300c4fe8df517f22d0c5d68ddd14aa2fbc6318c97147634445128db9184a31ac64888cf0b7a3cbc6808d7d0fea3f9460b8d2f04863eb42818c5114aa2fac5128c270dbe26cc76a8b33153e3acc5618c311bfe293c5538a6715823d5c7368f331b0e334466d8ca500ee3d2a7d6ccaf1c0d2cee00f8e7e9b8335f46e08ae1003e3bb260bca5517de318c51d8beb1cca29245128c171b3a3d5c7dc4c17997a1b7c4d98ed51bc2305c71e8caf0cb6306c5ca4de1944a00246118eb29b73295451d8beb1cca29245128db91eae343c7dc4b4594aa041c5a24bad8c6a2fba6f9cc51144a309c55287871be6126c79c4d9d889636727dcccaf1f722eb2687c6df1da6343a6dccc4514aa21fc2258f311b7236727c2c1ef0b1a399c6dd8e9513aa360c5678a0c998b28046c18cc513fa3fb46fa8bd117ca372c5fc8a3b183a39945248b43144a3e146f08a011b0633144fe8fed1bea28ec75d8bee9bc3347c6f08b3b16063eb44ff8dc9136637747598c8b0a062c446978d011fdd378652a8bd117ca3fb46e58bf9183a28046c18b43144a309c5338a6b14ca37847ab8bef14aa300c51d8beb183a28945578c8b192e31ac6888beb144a26cc6ff8eb3149e2a94553850300122ee46978ac31fde319c3608d011afa3f947368e85194a01dc7484de19bba165c56c82e51bc23e6a7c2cbd117ca3fb46e58bf9180628046c18a3b1a2230745a18a25180a166c7c28d5b1cc627fc2928dc9192e26cc0288ddd1d663bcc65c8503001230dc6978ac3172a319c18c823f19063fdc6128c6b09663fbc36083571aa234046be8b190e822c5c74d8cf516ee36cc20c89eb1fca345c5a68ea91bce2edc4198e3f0b4a2fda6f8c50318312bee3608d011afa2ddc7f28e849c8738fc72185a515f53e6e5268c190682381a748c1611aa93aee6258a5517d628045a18a25184e29ac5328f571d763e847488aaf1f353a4652a8e071c920d043948e911be23cd27d0cc4b0dbe3b4c54a4ff793fe1b7c7698c4b1bed3fb65008d831d293e6e2cb8ddc97c729945358a25184e279c2948ef71d212abe6578741175b381c4748fb097b328944d98dff053a3aca745c6eb144e3a2c4168e069c1f3aa45aa8e0e9b1f2e9c6c78b9b09aa2f645588ce29903112c6404d8d873e36345eccbd9155e2eb26c6cab91b1a2f8a6c7c39f0d422f8c6914b7b99162b825f1ca8117c6361a5a1cb431cd23c346f64de394aa382c6988a4b1bc53d165c5841b17cd3afe7f48dba9ca729547294b6194aa330c2668b60941313b42a38a749cdf2ca46be8a2b1cdd3d4e70d89271ca1284e1c08a131ea5348651d8abb1a21372e6e58a091a41391e6d98e47057a3afc6d98ec51c8e2dec7a24def971e01b43634fc796022bfc6e58bf89fdf16f45154cc194a62f4e375898d17a53d667ac8cec9e1b28ec55d8d10968707bc2c68e67168627543ca8a491cca360c6008dba9623220c4f58b10968729045a149ff94aa287c08c85251c91367652a8a1f1b392d0e5178b4299e72bc424f866119e62aca77ec6eb04363a1c6b8ce0706f2386a737cb29159a) (ReplayFast.packedGroup 6 0x29243ca89d5183a28945698acd17f22b5c5178acf1fc629545ec8be29697307452a8b4a9cc728bc7314ba99fc628bc5674e8d99a230046c18e6514921e544ea8ad3159a2fe456b8b43181a3f8c52a8e8c97c72f8c7034cd199a22ea47c28a3b1a21284e61e8a129f0b3fa46f68e6917a22f947c28afd147e27f466f8dcb1dae360c5068dbb1b4d3b5e5178f9293fb37b47348fed1f0a27f476b8df503fa37b47348a011b0627ec6f68e6914022c2c6ee8a531fda3e144fe8ed71bea28ec5f58b4314ce32bc7e88ad9131a3d5a585cded1cd23fb44fe8ed71bea04a47c24ed7945e37b47348a011dae37747c28bd117ca33447f68dcb17f22c2c6c18b43180a359c5d38ac5174a2b047ab8d871aae299c52a8a3b17d639945248a25147e32bc4518d0f1f723b547658d731bfe34bc13785331922293c5708d0b1f413b5e7c28559161737b47348a011b062f445f28fed1b962fe47c28a2f13f62c2c7ab8ed69d9729ac5338f571d9637cc77f4df1971604f42998ae11aa20b4c7fa8bbf17cd35ce7328d1f1f6d27ee7f48dbb13aa28bc7b94f859bda39a47c28a01145e360c5f78fed13fa27ec6fa8d73184a02dc6ee8ebf05aa3abc6238a3b168637c47c28a011b0628bc5f78bd117ca3fb46e58bf9016e37745338a530b7a08b43c98a3b1d7e0b547578c1d194a1f2c7798a85195e33445d28ba717523f4c7a98cab17ee1e9c7628e7306ae2da400f8d3a9be334bc6f68e691be20b946524d739bda39a47c28fed13fa27ec6fa8a2f1402360c5f78ebf1ae637b47348f851fda27f44fd8df5145e28046c18bef016e2ccc6ee4d7385aa3aba4fdccd11bda39a47c28a011b0628ec5f58bd117ca3fb46e58bf9168628945178ebf174a2e6c5d389fb1ae6090c52a8ef709aa2edc6ee8a67153a37b47348f8514022d0c75f89fb1ae63bdc5db8ddd1b0628bc6dc8ebb1d5d2a7661285bd153a3abc6378d5105a63b5422584b7158a38045278aa9154a2a9c6718bb91582361c7d8826f127e39646ab832519f13b562818a251f321b7c4d98ed51fee3aca54ecc1d0b2e2d2a77bca55048628943758caf1c0d2ede5db8ded13f635cc7348cd11f0a28bc5008d8317de28ec75f8b431dee37b47348f85145e28046c18bef1d7e3aec31a8eae9def30946458ef70c6a3aba77bca550a06090c5f58a25183a3acc77b8b4b1366266c24a88d3168a2a7460785991eae293c5528aa71f622ee43748db6976f35ac5a149fb9bda39a47c28a011b0628bc5f78b43144a3afc4fd8a55176e28945d68caf17452ede75786351bba32bc5d18bb693f737b47348bd117ca33447c28fed1b962fe45178a011b062fbc75f8ba5174e2d0c4fd8eaf02aa305c7c28ded1cd228bc5008d8317de3afc4fd8eaf168636e431a8ddc982f309464886351b8237743fa8c1693f729546688f851402360c51d8bd117ca3fb46e58bf9145e2fbc5a18ebb184a27ec5e88be519a23e147f68dcb17f212cc2de8c1d145e28046c18bef14762d0c5128ba9180a166c2928dc913fe37744d98051098e3fbc6458eb31de61b041ab8d511a0230dc58a8b190e823a6c67a8db3083227ac5ca8d17169a379c5de8bde93f727ec7ab8beb144a131c7f78c8b1a022abc4f58dff169a2a945538083177127ee6ee859713f53aee7c28a2f1402360c5f78a3b1d7533466688e691a4237b2668ccd1160e2c2475e8cdf1b963fa46dd89d5181a28346c18e95945e3a5275eccd11d7a39a46f68b0d14763442769c6df1da62a5275bcca31e352b0e47484b71c0d3bfe5618efe9d7b28bc6688ebd1d6e3fa46dd89d51402360c76d81fd1ee53ade75e8cd11402360c7f48dbb13aa3adc6688a011d7a28ec5f58b43025237745298f571fa13ade0fe8f729db726345008a67025237746238a53195e3cc24fdca53188e307455a8a6514d629a45338a25184e27ec56c8fd3026a0b9424d87cb1db63adc75c8a4d1bc23ad47798aa715563d4c70d8f41020a00b46a14fd1988e307455a8a6514d629a45338a25184e32bc2448ad91f620b9424d87cb1db63f445268eb51de62a9c7f98aaa9667294c6238a67166632bc56c4eff94fa3bfa7f6ca2f1fd93af65178ebd19a23fa46dd89d5181a3ddc5008d8316862c2c7b98d6794ca29545128c2714d63a3c5338f2f931a1bac5128a01195e15647038ddd068236c47984b0b94ca29545a18a25184e29ac74786eb175a0d046578e069caf047c1018e56975b30747434ebd9402360c6688b0716123af45178cd11fd236ec4ea8c0d1eee2eb45008d831e1a2d0c5858f571dad2c2e7b984ad161628046c18afd1cc63d5c5628ac114d6299c1f48a5514762fac7328a49144a28fc5868caf0ab2228c5918ddd1f62343c6f98d1f1d9631ac4678c910b7a3cbc36083571aa234047938d251d8a0b4c6d28d671d52361c64c8b891aae39e43418fa11f322d947154ebd97f23e546e54d5b8b7a356a5a5ca2516953e865f58a250dbe37fc76a8aa71e7233e466d83251cb13b5e60e8a011b062bf47318a6707d229547868a3b1cca2d0c5128caf163e3b5c4748e070ce21b7c4d98fa11bfe3af476a8eb31a3e031456c85030b7a37746978a2b1f4622ac25983570f5a3c246b14ed7995e30745008abd156a29945358a6714762fac5128c271f621eec6ee8ad91dae3e6c1724ed7944a1b7c6ff8ed51dae)) (q (ReplayFast.packedGroup 6 0x32bc7034e2f972a360c6938e2f168620043a08f009c5f32bc7034ce59a1a280450f8a55168635cc6c18d27180a3ecc2cd8f570dd633946578e069faf3f5c6208a2f14ce29a45358fb31bfa2fbc7ab8d8304361f5c32780d3175a349c6b8802d1c5e350c3ee8a99152e2a4470b846103a13f5e6868a011a52163450f8c2714aa3fa45a18da9145e29ac5328ac5180a3ecc7eb8dfd17de2fb42cd8f571b06357c5d68e8f1cd2349c5248ad51a9632e4359834d149e34d46a28ce1047e2d545ab8bdb1622355c7ec8f1d064a358418b8caf1c0d30966e28ddd184a28bc5358a65156a2af46028fb31cd2349c5f7859b1eae3f1c5d68e8f19721acc1a68a4f1a8a33845ed8caf1dfa30e46278a111ebd3ca64da8f291f8e281c7578d290b1a3dfc7f48a2f1f662fb47ab8d5f0282292456a8d4b1a6a091411f8edc94db2f445f28cc49ae3287c60e8d709bfb1bac6684ce590021d047804edd96223b746808ce49b1b2afc75f8d0d146236345188abf1bea295475f8d0d168628046138c1d143e34a46fe8d0d157e37d45368a3d143e30746138a55168636a46e58e6914d629945628c051f66166c7ab86eb1d0e3a3c65c8a4f151635145aa8b571aae3f645b08af314aa32bc58c87411c92381c3638f010f5a1cf433e8d991aa635844078fba9b9728045a18dcb19723ecc7438f5694db28bc5008d290b1a29b46208abf1bea287c60e8c2714aa3fa45a18fd717da363c6af8e8715aa352c65c8a6914d629946028e8f1d26166c5278a8b1876351400f8f1b1e3a1b047ee4dfd9b8a37746128a2f14d629946028fb31cd22fbc2cd8f5716023f1c57986eb1d0e3a3c2de84b316c232e45278a8b1a8a2d5400f8d3b0d82354474c8cff083237f444f4d8d936a3ca47e38a071a523abc5368f7f9b8a28bc5f74eaf98820d1c4eb8e2f9b1e193c5338a691c4d3f765888371145529b67f48a2f17da357c5248d4b1a6a09145364a8d9e36142a7f2cf1d0165372e5a08bd117ca360c6e58c2517de2fe463585bd191628ac57986c11afa2c5458c8e9919fe2ddc7f28a8d171e2a147534ebf9a1a3afc5288fdd1d7e2d0c7178eaf1cd23f847568caf1fd236ec5288a45157e37d47bf8a311e1636343758141145e29ac5328ab5157a30147d98bf11eaa166c5798b19143e39245b08e8f0e52293c79a8a75186231346698a871d0e3d7c6a28cb9193e1b1c6bb873c9fbb3f747578d271b1e05045044d8f9b1a2d0a7eecc4b14a22d0c7eb8a949fc33fa46dd8fe09f2728bc5188f9314fe34a46e24e2f968638bc0a08d8c9c5f312c5288a949c6738cc4608e2e9b1b36342cd8da914ee29ec53e8d4516aa2d5c7ee8d569b1b363c6c64fd7828233467ab8fb29ee3399453f8d82968728ec5a18f7103fa3342513ca2718423f5a731cf131a8e398a668ccd11e1a37b47348f071ee20b545a14f71995e3dc46688f5d15fa30045868d111bda39a46c18c031f2a26345a181291bba294c5338ad89f2b3dc46688f5d18022c346888ded1cd2360c7ca4f6d87da24f46f38a1b1c2d2c8624f8af116422aca7b8cf7114921e544ea8cd11eba3db47fc8eaf160a37aa7b6ccd11eda3d747b88a490f2a31da7b6cf6d168633446008b051a2237b473480b71bba26345298a67195e2b627b6ccd117d63db45b38a7d1eae361a783cc011b063c1a5a1ca3b16853a3652d8fac96872d0c6688e8d159e2c346888c011bda39a46c18ad3159a2fe456b8f7114921e544ea8c0d1fc62f6451b8a330dc2288c52a854b195e39225eccf5d0dd63e52783cf071eb92b3e5678cd118022f646c18e691bda2aec6884acf9ee229243ca89d51d1a33445698acd17f2300456b8b43160a28f46888ded1cd22b3c51b8a331fc61b847978ba90c6a377451186eb14be152c6578e4897533cbc4c68cd115a62b345fc8ad71ee229243ca89d5147a2c146888ded1cd22b3c7f18c011d5e2ea46ee8c4714be165c5338f309e5f33445828d111bda39a46008d831f2a3d727b8ccd1180239946c18e691bda2aec6884bd99e0e3d725d4cb431d1a33445f58c01160a34446f68e691b0628dc51986e114462ea43758dc711d21d045ec4ba99f2a3d72746ce8d1cd23c346f64e8d99a23d747468c011b062ea457e8c0315a62b345fc8ad71cca29243ca89d5181a3f8c5a18a25184e29542ac8ddd18a23dc45338a6b1e5e3a3a7b8cf951eb93a2e52f8a2518420f347454c039cca29243ca89d5145e3c425d4ccd11802360c7328a490f2a27547468ad3159a2fe456b8ba919a230046c18e6514921e544ea8eaf14aa2d0c5128beb1eba3c1c31a8ddd18061bac5618c0512de3dc2601cf951eb93a2e7458e869d1b3a347348ded15763442746ccd115a62b345fc8c0115ae360c7328a490f2a27547468c0d1fc629546688c011b0630745a18a25184e3d745358a651f2a3a3c3758e87068232bc7034e8d99a230046c18e6514921e544ea8ad3159a2fe456b8ba914823a3452a8cd11802360c6018b43144a3d745f18f5d1e0e325c6568b67165a2c9c5b18b2916562d6c6578b15162e1d045a58d2f140a29545f58c4b1da6307c4748bd8940b28146458e6f14563e5c752800706ae34047518bbb1c962ed40418fc497c73774623859717a63e525eccc051ee13a367468e691bda2aec6884e8d995e32b47468cd11802360c5a18caf1cca) (q (ReplayFast.packedGroup 6 0x1c243c08ea897ab2f545fc4dcb96462d3276ec55f1c4533c611f8cf096d72dac6954f7f9446090c6e34eaf949e2e2c7478a61147534e6668898d1a71281e668814114a2313479a4b1196fe2e1c7ea4ff1810605847f84c9b991204247124abf99a205045288abe9aaf355c31c812f19352bae5758ae71d4538be6458a2b06e22d326b8c80f1af12a465648acb1ce9396e6338c6517e1337e4da8b09160e337a7a6cb8d03d23d3478c84451cb53d5e26884db1a61306e668898d183539761e78d78988335f40038b4c98f734347348d2719c2262463d4e5b90ba326a775cca318da326458c8f4b162e3baa5f5cf1f1e36001c2ab8bea9e3b3c744504d81994634aa780c9890966342c6bc4fc399263f0a7d9cc8f1f8930161928d789713322c5c4832515c235f46a8800705a62d343bf8e58a0032c8c6318f6a9677400459d4d8da00236327b5d0011ed53dc68008f709f2740047c94ebfa0023afa733d0011ccd35368008d4c9fdb40047f64dc1a00237025a1cb43180a166c55e8ab51f6636047804fcba0023f2a62dd00118b533ae6758b429dc340047704a9b9e022d0a694d0011a5139fe8008e7e9b7b40046de4ea7a0023a9a776d0011dd939c68008e709a8b35145a14e9fa0023a7a6c1d0011b0537768008ddc9aeb2d0c54d8d749c1f2e446aa4ca98f263c14693859319513d467a88ea49577203c7ea4ddf919e377a795c4b31a752c862c98b20985724a478d4eb7972217dc75b4def827a2e2c1378be69baf12346eb4fe5971e01b45ed8fe51bdd34ae6368d2a9faf2e3c64f8fd69dc727247ea4db584de3f146da8e589a571ac46958af995ea2be47524ee99dd23b8c0fb86c70bbe32fa7a2c13d1e893b3e8008ece9c53007c7ea4c15864a3f5256bcb091fc62fe2767cb0115fe3b3a566d00116122c1c7674f61974a2e7455a8abd1fe12a065408ab915623d825f7cbf11d5a3f1a56dd00115b628346948a2f1b8a2fba7bacf7516853ffe6fa8fff15b62b3456b8fe318292f865838aff18ed3f567ea8b429bf32ae451d8ab717992d7e7ac8fc717da357c556cb09160e3da27d3c48908223e9a55bcab7155a2e7c5af8ce8998b26d47ac8cc51f8e3e9a662cb09160e33125abc2d91aad361e5a18a7b1b0e2d5c5af8fd59a463f52668ccd11685342e6858d3a9c7f164c71f4e43911a0a2c7214efd943e3bf2654cca919aa37e2561ca5f14462b0a79fc3151e7d284e5298a12974332445d04efb97c23bea59ecb3d185638a27a4cb3d18563d227a8caf9167a3d425c1cb8315da3caa65fcb8315da32fa5e6cbcd0b35348e691859a9bcf24f46f34e479912391a5e9ca5317a53ef63848fbc942b137c50a4d57993e355a5c9cb931576383a7cfcc871f3d3df652b8f7c98f732f463d4db194c636c2660c597198128265288a08968b288c5a24b6594462d92792ca571e492afe6258a94975b287c5d64f3d8e123cf27ceca591f393f067e08e649f8f2afc7e34ce5a00218e43c08ba5174e33945c3826f1cb6155c4508ea717fe3102672d001192a18e43c08ba5174e339472e8a151b79310629e8dd09cbb1e040fd81a91cba2f0c6e84ce58f0225ec29e8e5d1a7e3742785ce611e163c3a682cd051c793ffe7ff8cec9ac328bc6a58bed1462357a5a1d00116853c467568f111e172bf47854fcf990a3f3a6ddcc491e653be64ca8c24985330a477c4fbd993a2e247de4f8194a213b453a4afb95762bea56dcadb1f013dce6dd8f729a3736ec68d4c7795b631da51dcd6114752c4e55d8b129ceb2aec73a4f0b95b63c2a6a5cfe91a953a0655d8e809d0b2aec7424e8395763a0a5dacabb17693aa655d8ea89cef2aec73b4f0f9b763c3a750cabb1d413c466dd8f109b0f361c51d4f6f9476361c7b78d611ff62f2a6fecab5157a3d7a5fec9ed17f9330650f8c4719813f5e2fb8f1a9f9b2f6c7e64faf8b0e0e3c70b4a119926327c5084db1943e0c5c7034fdf95463f7a7f9cc4f11a63fca79bc23f16992a265448a8b1e6d37de0a08db11bed2a365468e22942b327c5c38fbc99bf3f8c66f4f3794a2309c0a08f3714ea30cc61681e5182228547474c5998b22a8441b811518213a5e74b8fae984b32447964a43984600245214d91943a349a521cc5710da290a598cb310b3d3e260d08f8897d72d343bf8e589aaf137c64a8e229e77056479d4da9845a16f469d4df5957e37d27b5cadb1f0228bc5068d8317dd28ee1cf859b14ee28ec7b58b431b522d546a24da994763dac5a18da914f6355a6ddc9d515b72b6c7f48dba947728ec5f54adb980a2b6a5b1cadb14f62d8c6914adb95b636445a14f29971e2d545798b011d3233fc36381f70bbe32fa6c6cebf1a1a2d0c55f8d8d14623ca45188d8d157e37d452a8ebf1a1a2d0c5008c27183a287c6948c251a1a280455f8df5143e29545a18fd7143e30746138a0114aa2afc6868b431f8e37f46728c4114ce29a45358a65156a2af46028fb30b363d5c10d87d70c9e034c5d68e8f1d2632e45278a8b187635140168d431c4e2a6454b840d152207447af8c8f142235cc6c18d271ae21f742308e1699cb2d0c6fe8a1f184e280452a8d0d1b5233945358a65158a30147d9859b1eae2eb47478cb9149e2a2c6a28b5516ae355c7ec8e2f143e29545888c8b15e6330c58c87410d8e3c0412e867d1aa235841928fce9623) (ReplayFast.packedGroup 6 0x30047b38e8c9b3336647344d279a4e3a32750ca411d41357e5b38d5e9e2b2d9c78a4f1796ce3c5a7c8cb671f213d965b38f649a9f3d846a74f7d98023df2587cf07161d3a4e7498cd09a6734cc6684e8f9d1e33425e5cf6117953e2e7c58e8c9f1b3a347c68cd0952b29f454a4c07961a301a6fdcb0d1bf5394659e8e509e7337b479c4e4996c63922799cded1e653cc66f68f309e1b3c346a14e279e1a389a70dcb3d1c35385e7838e169c2b3c1c70a4e139e0e384a708cf071c21382e6008e0a9c0f2d8c7034e059e0e3812701cf071c0534c66008d30979f30045e74d4198023502610cc2103a130265b18c0898172d8c6054dad96c636b279dcded15a23cea5cec007173a3602731ca7b1c1d3ed65b38f6116fe2e1c7534df994823d845c0826f1d09368e7ae8c331862368a7b5cc9505b21fbc50a4d838d1a3f5a5abc7ef16ad2f466e28d729d173a2c6684e699cd23a32568cf6115a21e1c51d4a6d971635e458982d29bbb33445328a2514d630a2746ce8d1bba29045368bd11402360c7b58df89f1f33446288a611f1d3fb601b8a3a96eb3d8458e8b751a4537e66f68ddd14a6299c6578f3095032a045d38df89f4f3d845b38a2f14622b147ec8ff11a463e9c54d4f6b96ce311c62289fb1ae607f46c74b499bda2d226eeca6d140237745b38e8d025202dc7b54df99ec228ec6fc8ce71a9d3a365b38caf14da28046c18bd11d1a3fb46b98c911e0616f44678fb506ae35f46d987f51cc62d9c74685590c6a3daa731cddd1836398c32d8d05200238f27f6cb6716c629f46688f61148229b47f68df514aa32bc50f8a011b062f447468de51c0e39247318cc3194e1ca43d18c8706323cd45038a751f3a30bc6188cd3150e377452789e51d0e08fc7b78cb916263cdc169800713d635e47738d1d1b4a3e7c5408c731e3e35127dacfb50b623a327dacb6714da2f445008e8d1f6a3a546f68b671d1a3ed45368bd11fda37d452a8caf143e28046c18c271836398c5338f3919a22d9c7b08cdb0cb6314431c8cd91e06354416983570d82233c2de8a6b1fb23fc45a18e8f1cce1e1c5278a3b1cb21784150877f1c8d3a566ee85591ff63daa7dacb6714da3fb46fa8a55195e28047da8b671d1a156431a8f6a9f6b37745338b959bda3cc479c8c491b2e2a6c190852f1ebd398e5b38e6315fa2e5254fcc051fa93a365b38ded14da28046c18bad13f63a346b98fed1bea2f445338a9f1f6a33447b08ff1158a3f646918abd156a29945358cb9143e309c52a8e8f149e2a2c6a28a111ebe3fcc3dd8a9a9f6b377452f8fb4953f29b45008d831d1a35cc7b08cd116ce37b47b58ff1158a3f646918a6514d629b45008d83175a32e47f68df5143e27ec5e88c2714aa3a3c5458d45153e3d847f88ac51fb2348c6fa8abd156a293c5088f5f1fe61d0454d4a9f9bba165c54f4a6d9ee2292474a8a6c9d1b29f45b38a011fda360c6fa8e8d13f53a565b38f171d2a39845068d82958f33447b88f0514d629947c74d979ec22f2c6cb8f6117962b1c5588e4f1ff9365e7af8d9715722e7c6914dd5961a18341c78dd49eab0c941698d510b7a34ea7f9cb3d183a3fca5e6cc91119e31ac6318aff192e1fd473d8e3d0cb63d22727cba71a4536466688d911e09289e5138cd09aef327c3468d769eaf30047b0899114f629dc6758f5706ee2c747ea8b759736353a6e7cc011b9d2dce5b98b7516de3f6c7a680691c9d2e6e5cd8ce695033d8451d8a8117992d867b08b8b16c239627e2cf61000e3f140b88f551d013a7e5b38b0115fe3a7a601cb67145e28c45af4bf38f322fca6b9cb671d2a35ca634cb6715ea31a45808e9e9a2332747124bad96ce334474a89fb175a37d2586c35919a130064218cd09ebb0a0c6684f0781a633426f6c98d19a13c363278cd098431f5c6684a7d8282334259ec21b19a12d8e3758cd095ef2bd457b8e3c9cfb127c73e4b0396462d32589cacb159218d42ac8b129cfb2bc471f4f2b8b7a3caa7fdcc8b18d63fec7b08b671cfa3d846458b0318d61b046be80071f8a2d8c7f88ea89cfb3e1c4e488fb1fe236f27fdc3571f0e272447d8ff116ce3d8453d83491f8a2bfc5818c971cfe3f547768ffb1d023cdc64e8b15167a39f27f8cab5157a2c725b1cc97162a2e927e2c60f1f892e966be80070d8232747aa823f1ea13a965b38c9310f2340c7968ae91d3e1b0273ccc4514b22a527ddcc751e593c866118a1f1e41378e42186eb062e378a5ebccc31f762f5a5e8cb6717a133165b38f7919892e765b38b7f173a2e347764e7595962b2473a4b1b96ce2b2c5648c8b1b8239d63dd8e74963b2e7c5d38ec399ce338a707ca9b19d62d546914d559932327c6368b53192628444e48ae10d820d5c6be8d011d3a35547078ec30d7e388c71285bd00d21e1474b8d9b091a03dc2598d95163a2c6c73c8ea5063a0bf47624e0f8606383a5cdcb9b174a33a25b3cb671fb22d8a6c3cff11b0d3d867b08d869edf29f47b74dfd9bfa361a568ca7d15a13ff67fe8d86948f291c6c34ffb94fa3fea674ca7d19d1365e6cb8d8699c7338c6c34d4f94fa353a7afcf5f1b0d2f2e53e8bca9aeb29f46ba4e758e8239d27aac5a116993da66418f3697cb31ac73c4d8794fa1a846c34bd197a22f947f68f689fbb01b478d4d8f9e060b546be8a909aa732540978e2296c3)))) (q (q (ReplayFast.packedGroup 6 0x3d2c52b8ac6979f336c7b78aa51352295c5e74fb79e9616f464589b51f6e2a4463b8d7d1bea283c52a8d27195e3e625b6cf151e9629ec68f8d4b1fe233b45178a6b14ca3f647c88fd51bea29547478ac7149e3f167e28a3a9b3f367c53b8b6d19b63dbc52b89a9179e2a8c59d4b6d96e62db46a28b8b16aa3f6c7e24b6d9fb228ec5b685591fd52db65b98b6d1352295c53b8d45173a3f6453d8a7702e22b946458b4d1dce291c3dd8e0e95cb352c5728d41145e292c7c88df5195e381a5ceca911ac235f45bd89c91bf92db67a58a771a8a29ec4d48d3116da3d2c53b8d4516aa322c5ce8f4b02e229dc6a28b5519162d343dd8007153637042688d26973b2a4463b8dc11bea0c5c6934b6d9a962b946fe8c95145e3f647c88df50cfa2db2676cab516753ede6458171169a3b9c6fe4d9f9a1204a46b04fdb99163d827e2cb551ac237f40b88c8f09be3f145a68db51fb6367c7414b3b9bfa2af430785a11d853fae5488feb1ac12b966a58a3714663d2c7878f1714f629dc6fe8a2f1fb2323c7c88bf11bea2f145b6c3171c1e349c547c68d151d3fae6be8f029dcf16f45658ac9000e1ac46be8ee71d423fac1f481711b493d2e6868d9597920eaa70fcc9f1b371ac46478f691f66366a71fccaf16c92f16469867d178a36ec77d4dcb9f961ac46e54af99d3e2bac57c8ea09c5f367c6a88e2e99ef109c6bc4f3785a6367c2ab8c9f18da325c6478f37162a3d4269fcd3f1c453b367668cf715fa3b3c71f8e1e9427284c7e04ca3970e0c943608d7d1aa2340474e8e9f18560b4c72c8c051bf226246518d951e95382e5928c93193e2e1c7e78f2d19de059478d4b259926327c5c38e23151a285435f85a916492a3e64f8b8f0bee12345464e0d954a16ec3c38e0d151e382a6ebcc9f1bad35565c68d5496e72af45628ab516e939967328a49146228bc5af4edf945e3c2a787ca2f1e1d282e642801f048a282c5074a938cfa2e4a7eecbdb1fb9384e7098a931c2133be2ab8cef1b35397664f8b531aa2397478fc6c11afa1afc7538fb5193e3c6c74b8f3d00d2388a63ace1708723852509ca131a692fce33f8c9b191219cc6398bf29bdb336c6f64c0798ae11546034f3d8d8235446808f3d05a631d27edc5a1191e05c45a689eb17fe1ac47ed8e9d15fa32747118e251e3e1e140348edf091a3adc6ca4edf8b42323c0b88b4d13d63b7c6cf86b10ab22dca73bcac9159639da5b5cb6d16d535765528a571d1d2b9e63b8df495d32ba45738d5c95ef2bdc7388e7715ca318c71e4d6f932a3be46b78e32974b2ddc7764afb96822e9457d4d479a8e3c5253cc4bd07ae3aa27efca9b1b2e3f7c5ba8ce914f2398a5e2ca630cfa2f127a6c6831cb12b865c38ae11aa234041698e591bf2328c7a64e3f95de38fa721cbdb1252390a679c79319e5300652b89a9180131d66fc8e5899e716f45788cf318ea08b42de8b3b1cf9356e657802116ca356c6cc4b3b98d627c45bb8b3a9b1f07f46c74f159e2a33b47db4bd1954a382a59bcc6d171e2cda520cad1153629045404c4d989a31245e84d2b970e2d046418f370d6234ac5ce8ea916da36d26cdc8030a16388c71287851b3539765c382d31cba3c62584cd5f17d93ffe7ff8b09160e2f527ffcfff16022bfc5ea4dbb8a96302a7f5ce6716f534265658ac9191604a405b8d091ada39da5c4cc9f1a552fae5c38bea9823292c6084d57800a07a464f84df170e355c78c4bc5943e234c7034b93935219646984f479e8e352c68f8f6514da3f02615cbdb1855376e09e8ddb0bee3adc6f88b931e3537561c7860d1baa2a6470b4f61864a2e1c5bd86c11afa35447b0800705a62d3472c8bc517123aa27b0c16101063aa2668cdf51a723d6271bc4b31c6d3d163978f44948307544058b7494db29045364d919b223a325b0ca4116c13f165208fc4962729045894e7994fa39e2790cf2119a1378e6f18cd0998b33146684e75948239d258dca411ec22c6a600cc011fd532065b18c809bdb37b46dd4a9194822a427bfcb631efd3abe7578cd09b1f29046c74d6196ce3582501ca031cd12b365b38acc9d9f2d9c7674fdf9fbe33427d6ca7d1f592d7e5b38b5e9e8f2d9c7a34f8194fa3e0256dcb6715b530a66148cd0995332a47464ce596ce33927aecf5d14852ff65fe8cd09c1b30047064c5998b2334259dcf6116ce2cea6c6cb671b192a265448cd09edf3d847b74fe196ce3f82783cf071f5d37de6fb8cd09f133e246684f6d967a3c1c7b64db196c636c2660ccc119a127ee5b389fa9ccf3d845b38e66942737b45094d7b9af633426a6cf6116ce35326f2ca7d1bc9282653e8a08972729045c94dc19ec22d9c6e04afb94822bea561cb63158536765b18d9c9ca72d8c7294b4596c62d127accb671eb12d965b18b649dfb3bf46684bd397a633427cccb631f313c9653e8f2497eb2fd46684ad99bda2b62722ce4519a1287650e8cd09f972d9c7e54c8d991a33427eccf611fb1316e5b38c5a99d33d846744d4394fa3792770cb671dc13a1e7438cd09ef33de46684f7b9ef63342608cc1119a133866708e68961b3c147464e859ec229047424e8394823d847414bb59ec229045da4ea99ec229047544e7f9ec22d9c73f4dbd96ce3d846de4ea79ec22d9c7534eed9ec22d9c7764e77948239da738cb671ce1376653e8dd89ecf) (q (ReplayFast.packedGroup 6 0x30b65a98e1e9513287c5448e86987f30fc6168a4514d63f647f88b73180629746a28a49150a28ec6958d34978b28cc51b8bc49fff28cc7ff4d919e96364263dcd9518f63a32501cbc914052b6e7a58ada99533d2c6544d8d9b2a36327c9cf4b16ce3e4a75fcd9516ce3afa734cd951cd22d8c5a34ce19b2a3382586cf4b161934a67a58d289ecf3d2c7b34d1f9a3e3c526cccd951b31349e7a58d269e2728dc5198efa9a8f3c4c6a34f8b9b2a3e2a7c6cd951f192bd66a58c029f9337f47e48d9f19da323c6e58d6114ee2bd2717cb811cb12bd66698af51c5e31ac6478dcb16822d4c64f8fc315f23ed47ec8a3a9c5f2dcc6a24af59e96334c57a8e2f1322349a57acf4b19a62bd46b789911a4d3f0e3608fc31b3538be6478b411c5e3a945788b891f653f266768d9f1bfa3d2c5198a3716823c3c6478dcb1ac23f846358fc915063db443c88fb03b6349c5d28f69195e2adc7bd8263032a2f3c7ba893d1bce30743598e1b1d0e30cc6084f7b9e9628cc51b8f0f18ee37d47bd8a33146e2a0c7878c771bea2cd47c481a11446090c61a8e871df6302c50c8e029ef72c3452a8f7f1f323bea7b6cd951e9628cc51b8fc9150631ac7878c8f1b963f845a08cf11eda3d2c6478cf11f922d047bd8d951f922a0c6478dcb196e2d046b68b3b19c22ff45848c8f1a0619842298c411e593dee6938f7b15e22e247d98b9116993dee6ca8a33146e31ac7878c8f1b963f8463b8b411bea3dec5fe8f890342090c5138ce1186630d477d8c6514362f3a7bdcd95146628dc7878c8f1b9631dc6fa8c6b196e2d045848a5518ca338441b8f211ef63bec525854b195e39227b6cb0d15ea2ff46708c6516762f3c6938d911df606546578f6c973f2e7c5d38ffc9bcf3bec1a38b3d1bcd2ade69a8a4918052cd65198a371e1e31dc6fa8cb7161229544848f7510023bb46dd8efa9ddb287c7034ba59b2a2a0c00386b1174a3bb459a8ab715f228ec6508c5919c13db67b68b731535286e7018a1b195e394259dcc6b1942157c71186bf0a1635f457c8fc316753f267a58fc91e96354c70b88791392076c6938d451502065467584d113523d5c6984e1795e2323c5a08b891f662e445a64d539aa627245b98d449aa73d2c5198a371b2a35bc6938f0f191e372c63b8df518d63f845a08cf11aa6090c5138efb1c2e3d2c6ca8d27048631ac6be8ee51e5a31746328ce1122a1f7c7014e178d7e32bc6058a191c2e380c66589151b593f265868fc910f227240ed8a0f1a4d3f267a58a33146e2c346358f0f191e372c7f08b4115ea38bc6938fc91e9628cc51b8d27161a001c35889eb1afa2ffc7e18ba1179e364477d8a9117922d5464f8dd11c4a332c3c28c750956280a548cdcf15213f267d98b4d04c606546578371179e3f246c886c11aa23bec5c68f6d19d5283e6a28dcf150138be57a8c8f18d6372c5a086611c5e3cb43608d7d000e3ecc5c68b731a892e365aa8c9f1d062e3457c4af59e9628cc51b8c8f19e22c346358f0f1b963f8463b8b411bea2bd46478cf118d6372c5a08e2f000a283c63580070d6235f46308b771f863be47768dd1193e157c6348f50941f3ecc5a68371141e1b046be8f2702162bec5ee8e230c7212347104af59a4e289c7bf8efa974b001c5d286b09d4b2bc46358c8f0cc23cb47528af515f52e46635837109ae2e447e44b8998d6001c3588b891afa2ddc7e18eec9b5b388c6508ce0944f36547908a1d144e33846328bf09aa73d2c6ca8a33146e323c6788d6f1a4e3c3c6e58c771bea31ac65b8b41161229546328ce11e423bec2a58d5314aa31ac6478b411afa3f247e18371169a1ac45c48a911dda0c5c5bb8a291b59354e0038fb3169a32bc1b884d71c923f245148b918d8234045bb8ea317223a125c4cb8f171131966508c651aa63d442854d6f991e372c65b8d6d161235bc63b8df5144621e46be8fc3195e387c548817714c6381a6b7c10b1c422a3c5b98d449c3f360c70f4d6d90f231ac6478b411df218e44ca86c11afa35b46b787f515ee24245758aed0e7a293c5bf8b8f172233a45c88b8f16fe26540e08ae9160211b47538ea903022de45be8ef906ae34945f484c71c3933a63608ef910f2116c1558f7514f63f546748bcb18aa32344e28d8b199a34ca584cd951fc231dc6c68bcf945e2fba6cfcd9f16122f3a55bcd4f174e2adc6734b09961239dc67d8fc51bc92c264da8b091e9635ac7e2817119a629dc54280370a8e349c6fe8d95191e2d3400389eb15222ffc64f8e230abe3e326e8ce231ba2327464f8ea90a7a3bb2584cfc5161205c45b64b099cee33ec6f2cf691bca34d45178a3114922c227e2c0371edd3ede55a8abd1ebd2db67a58b0d16da323c6fe4b6d9e96151c6938037150a29dc6698b4d000e1ac45488b55171e360c75b8bcb1d5236d47f64a919a7a3bb46a28b8116fe39645404bcf9b3e2f3c669812915212f3e6cf8cd3136a309c5488bcf144a2db46768fb696db35ac5b64bcf99da3d2c0b88b0d1b3e2dcc5e78f4b19a6001c6be8b7b14ee35145c78fd91f8a1ac46c18dfc9f8b349c4c88fc4979f2d346478dfc97f712cc08984cd17f52a465488d611afa2dea6cfcf811b3d297652e8aa51d1d367e6cf8bcf1a1204a46b04bcf9e9626d45868a25184e2db45e78fb696772dfc7764b03800e2a446458b029547) (ReplayFast.packedGroup 6 0x28fe51f8af515ce36cc7db8fd91ee936ce7ec8d2b147e3edc7878a0d1a5239946e28af51806292453d8ff11dc63fc46d98d35195e306a7bacf0f141a34a46958e651b8a3dd466988791392076c6938a7b1faa28ec38f8b1d14c22f427bacf0f141a34a46958e651b8a300c5248ff11eea2a0c3608a851d4d2a0e6b58a7b14a62a0c6518f1e9eeb3fc453d8c931e5a3f543308a831e3d398e7318a831ee92b9e6fe8a3f15ce2bd256bcf0f1bea31dc5f08ad695cf34ac5738cdf139229ec7f88fd91fa9337e7ec8cdf1e1e28346948e651b8a294c5328d2314d630a2691ca7b1fe2348c6a28f0f141a34a47328dc51efe300c5248a7b193e2d4c7878a0d1a5239946e28a53192635ac6518fcf1c16284c51d8e0f1c462d8c7b88bc9075634347828a23145e28c47858a37146629540bb8ac71b8e309c77d4e23891a37d47118c77159a00127bfcd271efe3c7c5244ae794ee3f6457389c914f63fc47ea4ae795ce3c3c5068d291a5639946e28a53192632c45868b8f193e2d4c6498fd7151e17dc5568a0b19de398c79d8bce9963349c6588d27193e2c346498d2b1e1e341c4b386c10a163f3c7968e2318ba04bc72b8ce114923c847ff4cb19e2632c45868b8f193e324c3608d7d180a3f2c78d86bf147631dc65c8e231c4a37d46658785062e280c2558e1099633f3c5a88cb11806292469a8a6714d229ac61e8f0d1c4e285c54b8c2095cf2dcc6a24cdf9e1e28945118cdf15cd3c7e6938a7b1b9e28ec5c38c9f16aa2d4c6498d6b1e3e3f3c5a88a1319de21ac7078e971cb21b3c69f4f7f9ffe090c7bf8a2319023c4c7458b5e9947327c6498d7d19461afc51d8e231c1a12347074db3961a324c6358fcf0d820d5c6be8db30d7e326c753879917e6344264dcfcb193e2e3c64d8af919323aa2683cb8f1f963f7463b8ce11e4237d27facf551fe92c764058b1c947f29dc51f4d119a223aa279ecb8b1e7928fe7db8a3f1a0e334c6958dcb19263e0c5908d2d15922b2c51f8dcb1f061b0475081fd147e1e4c6958dcb15922b2c7c186c11d422c845868d7d0d7e0d5c69285bd192631ac6838cd31fe22dcc6a28c9f1c4a3b746ac8d5500a6326c5e18f51165e167a6aacd551d5134b66938fd91fe2368c5428f1e96433e0c680800d15922b2c3608ea106ae08b42de8d8f164128fe7db8d0719a634ac51f8f871afa1afc6498f0f1a5a2c345338fd91fe22dcc6a28c9f1c462a8c6938e5d1b452a8e31c8f8a9a5b334c7c386c11a5a360c5b98d449a5b34b46934da3932228ea696ccd316e635144c88c051fb228ea602cb8f0d82327c78d8d5105a630143038f3c947f2dcc6a28fd9145e358451f89b51a5a368c5514d079a0e3edc53b8bad1fd634ac2568a21095a0fa464a89b5145e3f645b98d45193e2e3c5568d271b4616f47818ddf139228446be8d51197632e435f82d31c46332c5a18e05180236545eb8e8c9803134451d4a21961a3f645b98d451546233c7818d7d1aa21fd435f8d57144228ec693871f18012eb64da8d2b175a34ac7878a3f1f9228fc4da8a2f14ce2dcc6a28c9f171e375c6938d9f192627247c38a111afa32e435f8e231c4a332c3c28a03029238526cfcf0f141a34a46b98d4b1b8a3c5c7c88d9f1be93f265868a2f14ce3f647f88b731a8a3f246498f8b13923e1c6938e5d1b9e28ea683cfb71a56372c6838f8315922b2c36081fd1d41341e53b8f831a0200346a882d31afa1afc1ab8ac915961b04750822d0b7a26d46138f0f14ca2c845868a251a0e294c6bd8ab315922b2c7c186c11d42354416988791fb233da559cfd9161a35441698c9315662a1451d81db162238bc78f4d07961a324c5068d291b8a27ec5628fd91fe22dcc6c88e671a8a327c711848d1c1e341c51d8b87084e2a7a76ecc9310f23b7267bcab314762c4467b4ab394a638342448e0e9a0f16ec6004b21947e1e4c7878b2115e2341c6938ab3195e2c7c59186791d8a391c65d8fa714a6306c69a8a2f14ce292456c8d1a9f4f28346948fc11b8a29244fd8fd91f4e28ec49e8b0e9b9734ac6b081fd1e1e28346948a67145e35cc6e28a531ac228fc6a58d1b195e2b6272bca131685380e28182431c05396e50f8e52995b349c5868cad143e3c847298a2f19c2366472d8e571e7e38f47318a3b19962c3a58ec1d5163934b65178a671f912a8e7878a0d1a522c345b98d451fb228bc4da8a25184e35cc68f8d4b1b8a2a8c7c88a53147637d46ab8d2d1b962e1c26f8c9f095a0fa464a863902aa228c71e8a8d142a398c5918c7110ea3bbc5094dcb9a4e32bc7cc4a21992a18e443c8a209b472ab46938b8f193e32546a58f911bea3c84670812f00da2a3426f8a3b195e36c2556cb8f193e325431c868d15592eb663b8fe115b6367c6fa4f8b9926327c58689b5141a34a43468dc10d7e388c665855f091a33847c58a9b175a122c6e28da314a62d227e4cf0f141a34a46b98d4b1b8a3e4468d8a531bea165c56c4dd79e1e2834694868d1bae360c54d86c11f0e35cc6a58dc51a36294c6238b489b3f33045178bf09a5734ac6fe4aad8bee2a325e7cbcf1fc228fc5568a2f1e2134ae6768d2b1b3e3f246478dcb1fc2098c5e78c4b14a22a52695cfc91f0234ac53b8fc91b3e323c6e58c771bea296c7a58a23187e2a527a5cfc91f02334c5868c2d16e63512695c5471a4d))) (q (ReplayFast.packedGroup 6 0x3b427a2c53311da342c7a24f0f94ce2a847878c4914a632bc7984b9b99b603cc00e8b9b16ea28ec54c8d449e03336c7804f0f94ee3c3a5cdcb9b1a9d3c3e5508f0f141a34a46018aa11e1e283469489b5184e3d545128adb136a3d545128c27145e28c47ec8ff116e635146ae8a3b1fb6352c6b08f91136a309455085590f76346c7f98e62984b04a46fa4adb9f82371456d8f931a3e28bc7ec8b731aba351451d8c2519b6380c7ec89b5184e28946ae8a3b064a3fc45508b871e55380e6938a1d1c063dcc0fe8df49807399457a8dc518063c3466d8ab5157a3f646c38f7d1475300e7878a0d1a5239946e28aa114ce29a455a8abd1fb22dcc6018d451492310c69a8b4119b63b0c6c38a9b14762e4c54984d115ae2bc46934f0d9542299c5348b731806310c6a28a49168234d2621cc43005a10347864af1961a17dc00f8b8f16aa322c24f8af10cc23cb43608cff1d3a29e475b8fdd1e861b1a5a0cb4119163da45b58cf0970f2e1c3608d01185633847ae8e63127e235c7424c25864a2e1c4da8a991a4e28747b98c91119e30945708d511cc60b4c1f6860d1cb23c1c2f08d9895330c945c389b50b7a3cac78086c11cc630ac7ae8ce09abb29945358d5c9c070e3c2818a251d0e380c54c8dfa9efb2a947be4f55936a2a8466c8b0d1eaa336c6598f5519b62a8466c8a2f14623f647f88b731a8a37046458d09147e3d846938a3b148e398c63b89b5195e36c263bcdf50f7631da6e0cd4b1ac23e446e08cdb14aa3bb46b08d4b19b62c344da8aa10f76398c4388ff31476346c4078d8e9ddb349c6578eec9b8304a46fa4cb39f822b6c7c98d1f1fb22dcc6a28cb3161a2e3c7f88fd9158a28c451789b51c5217dc6e08f2b0d823f7478d8ce118762fd2659cd2719662c345c78cdb1e42396c6708d9900da2f6c79f8caf1b613cfe51d83251e3a3cfa659cdf5196628ec52384891cc5363e09e8a6c9eab2c344da8aa11e1e28346948f55145e29ac5328ab5157a2b147ec8ff116e635146c78aa11b0e28ec5c98ec31cc62a4c2688d271596352c6b08f91025237d26c7cfc11b8a3e4c68f8d8f161a26d46138a1f14aa3a3c63c8d271baa378c7318d75147624fc6734d8f9bea363c67989fb1a4e30746578e1a98f32c345c78e290bee3cac3608d511a023adc78d84191d0a31e45fd8df11b3228ec04b8b929d8712f41eb8ec29bab20046ea4de392c2378a70dcc4f1c352b2e2de8c8b161a2b2c56484b31fde1b041ab8d7d1aa23a6467f8e9d1d423494003817107d235246d28b1f1c6e36846de8cbf171e17dc00f8fdd1d6e3d0c74181f7177e2cc27aaccaf161a28bc7ec8ff116e635147aa8a5514ae28ec7f68fc11f26347c6598df49eab2dcc6a28ff11fb22b145188a2f136a2a847878a0d1a523d5461c8c43189e37046938f171fb228c45178a0b1dda37d46848d4b1ac207f468d4f179f82371456d8f93189a29246a38f7307d216f478b865b1b1e233c7818ddf1bea35f46a88cbb0fea15c41698cac9eab2c345508f55161a2a842fb8ff5161a2e3c4da8aa1147e352c6b08f91025237d47a38a3f1ac215647878a0d1a5216345f68d4b160629f47f48ad497db2fb47878f911a36357c6fa8bc50f76398a7a3ca3b101e04f47a38d2b1ae13fd67e08f931fea347a7aacd271eaa2a846938c0719c23bf4586806d1a4e2e3c4da8aa11b622e4c2688e631cea148c7748af11bea1eec63b4efd94763f6c6a58d6102523e4458689b51dfa37d45898e5b05a63cfc6cc4f559f823e4c5248d1f1eaa363c6598d1b1c8a28ea7aacb0d136a37d477e8e5b1b62233c6cc8a3b1eaa3cfa7f6cfdb1a9635847c881291be93bb658689b51cb63bb46d88d99100228ec7f68f3e941728c45178c770ab23c426e0caa1189e310c61c8b0d171e3c3c5068d290bee37045508c4f147e352c6b085591a3537066e28adb189a351c7b98dc10626282c1298c731f3d3bf67c88efd1a353fd667984b31c5237d47fa8f2b147635445c98419012e2fec6cc4d2b9fe63fb669e8e751cc528fe6458b039b822c0a77ecdf5183a3bf270dc3d51c352a865508fd9147e3edc5b08fed1f0129765228a2514b928fe51f8f0f154228346948d2b1cca39e46e24a3f954239e451f4ca9997a2aec6544a3f936a2a847878a0d1a5234ac6e28adb1f263edc51f8a5b151207f44fd4a5b9fb22a845228a6b14ca289452e8a3b1f6e2dcc6fa8a5b1bba350c7bc8e8f1f5a35146a38ce1149e37dc4fd8c9f09be32240978cb9151928fe4da8a3f151207f44fd4a8994a23eb251fca51161a2dcc6fa8fad13f628fc6188a891a8a3e042a38aad1a4d28fe5288a94954334ac5508a3f1e1e28346948e651b8a294c66d8a67195e3ce2550ca3f154228fc6958b0d17e23b8c5908fb69dc73b8c7db4bf1947e336c6958f0f141a34a46b98d4b1ac237146fe8f1714a628bc5338ab5157a3f647c88f391e66311c5f881fd15ce37d2550cfb7136a28946138a6514d63f645b08a3b154a295c7474b61957a2ad45b04f8f94d62ad455e8fd91f1e28ec5b0c7090f023b0a771ccdb1a5629947718a5314ce32bc79c4ee3936a309c7c98a6b158a3f647f88df514aa287c7478ee31fe23f645868cdb1f0e1b046a88d0105a62d845b98b0d154235146c18d271322378a5b0ca3b0e1237e45b04ae7896e398c11882a31d85) (q (ReplayFast.packedGroup 6 0x314465e8a011a52309c68f8a130f7a262463d8f6b184637f46268c56942732dc5228a531cc6284c25b8c8716ca3ce45ca8d9919b618e402e8a14992737d47ac8d4b0b7a3c046248c931f6d38f67878f031afa1fd4648815518c6196c71e8d951ab52c6651e8f0f148a294c66089b5161a28c45338fd91fe22c645228f0f158a299c5868a531982055450f85bd12de2bcc5208caf1e71287e51e8f0f1fe23f645338a31161a330468f8d4b1eb237d44b78f0f196e29144da8a1f02aa294c6318e63181212dc509813d172a322432d863906f638f47de8ce5176a237258ccd271c0e37d47ac8d4b1e0625bc3608e63169231247db8caf1632399c79c8cdb1e7a2b42703cf0f148a294c50f8e0712de398a703ca45100212dc7034a4194822912604ca4514a6398c51d84b715a219f479c88f518112bce7878af317163d14299813d1a762e1436083571aa239fc1698eb71bde2ed2660cafd18a2291451e8a53136a309c6608a251af635ac7f08ead15fa314451e8a45196e294c4da8c27198228946bd8d6b1fc239846238d391b223074743836317a637d47ac8d4b1fe2299c55e8b731e662e6c6a28cdb1f1637f2756cead1bea36745618b451eca36646a582411fe216f47ec8d5d1cc6305458885e11cd22f9c169855703f6354474c8cfd1a762e0c5718e5499273e3c6494f01948a2d247998f011cc52f4e5228c470b2e2f4a660cafd18a229145868a53136a3f846138cc11a96299c5358ab5157a3f645b98caf15b23cc47568c31189237d47af8a1f1d1e3abc7438cb9151628446a24cc195fa28f45228fe119823ab47b28d9d1be933065228a3d19823342628cc51148932de65b8a459e1e2914732863515fa28f45228a7f1fc22afc5f74c5798ae3a4a522c9b5140234a453f8a451b8a29fc75f8f251412349a75fca851d7d37166e28f9314d629945b98d77144a29745288a89141230a474789fb1a4e37646a28a4f1f6e203c64a863916c2327c50a8a8d084e32e46fb8df49aef28246938d77151227ec5868ff11fb22b140aa8d831fa935de6ec8fb69b072c0457e8639192a360c6bb868d02d60b7457b8e329e4b3c946ec8dfc9e4b3c947bc89b519b23dbc7c68ca1191e29445128a7b152a3e046188cd31d0e32e47ec8ff114ba2fac7ea4f79936a3c3c53d8a5d1ef2338449b8c671fb23fc47ea880f1f9a390a75fca7f1d7e2bf453f8dd914f629dc5868e1f1ede2e7c53f8dd91c3e3dbc53b8cec973f2e7c6cb8bcb1a8a28ec407813d195229b275fca091a4d29b65368ebe9c3f3c9453f4ced961a33b43468e1e99db2dcc6a24e659e1e3e4c7e34a7f94fe34a47328ced1a4e29fc6948a7b1f8228f47878a7b19da349c7f88fd91faa28c44da8f611a963fec50e86351ec93fee7878a3d15fa2c345188f59016e18d47fd4fc19f8237147c98a491a3e28c47ec8ff11faa394c51e8f0f136a287428189fb05aa233c66b8cc51bea35f4670824317b6384c6658bcc9ca73c3c53d8ff11fb23f547c989b5161a2bcc7298fd914fe34a46e28f931b1a398c5868cd51322291c57e8f0f14f63fc47ec8fd5171e2bcc7c989b51fc239844e48f87142201b46708f211bea0b541168fa71cda161c33c8d989ca728ec60a8d4d1bea287c7908e5319c2366449b83151fc939967328af51b8a2bfc5808f0f19163a7c3608ee11ce23b3c62d8a8514f63d6c59b8b0d1e9228ac5a88d271b9e3f6451d8ff118293d2657f8f0f192e322c63582451e922c5458b8e7b17ca2dfc5b88e7e9eb73c3c74f86c112ce17045158f5b016e18d462e4b379e1e325c5798b3717ca2dfc73f4d8d95fa3c3c586896f13f610446c64a479352291a7fdcd8d1ec93d867878f61071e3fec5aa8fdb147626a452387411cc53d867878c8b1ff629dc6cb8b9f1a8a3d8451d8da314ae3d9c6e789a915e62e3c5238e631cea1dbc6be8ee916de2dea523c4d1148e34c2676ca3d1e1e29ec7ec8ff11faa33b45338a69188628c466c89b514fe34a46a38a3d1e1e29ec7ec8ff11faa299c5348c43157a2ad45188b771a3e352c69a8f59190608fc7f7880f1622361c6da8b4d19ce001c6718d3d1e9a3baa7f7ca7b1fb23fc47ea89b5184e28ec7f78f0f161a17dc73e8b191e5139f611f8c8313e21ac473e8f691a9237d466d8a931cc5351e7e08dc51f26292468f8d47096638a46428c190d82354420c8cf3162234646158d9919c2315c5fa8c4f1eca0b546ed8df51c7e2c32679cff11fb22af44da8c2714763fbc7878a7b1c523f5466c8b0d19e617dc75b8df51e5231e4666876f10e23f7a7f7ca251ab92dde5428b771fde1b047538fdb14763df44388b1b1cc52dde64b8f0f1fde1b046358b0d15e62ddc75385f716323ca2676cf0f14f633b461684271fb23edc5888b6106f635e416a8411016e3b341694c2d985a29ec6768a671fb23fc45b98fb716c23f545888afd1e1e0dec64f8a7f1a523f847308a851ad6324c6b98dc5191e3cdc6cd8db51cb23aa43418eea99270dec6498f6115462c92676c9b5185a28946138d5d9fb2357451d4e75979639d47314c2d94fe34a453d8b0d1fb23fc47db8fd50d1a360c3608f871ae637146768c2c95fb2bf47874a3d947a3c3a57fcaff1e1d325e64b8f0e96032c047874a5d94d629947ec8a5d14753c3e7878dd915412e166358b8517022f9c1698d511f76) (ReplayFast.packedGroup 4 0x31146608a95198229645224c45998231145224cc1948a330457a8a3d1982352c78782d51981352e6a58f0f148a299c5628fd91fe231442088d4d147629045308caf1e7131467878c51192e29147f88fd9158a29ac5338c6b136a309c5778b0d14a628947478d5d149e30546d486c11aa23a8c16986831cb232bc66d8f389a97352c5188f65148a299c5298caf15b12bd657a8bcf188e29147ec8a6714a62d2473184111e1d2bd616a8f0e9983330457a8e9f1e1e2c0451e8aff148a2fe47e38a3114ce3b7c7888fe3188e297c2cb8f309d3f3f645808f0f15fe291474f86c117f228c45628ff11dbe3f8c7148d271c0e3c4c77c8e63100212dc6dd4ef992de3c3a714ce291df1330651e8a45198226d46138a53163228946b58afd1a4e28c46ae8f5918a229145b989b5144a29ac6148d451fe23f645338c271af63c0c60a8d7d1aa21afc6248a451922299c5ab8ae11bda3eda624ce63169231247db8f8f1aad3d666a58f591bea32bc7cc4afd95fa314451e8a45163235ac4da8a2514a633047f08e61184e28c45338a6b1fb23fc45b98d5d18523a3c6a28a4f101e324c7878c51148a325c4da8a25184e35745b98a5314d630a46a2880f18da3a3c5278fd914d2299c0aa8c63196e16f47818c911e0238f43608c491ea2327c7db4cb7996e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180020000000000000080000000000800800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180020000000000000080000000000800800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,47,59,103,161,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b80,b87,b88]) rfl
