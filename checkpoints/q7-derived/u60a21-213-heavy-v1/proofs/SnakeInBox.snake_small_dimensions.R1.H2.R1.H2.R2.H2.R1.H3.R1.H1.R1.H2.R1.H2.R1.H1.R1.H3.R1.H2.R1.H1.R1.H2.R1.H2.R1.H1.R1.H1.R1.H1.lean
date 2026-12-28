import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132506252353681)) (leaf 56531679)) (.fork (.fork (leaf 4489613) (leaf 141304358904033)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4489629) (leaf 137996964552763)) (leaf 4391289)) (.fork (leaf 124805644050563) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 127008962797667)) (leaf 46732801122309)) (.fork (.fork (leaf 58203051) (leaf 87421711769627)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4358445)) (leaf 58384743)) (.fork (leaf 53959077) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 34638307647519)) (leaf 139100905971885)) (.fork (.fork (leaf 7194383321030331514884) (leaf 140203907735783)) (leaf 4325657))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1143928535577249675704961974350)) (leaf 4407799)) (.fork (leaf 4391271) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4456951)) (leaf 45501833335)) (.fork (.fork (leaf 58384725) (leaf 4506065)) (leaf 53746059))) (.fork (.fork (.fork (leaf 48453926946) (leaf 85221748859011)) (leaf 118211393167559)) (.fork (leaf 4432411) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 123709890863261)) (leaf 24740152582149)) (.fork (.fork (leaf 4227361) (leaf 4211031)) (leaf 4260225))) (.fork (.fork (.fork (leaf 475054334761) (leaf 52642485)) (leaf 67627683438675)) (.fork (leaf 4432411) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 53385567)) (leaf 139103322218701)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 33538661785629)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 128107668906181)) (leaf 4210991)) (.fork (leaf 58384761) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 43433863553039)) (leaf 70926620696633)) (.fork (.fork (leaf 623) (leaf 135805726941411)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4243829)) (leaf 134705544077493)) (.fork (leaf 53331750035473) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1238016210762704572061983604852)) (leaf 1138976170883411369896697167948)) (.fork (leaf 112707257344069) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4538769) (leaf 58384737)) (leaf 139104127393965)) (.fork (leaf 123710025162959) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 688339999733882083300511727622)) (leaf 72019286728707)) (.fork (.fork (leaf 135805190037703) (leaf 46173003905)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4227425) (leaf 124807791796355)) (leaf 121510330736837)) (.fork (leaf 31339638497305) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4555259)) (leaf 140204578857083)) (.fork (.fork (leaf 647) (leaf 831958574674898568059785117712)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 4587983) (leaf 1178586625400023222798062420060)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4465183)) (leaf 4301323)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 137997098901595)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 54696447) (leaf 118209782145159)) (leaf 55958169)) (.fork (leaf 1228113899115946189564484649072) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 55974555)) (leaf 4587989)) (.fork (leaf 99516339658901) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 56875785)) (leaf 1138976170883411369896696709196)) (.fork (leaf 473846227747) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304358969585)) (leaf 66526426767385)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4440525)) (leaf 5218911))) (.fork (.fork (.fork (leaf 42817151055) (leaf 66526963769429)) (leaf 673482905652376172523805573128)) (.fork (leaf 4358441) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 673482904471784551806394269704)) (leaf 105015105675311)) (.fork (.fork (leaf 48051224604) (leaf 109410601984131)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 57793401) (leaf 58219437)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4325725) (leaf 119311039013061))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4555249)) (leaf 138005018599603)) (.fork (.fork (leaf 16516610251866202171) (leaf 141303419248833)) (leaf 172))) (.fork (.fork (.fork (leaf 435992208065) (leaf 14844950634499)) (leaf 64328209031237)) (.fork (leaf 96218744217647) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 140203773255855)) (leaf 120407194820635)) (.fork (leaf 85218258542619) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 134705544192197)) (leaf 132505178595473)) (.fork (leaf 4342105) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58384719)) (leaf 4424161)) (.fork (.fork (leaf 96210421899303) (leaf 812149115899509319876720754696)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 841863304062557166928214507588)) (leaf 58384685)) (.fork (leaf 127007083520135) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 137997233135739)) (leaf 132505178546321)) (.fork (.fork (leaf 4276505) (leaf 54499815)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 454113813233)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 62127843434569)) (leaf 4407759)) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 47380054034)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4489645)) (leaf 96214716899343)) (.fork (leaf 631) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 135804653068487)) (leaf 53331750412361)) (.fork (.fork (leaf 4522451) (leaf 58384767)) (leaf 4555265))) (.fork (.fork (.fork (leaf 4424185) (leaf 577)) (leaf 1084509830362490931463398277174)) (.fork (leaf 48933703852101) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4538781)) (leaf 139103053652125)) (.fork (.fork (leaf 57465681) (leaf 643)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4440477)) (leaf 4358529)) (.fork (leaf 29138736029701) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4391297)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4440475) (leaf 473711993635)) (leaf 681))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 673482905652448238364382052364)) (leaf 136901614280857)) (.fork (leaf 55530505150469) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140202699579599)) (leaf 29140078370853)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 66528305913909)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 42145980485) (leaf 107212249784323)) (leaf 131407143362735)) (.fork (leaf 62127843385361) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 762606125262424593148619816980)) (leaf 136904298930377)) (.fork (leaf 131403384741935) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 48934106112023)) (leaf 792339655980340863884071403552)) (.fork (leaf 4342093) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 128108474425541)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 42682916941) (leaf 140204310323383)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 55237185)) (leaf 4210999)) (.fork (leaf 4588017) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 135805324288227)) (leaf 134705812644067)) (.fork (.fork (leaf 136905641205941) (leaf 16079760531812474907)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 822053844696854088489839919116)) (leaf 911196409186092209084383756336)) (.fork (leaf 133605897822307) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 118210990497927)) (leaf 54494462076)) (.fork (.fork (leaf 4473317) (leaf 141304224768237)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4489723) (leaf 140202833862863)) (leaf 4456927)) (.fork (leaf 76425118900227) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 67623924949019)) (leaf 140202833862815)) (.fork (leaf 139103322218653) (leaf 4358465))) (.fork (.fork (.fork (leaf 4391269) (leaf 990414902064898750246649167888)) (leaf 136903762026697)) (.fork (leaf 100615985488007) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1208304440340565946931072008296)) (leaf 102814739554331)) (.fork (.fork (leaf 130307497500845) (leaf 99509896421429)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 56154801)) (leaf 445254361817)) (.fork (leaf 47834326425623) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 54368727)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 4489665)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4342041)) (leaf 74225826193411)) (.fork (leaf 1223161534459014884902752075886) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 16476112489837125755)) (leaf 4587977)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1129071441495734758279226654792)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 57285435) (leaf 4227369)) (leaf 55056939)) (.fork (leaf 136901614297269) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 133605898084451)) (leaf 4260161)) (.fork (leaf 138001260109979) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 121510330736797)) (leaf 4407803)) (.fork (leaf 69826572574767) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4211027)) (leaf 80814775779332)) (.fork (.fork (leaf 44535523156041) (leaf 86322064891931)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4276485) (leaf 58384753)) (leaf 141303956283625)) (.fork (leaf 4235779) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4309289)) (leaf 129208120270947)) (.fork (.fork (leaf 141304358985951) (leaf 4260113)) (leaf 4424117))) (.fork (.fork (.fork (leaf 4456857) (leaf 43435608825863)) (leaf 841863303177095435342177665044)) (.fork (leaf 473577759523) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54155709)) (leaf 5014110)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 464584073995)) (leaf 55827081))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 57990033)) (leaf 4399639)) (.fork (leaf 118208171548823) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 48934106603545)) (leaf 443509318355)) (.fork (.fork (leaf 140204578660475) (leaf 841863304062557166928214392852)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 131405666967751)) (leaf 455590388467)) (.fork (leaf 70926889525345) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 432904823479)) (leaf 615)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 693292363247137775041065943048)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 130306960629963)) (leaf 141304224555201)) (.fork (leaf 120406926319643) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1025081454921766890906921844766)) (leaf 52822711)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 53975463)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 4424089)) (leaf 67627280851043)) (.fork (leaf 140204713140347) (leaf 130306960662733))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 42951385169)) (leaf 4505993)) (.fork (.fork (leaf 53330676293661) (leaf 633)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 55450203) (leaf 1267728283084220674327277469824)) (leaf 99513654485013)) (.fork (leaf 1188499817268455153417153937504) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 99517816152117)) (leaf 4530727)) (.fork (leaf 57105189) (leaf 4342097))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 138005018534011)) (leaf 125909315919971)) (.fork (leaf 437603017411) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 65428391780451)) (leaf 4227373)) (.fork (.fork (leaf 55614063) (leaf 443777786579)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4588003)) (leaf 87421443301511)) (.fork (leaf 439213826761) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 48930482233367)) (leaf 124808194449539)) (.fork (.fork (leaf 55528894341157) (leaf 7129)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53328528744465)) (leaf 123709890928845)) (.fork (leaf 48856629288) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 945862961526514563876414799934)) (leaf 4227353)) (.fork (.fork (leaf 51407077454) (leaf 58384705)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 1084509830141125496230477217846)) (leaf 653)) (.fork (leaf 4506031) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 70925010280481)) (leaf 639)) (.fork (leaf 14844279480323) (leaf 56711925))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 46734412161093)) (leaf 470758843163)) (.fork (leaf 66527500755017) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 136905775325399)) (leaf 35737416605737)) (.fork (.fork (leaf 16480603444543774819) (leaf 57629541)) (leaf 54335955))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 85216110796819)) (leaf 124802288115811)) (.fork (leaf 137997098901619) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 124801482776643)) (leaf 123710025179351)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 56924943)) (leaf 4522493))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 140204578889967)) (leaf 140204444672231)) (.fork (leaf 138003407855771) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4407683)) (leaf 99509627953173)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 119311441666201)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 46574649350)) (leaf 129207851311203)) (.fork (leaf 16079734143533146123) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1109252612881106658073752371264)) (leaf 4407743)) (.fork (leaf 15940171481205268579) (leaf 42414448713))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4440501)) (leaf 58384669)) (.fork (leaf 80823433846787) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4243797)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 4587973) (leaf 106115557138605)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 119311441764563)) (leaf 4522491)) (.fork (leaf 1005271995260933923337441165334) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 58384687)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 457201197817) (leaf 123709085573321)) (leaf 53002939))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 625)) (leaf 4596271)) (.fork (leaf 83022322917507) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4571565)) (leaf 135805189939383)) (.fork (.fork (leaf 72022507954179) (leaf 125909316690019)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4227393) (leaf 4522453)) (leaf 85214231765019)) (.fork (leaf 437334549187) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 16084238292916330507)) (leaf 4555181)) (.fork (leaf 61029808365639) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 122) (leaf 4407755)) (leaf 123710025162911)) (.fork (leaf 665) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 131404458745903)) (leaf 35736342732817)) (.fork (.fork (leaf 123709622493337) (leaf 140202699514015)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4243717)) (leaf 4473241)) (.fork (leaf 129207986053219) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 138004750229731)) (leaf 57088803)) (.fork (.fork (leaf 99515801968661) (leaf 585)) (leaf 54172095))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4538831)) (leaf 671)) (.fork (leaf 4506001) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1138976170883411369896697168012)) (leaf 66528440279095)) (.fork (.fork (leaf 62125695672361) (leaf 4489631)) (leaf 4276563))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 1218209169838954549289179250796)) (leaf 30238650343447)) (.fork (leaf 100617059360903) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 78624276406403)) (leaf 16480616639220310139)) (.fork (leaf 35737416622125) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 65427854876743)) (leaf 54680061)) (.fork (leaf 4538783) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 134702322327605)) (leaf 4309317)) (.fork (.fork (leaf 140202833862871) (leaf 58039191)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 139103322218709)) (leaf 53330676293649)) (.fork (leaf 99509359501333) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 42280214599)) (leaf 55253571)) (.fork (.fork (leaf 575) (leaf 106115288703129)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 62126769446957)) (leaf 96218475782191)) (.fork (leaf 64327403610181) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1005271996146404661023355322390)) (leaf 457066963705)) (.fork (.fork (leaf 42334217707533) (leaf 70927023824991)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4325757) (leaf 438945358537)) (leaf 53942691)) (.fork (leaf 138004481728715) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 441898509007)) (leaf 439079592649)) (.fork (leaf 53330676293663) (leaf 54729219))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 137996964618331)) (leaf 1129071441495734758279361364040)) (.fork (leaf 635) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 138001528610971)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 56548065) (leaf 18144022454287)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 470893077275) (leaf 35738356146207)) (leaf 931005867666333555936184696888)) (.fork (leaf 1158785629363652716749034520660) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 931005867666333557035696324664)) (leaf 44532435656719)) (.fork (.fork (leaf 4243795) (leaf 4456849)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4571575)) (leaf 139105067180253)) (.fork (leaf 105015105871919) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 29139004497941)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 113811198697607) (leaf 4309321)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 72019286745091)) (leaf 137996964552795)) (.fork (leaf 67623924883483) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 451026428647)) (leaf 4276521)) (.fork (leaf 443643552467) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53025075)) (leaf 119311307415701)) (.fork (leaf 132507057627309) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 137997233119339)) (leaf 4309265)) (.fork (.fork (leaf 442301211343) (leaf 62125695688749)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4473337)) (leaf 4260177)) (.fork (leaf 58022805) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 54712833)) (leaf 54430456635395)) (.fork (.fork (leaf 4334095) (leaf 56515293)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 114912724066501)) (leaf 250)) (.fork (leaf 4211023) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 96216999387271)) (leaf 124801482793059)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 120406926254107)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 70926621139061)) (leaf 58383297)) (.fork (leaf 52212482138) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 478275953455)) (leaf 87420906365063)) (.fork (.fork (leaf 44) (leaf 140204577906811)) (leaf 4424141))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 30239724216359)) (leaf 57731273269289)) (.fork (leaf 1163737994057491022556762914902) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4407687)) (leaf 4522421)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4555261)) (leaf 4243821))) (.fork (.fork (.fork (leaf 4506029) (leaf 35736342749209)) (leaf 822024830477183337389646970892)) (.fork (leaf 4456905) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 121509793800333)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4530727) (leaf 980510172086854270676569718796)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 43756789853) (leaf 16084304263614980227)) (leaf 70926889394241)) (.fork (leaf 130) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1084492905179650891422031331382)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 53205321) (leaf 118207768879239)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4588005) (leaf 4489713)) (leaf 861672762837928402911926845468)) (.fork (leaf 105015642808479) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 57809787)) (leaf 4325749)) (.fork (leaf 4571549) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 55220799) (leaf 72018481422339)) (leaf 87421577486363)) (.fork (leaf 970605443289509498214958530568) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 124808731320451)) (leaf 138004481663099)) (.fork (.fork (leaf 118208171532423) (leaf 141302345474265)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 673) (leaf 65427989127267)) (leaf 51944013910)) (.fork (leaf 122609976598687) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1158785629216065251710269030484)) (leaf 4440531)) (.fork (.fork (leaf 53795217) (leaf 127005338427527)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53221707)) (leaf 599)) (.fork (leaf 4424129) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 96210421899279)) (leaf 141304358985975)) (.fork (.fork (leaf 4292909) (leaf 836910939368709853920291733522)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4260137) (leaf 55630449)) (leaf 4210959)) (.fork (leaf 4407711) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 101717107974297)) (leaf 1084509830362490931464203714614)) (.fork (leaf 55269957) (leaf 4473289))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1109271653573455062323789299776)) (leaf 4456945)) (.fork (leaf 1059748007188411278803332268172) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 26941189365801)) (leaf 141304358772929)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 138005287166179)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 70926621089889)) (leaf 140200686117039)) (.fork (leaf 123709085556881) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 140200686117023)) (leaf 66526426865737)) (.fork (.fork (leaf 127008828317795) (leaf 62129722695761)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 101716973740085) (leaf 4366867)) (leaf 53331750412365)) (.fork (leaf 4276533) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 123709622395033)) (leaf 57645927)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 99517815234611)) (leaf 4325717))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 127008827564131)) (leaf 42336097181701)) (.fork (leaf 70927023611969) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 466060649233)) (leaf 45631544647683)) (.fork (leaf 68727060930605) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 117110136348821)) (leaf 4301323)) (.fork (leaf 123709622493385) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 226)) (leaf 54532587)) (.fork (.fork (leaf 4440533) (leaf 1010224360840251973481320742936)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 139105067032699)) (leaf 72022507970563)) (.fork (leaf 53823291506) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 141303956283609)) (leaf 137997233119347)) (.fork (.fork (leaf 4473239) (leaf 732911281978543932467369508872)) (leaf 4473223))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 42334217674757)) (leaf 1153833264669796396540917596242)) (.fork (leaf 101716972740661) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 475188568873)) (leaf 70926621122649)) (.fork (.fork (leaf 58384665) (leaf 4374849)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1257824460501553204927940493436)) (leaf 70927023743073)) (.fork (leaf 110511187435657) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 85214097530899)) (leaf 58006419)) (.fork (leaf 117111747322053) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384741) (leaf 4563499)) (leaf 31339772813337)) (.fork (leaf 136905372803273) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 467671458581)) (leaf 434515632827)) (.fork (.fork (leaf 67626206978075) (leaf 66524279119897)) (leaf 56351433))) (.fork (.fork (.fork (leaf 455724622579) (leaf 57072417)) (leaf 138004616012003)) (.fork (leaf 4325697) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 128107668971721)) (leaf 4522397)) (.fork (.fork (leaf 464852542219) (leaf 4243805)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 445120127705)) (leaf 871577492225609516479488393296)) (.fork (leaf 4473315) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 119310501748873)) (leaf 4506061)) (.fork (.fork (leaf 141304224751841) (leaf 1228113899115955198962762645616)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4211019)) (leaf 56892171)) (.fork (leaf 4473335) (leaf 16512158879041937563)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4473305)) (leaf 955748349207967563039883952259)) (.fork (leaf 141304358969569) (leaf 65426781003799))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 125908377215173)) (leaf 4522465)) (.fork (leaf 1228113899115955198964373258352) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 116008879808643)) (leaf 4210967)) (.fork (.fork (leaf 31339772813353) (leaf 124806046703747)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 53332690001999)) (leaf 436126442177)) (.fork (leaf 57613155) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 100615985504407)) (leaf 98416693764227)) (.fork (.fork (leaf 57662313) (leaf 458677773053)) (leaf 4456919))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 141304224686305)) (leaf 112707257376845)) (.fork (leaf 55073325) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53689057392)) (leaf 4407703)) (.fork (.fork (leaf 453979579121) (leaf 1158785629363652716749034913876)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 970595771292620742025836265480)) (leaf 111610833232003)) (.fork (leaf 4260169) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 95118293082253)) (leaf 114912455172233)) (.fork (leaf 53008689) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 49796268086) (leaf 55040553)) (leaf 89620063739907)) (.fork (leaf 455456154355) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 460154348287)) (leaf 68726792233005)) (.fork (.fork (leaf 120407060602907) (leaf 4465183)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4506097) (leaf 45099130993)) (leaf 114912858317001)) (.fork (leaf 4588027) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 123709085573325)) (leaf 56171187)) (.fork (.fork (leaf 137997233119323) (leaf 4407779)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4538779) (leaf 15971647750865510403)) (leaf 4440493)) (.fork (leaf 121506572230797) (leaf 124801751228515))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 56695539)) (leaf 132507192058031)) (.fork (.fork (leaf 106115691372719) (leaf 62129856897071)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4407727) (leaf 123709085556937)) (leaf 1148876064014398190837610709072)) (.fork (leaf 655) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 990405230067978467210733617168)) (leaf 4588001)) (.fork (leaf 45636067449) (leaf 4243789))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 4505991)) (leaf 4309293)) (.fork (leaf 16516663028425121947) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1247918824308831417896466317432)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4588021) (leaf 128107668906183)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 26)) (leaf 4407719)) (.fork (leaf 135804653084887) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 132506252353741)) (leaf 54876693)) (.fork (.fork (leaf 96214716899367) (leaf 1105924)) (leaf 5021748))) (.fork (.fork (.fork (leaf 56367819) (leaf 4555237)) (leaf 139105067163771)) (.fork (leaf 99517816021045) (leaf 138004481400955))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1143923699357457876775989264462)) (leaf 96217938911367)) (.fork (.fork (leaf 123709085573265) (leaf 29139004465157)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 4424173) (leaf 76424849481731)) (leaf 105015105904687)) (.fork (leaf 95117218521101) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 140204578824415)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 95115071037453) (leaf 4555257)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 139104664461493)) (leaf 25839664226311)) (.fork (leaf 4506055) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 911196409186092210184164016176)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4424177) (leaf 119311441272983)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 911196409186092210183895384112)) (leaf 123709622509769)) (.fork (leaf 464449839883) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 141303956250849)) (leaf 35736342749201)) (.fork (.fork (leaf 140203907735727) (leaf 4473333)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4407775) (leaf 461630923525)) (leaf 56138415)) (.fork (leaf 4555201) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 66524816023605)) (leaf 53778831)) (.fork (.fork (leaf 21441483431939) (leaf 437468783299)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 119311307448473)) (leaf 4596271)) (.fork (leaf 132505178595533) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 39058595863)) (leaf 53332555767885)) (.fork (leaf 4374789) (leaf 58384695))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4587987)) (leaf 46440415236)) (.fork (leaf 713101822022495500225963294736) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 50467438656)) (leaf 134705007239381)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 53331750412305)) (leaf 57269049))) (.fork (.fork (.fork (leaf 54139323) (leaf 85222151577731)) (leaf 629)) (.fork (leaf 123709890896077) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56629748359175)) (leaf 57731273482279)) (.fork (.fork (leaf 4587981) (leaf 70926889590881)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 476933612333) (leaf 67627817787491)) (leaf 18144022437905)) (.fork (leaf 46734143692805) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 693292364427837482149534138376)) (leaf 62129453998121)) (.fork (.fork (leaf 47834058006599) (leaf 130304812884013)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 58384681) (leaf 66524279136309)) (leaf 67624193450011)) (.fork (leaf 141303956250817) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 43891023967)) (leaf 35737953542169)) (.fork (leaf 1079557465668652625655670014100) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4571585) (leaf 133606435217507)) (leaf 67626341195803)) (.fork (leaf 52883652708) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 70926084087873)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 53332555702301)) (leaf 4506063))) (.fork (.fork (.fork (leaf 53598585) (leaf 57730333745221)) (leaf 1188499817268446144018875940960)) (.fork (leaf 58384693) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1188499817268455151218130681952)) (leaf 85216110796811)) (.fork (.fork (leaf 54909465) (leaf 47832447000599)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4440523) (leaf 96211495673871)) (leaf 473980461859)) (.fork (leaf 70926084153425) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4424137)) (leaf 4497955)) (.fork (.fork (leaf 461496689413) (leaf 89619258433539)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4538849)) (leaf 990414901474535384244131266576)) (.fork (leaf 458543538941) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 881482221023039860632889884708)) (leaf 46843117578)) (.fork (leaf 56187573) (leaf 53401953))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 5021876)) (leaf 72018749874179)) (.fork (leaf 1129071441495703231432567619656) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 140204578791547)) (leaf 114912858284177)) (.fork (.fork (leaf 66527500754985) (leaf 4366867)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 460020114175) (leaf 688339999733990172990103502854)) (leaf 1158785629363639204299945443412)) (.fork (leaf 641) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 72019286777859)) (leaf 98)) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 931005867666333557036501762104)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 54352341) (leaf 767577834835439091427274276902)) (leaf 61029942616163)) (.fork (leaf 59928820162629) (leaf 886434585716887172541300916262))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 846815668756404478836625522758)) (leaf 58186665)) (.fork (.fork (leaf 130303739125805) (leaf 132506252353737)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4563499) (leaf 53286355050)) (leaf 136905372803301)) (.fork (leaf 68727597867061) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 132506789388489)) (leaf 4440573)) (.fork (leaf 50601672770) (leaf 4440451))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4522395)) (leaf 53582199)) (.fork (leaf 35738356211759) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 48933972287513)) (leaf 132507192074449)) (.fork (.fork (leaf 107211712913411) (leaf 53762445)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 131403384938543)) (leaf 461765157637)) (.fork (leaf 114908697059465) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4522393)) (leaf 4309253)) (.fork (.fork (leaf 64328477483107) (leaf 138003542139035)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53331750395921)) (leaf 4505997)) (.fork (leaf 101716973494325) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4391285)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 123709622509781) (leaf 57432909)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 87421577420827)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58399683) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4506059)) (leaf 4440557)) (.fork (leaf 4407767) (leaf 4440517))) (.fork (.fork (.fork (leaf 57056031) (leaf 4243781)) (leaf 732911280207620468745741565960)) (.fork (leaf 57449295) (leaf 1168690358751333830316596068440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 69825498701903)) (leaf 55401045)) (.fork (.fork (leaf 53565813) (leaf 4268551)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 109411541508227)) (leaf 130306960629957)) (.fork (leaf 136904298930329) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4440541)) (leaf 40669405231)) (.fork (.fork (leaf 99509896388629) (leaf 657)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4292993)) (leaf 53332287332425)) (.fork (leaf 4497955) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 455858856691)) (leaf 645)) (.fork (.fork (leaf 4571573) (leaf 62129454243913)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1138976170440675999679115264076)) (leaf 56628003282983)) (.fork (leaf 4538777) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 62129856716879)) (leaf 4342049)) (.fork (leaf 911196409186092210184164016208) (leaf 4374825))) (.fork (.fork (.fork (leaf 4506083) (leaf 1247920940039705221737177874552)) (leaf 16476099295160590435)) (.fork (leaf 35737953558581) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 679)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4506057)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 123710025179345)) (leaf 62128917192777)) (.fork (leaf 70927023825015) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53331750363153)) (leaf 138001394393243)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 55089711)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 649)) (leaf 4473301)) (.fork (leaf 48934106505241) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4292929)) (leaf 464718308107)) (.fork (.fork (leaf 44535388905489) (leaf 132507057823917)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4440571)) (leaf 4456953)) (.fork (leaf 112711552868493) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 1148880900271092483464258715728)) (leaf 114912724066449)) (.fork (leaf 44535523123217) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 44964896879) (leaf 53332287234073)) (leaf 4268551)) (.fork (leaf 86322065793051) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33761588be30cc5336e3608cd5843e3366450826313fa335c66c8acd15a6335266cccd905b61e84450834d04c629240418bb509ed336607b84a5124232ac5658975175a2ebc27b8a490d1a0d343d04cd7959e2b5466aca87195625d4669c8251241334618183d108e5333e1218816999b2b4456b87770381332e1858c8b068533263318afb0561331e5688ad7150e32ac4ba805d12422094662c42b09ed33064fb8cc099871a1c660c7bd088932fe65f8afb16020ac45f28a48997f198c5f18bed05622bf45244cbd98f6320c65dc45917161f4a65ccb8d172a32de22c8c790fa532d665a8c4118f6253c5c78458996b0c2c5ab8b8d129e31f422c4cb396a60c2c6208b51129d32c650e8caf936232b654a836e99571c4c2f34ca98e42160a653c8c70b0532960ce8582994726d42c14ca18c7e160a64fc2850b0532763e585829937114c2c14c998b7a160a64bc0330b05325652c8582992709442c14c918b061e1c0e64c8f8b06104c0e64c8d8b0601ac0e64c8b8b0627940e64c898b0619d40e64c878b060b140e64c858b06203c0e64c838b0612440e64c818b06039c0e64c7f8b06242c0e64c7d8b06161c0e64c7b8b0607440e64c798b060e940e64c778b0611c44054c758b0603044054c738b0628cc4054c718b061b144054c6f8bc219c2636c2390ce131ae3b7867098d30ff43384c6780a619c2632ca7f0ce1318e40587070b053186405835d0b05317e40588ad0b053176405852b0b05316e108880a98b300e44054c5794c2202a62ac8991015314e4f8880a98a319fc4054c4f9032202a626c4991015312e3a8880a9893202c1cc848e988f202c47c848e988b202c2ba848e9887202c0e1848e9883202c4eb848e987f202c333848e987b202c159848e9877202c3fe848e9873202c242848e986f202c06a848e986b202c526848e9867202c36d848e9863202c196848e985f202c440848e985b160c0f480e49857160c1da80e49853160c00980e4984f160c55780e4984b202c40983a29847202c24a83a29843202c07583a2983f202c48883a2983b28343384c1b81ca1a942c14c1981ca0be42c14c1781ca20f42c14c1581ca12fc2c14c1387a619c2608c67100620b0a607c67114ae0b0a606c671049e0b0a605c6710f0a0b0a604c3a3014e202a603c3a31436202a602c3a30d62202a601c3a30602202a600c61501c92ffe1dd80e497fb00640724bfb88fa03925fcc0e5019a241a5fbc0e51486241a5fac0e5064a241a5f9c0e509e2241a5f8c0e50292241a5f7c0e512de241a5f6c0e50bc6241a5f5c0e50476241a5f4c0e50ee2241a5f3c0e507fe241a5f2c0e500aa241a5f1c0e51502241a5f0c0e510360e8a5efc0e509360e8a5eec0e501e20e8a5edc0e5122e0e8a5ecc7350ce12f5e1bf867097ab236c3384bd38746156c0724bd1874606a40724bcf874627040724bcd874619340724bcb923e0e8a5e4c01507452f1e55883a2978b1d141d14bc3871a0e8a5e0c8ed07452efe1d1814500012ef61d1896900012eee1d185db00012ee61d1822f00012ede1d1876500012ed61d183f500012ece1d1804d00012ec61d18a7700012ebe1d1870300012eb61d1835900012eae52e81cc97530cfc0e64ba7839a2b0c2c14ba5839a1d5c2c14ba3839a24042c14ba1839a15f42c14b9f839a071c2c14b9d839a27742c14b9b839a19ac2c14b99839a0aec2c14b97839a200c2c14b95839a122c2c14b93839a03742c14b91839a29442c14b8f839a1b8c2c14b8d839a0cd42c14b8b839a22242c14b89839a14842474b87839a05d42474b85839a265c2474b8388760b0a5c0c09305852dfe34e82c296fb0bcc1614b7b891e042c0e64b79891e16940e64b7780ea123a5bac9ed091d2dce33e848e96e30b342474b6f902a123a5b6c497091d2dae076848e96d3244c2474b678b1e123a5b2c571091d2d8e0df848e96c319842474b5f855e123a5aec7f9091d2d6e247897310152d6624785e510152d5e247871110152d5624788b510152d4e247853510152d46247818d10152d3e24787bb10152d36247844310152d2e0e6813f120d2d260e685d7120d2d1e0e6822b120d2d16247866500012d0e247848300012d0655082c2967f241c1be81cc967b241c46c81cc9677241c2ab81cc9673241c0d281cc966f05fc1614b35933a0b0a599c61d05852cc613682c2965f1eb41614b2d886a0b0a595ca0305852ca634c82c2964f0bb41614b2590660b0a591c2c300da19c2590c67705852c7e16182c70ce12c7616185890ce12c6e16181d30ce12c6623482c2962f03244834b15947a241a589c6d1120d2c463828906961f241c21c80e4961b241c04880e49617241c50280e49613241c17880e4960f241c25b80e4960b241c49a80e49607241c0fc80e49603241c00f80e495ff241c39280e495fb241c46580e495f7241c2a680e495f3241c279800095ef241c4b8800095eb0b0c1a3867095e7059c1614af193160b0a577c25d05852bb63cc82c295d710841614ae980021a0c4834ae780020b544834ae584ce0002571c01b00012b86000894707452b7e00085b907452b76000802f07452b6e00086e907452b66000888f07452b5e000850b07452b56000897d07452b4e00085f707452b46000824d07452b3e000841107452b36000806907452b2e00089e30745) (q (ReplayFast.packedGroup 6 0xe446cb8d8f1a6618d402f8151090e15e448c879715a230d416785c5016e234449c87b915062cf459c8d19148a374423f856b0c0e1004495849d134e1ea41cd815f0ec61ffc68a8a3511062aa420584cb0d6614e431d80b30a860cdc6978d450729385e1a18c870fa6373c461863b066e132c4258aa9016628d43b187a9125615ac36a84010c56269c25d815f0e5a34543eb8d2f02563514303849d07361ffc441840b0a720e52676c49d0eaa076a673cce705622f8c5f28be70cc633b45244ce799aa339c39b8a4917da198a58ac189162a09e270acd191b5201cc6858d1502bd384e65a8a489c0b381459283949c2335946368bd71825383e6d38c1d157a0eb451d82a30b76001c6f54e0d975a13da705c5cf0fbe0ac2704cdb70596259c6af815a9c0f343c5788d190ae6342a702cd191a6235e41ca81db138617ba701caf11a32182c3cf80770ff615cc6878d0a9c030e9c0a7897699af371c4cd865d14d5331656c8cc519ad32fe1c086f707ca173c51787df0e6e32fa6f9cda71be537fe37081c49bfb2ecc5dc8ce09bf7272c0f04df997ae0ccc6fc8de713b137e65eb8c6f09420ccc4364df797ae308c60f89d91bce257a6fac851146137ce0c588f49be304ec27285ea9bdf07b44948a3b0ef214da6f6c3c1089137ae47a8547182537a64e583a69bcf28c44288abc9bcb159c2c84de386463786428820a9bbf1b4c1cf800c99d70eb4272800695fb2bec57e866314921cdc6754ddd945e173a580c117070233543ef855d0e6e173c262866303822c045d88a4919c232d653382629a0b2ec45db8ce09997332c682880b046a123a682cd050b0613b40e64d05891e1a7c0e64ccb9996341424782f5039934162c188790399332e40585df091d33fe67f8ccb1bb611cc1148cff1a0a373c5a8894f1862310c64783431722375467a856b0daa100431584bb0e5a1f5c0958b55059d332e6658c41191e0c2c5ce83429997253c5ab8ba1199533d630b8cf49a0b34146428c8f0fa62e641a14d05929e2e5c5d087d3190e0d0a6edcddb0e7a132c5ab8b971a0a0c0c1e88cb5061618ec6418dd69bb7253c6208c7d190a376c6e787d317162e546ec4ddb8e7a132c140863b06060f4465a4dd988b20c2c656830307a1375e6e787d299ff33fc5a8894e99ff05e46188c4316aa0b3c09587d70e5a12ec315840108fe33fc1c84dd585020c0c1e8847307de175451a894f155231f46e9c4cb0c7611626e8c215016e234449c87b9150629142b5861719fa12b41c8847f080218ac25d872d0fae04ac5aa82ce9b9f2a5438e4cad995a065a657ccaf0151336e46e8cda99ab02f466a4cd992ba33626e6c09d1421372e35482fa9b9320fc2604dc7822624ea6e2c5ad03fd370e1e680249b832a7c3984dbf86f6235a6dec555034536ee4df86489b730a443ed4db788be02ea6daca290d7936ce18788649b6313540984daf87ba00f26d6ca650de936ae1a4889c9b53145c0b44da7931a18226d2c2610f35368e212807c9b43164c0f34d9f955a1d026cec38911cd366e4e486569b330a743f54d978ac233026cac1af1981364e4e38cc09b23194c6604d8f853233026c6c7e51981362e38986009b131c4c3c64d87998211043384d859982026c3384c1d983a33026c1c5a9198136060118cc09aff2a746604d7d86f233026bdc8d3198135e60d08cc09aef0b5c6604d75998220746614d73998203cc6614d71998207946614d6f99820ebc6614d6d9982003c6614d6b99821cfc6614d6999820e1c6614d67998223946614d6599821f1c3384d638e2601ea6b0c9f31981357e3408cc09abb0b446604d5b8e262a8a6acc71312b5355e38983e29aab1c4c01f4d538e2613ac1d14d518ebe330a6a7ca69198535361a78cc29a97330c01382c296832d046614d4999861ccc1614d479456330a6a2c6bf1985350e1888cc29a83219c6614d3f89ae330a69ec133198534ee4ab8cc29a73172c6614d378436330a69ac3df198534ce6608743198534c6660838b198534be4748cc29a5b330c2b28cc09a57330c14f8cc09a53330c3f68cc09a4f330423a8cc29a4b330c0638cc09a47330c51c8cc09a43330c3658cc09a3f330c18e8cc09a3b330c5398cc09a37330c14a82c29a33330c3f082c296332c646614d1799860ab46604d158902330a689c0d1198534465238cc29a1f0ca46614d0d90fa330a685c71303e1342651486bd01bd341e42f8b55059d34166568a9505021c740cb8b8f172e32da677c00d1a070e7c2964cb1996232b454a802d0b6e0c0c1858281032e1c7465c4d019886340436a856b19fa311c2ea84731a0632b454a8cb1188e30d4140819719de1c741a18cb908fe0c2c1c885b7053604f40bc8cfe9a070c0c1e88b53061534065a8894e99ff1a4c6794cfd986a185c67a4cfb995a2a540cb830307a211cc2ea8cf70ad621ec52289d1068633e464387630fa628d438e8aa90c76132a67ccc370f52040c6794cf78c2e30dc67ac82b19e72d341eb4cf195a22b5c56d8add0eed33be6568a9517322e4414081970e3a32da676cce10e6e098c675ca2f19d3173c5334ce799aa0e0405e87df0e6e173c3318a6717de33961318ce099c7272432b82b499c327f46708acb159a25d427b808309493386655892101ee2094041897515a613da66fccad152a0a040cb871d1979) (ReplayFast.packedGroup 6 0x397e17e87369c0f322c703830a9cbb14bc25d4e3f9aca365c4678e3e9bc71cb46f14e5b854628fa72ccdcf0baa395e31d847309961cf272ac7630f51394e23985d49ca3361c4a54e4f87820bba726c15100be26aa708cda31c21392e5228a829c23109c3ce8cc30282330266fcab505ca376e0bc8ddb053632c60168cb119be0c0a724c72d0fad38d639684011bff18ac25d4e4199ea23cc01b4de3851a01da657c3d1195e02ca6f5c9cb10e138262b387089c7b296c6ba86ec9c2b1ffc4414e05890e054402f4e39878205ea703cc7f191e1164668c94f195a33442ea4be197c230946158c7503a938ee08189d09c6f1efc06c85ed1511380e415856a9bb708a409e8ddb08e538fe03c8a791c7e1e4a714cc5f0771391e6e384a89c672a1c4ba4e2f9882332c4a74e2782be01dc4d3845d1c3b24e44684cff9606198c67f8607093a0e6c3ff88830816063c5d18b9f17362e4c5848b0715fe2fac5fb8c27185230ac6168c7f190e322c64782b109ee11643e9830b129e3354327868d1b9e387439b81370c7610041f284cb0c56264c55484bb198e28d439687630f5224ac7138bbf1bfa098c53385cf0fbe00a450a81c09c4f0b3c71380290fbe173c66c8a6704c618346708bb103820bf431a853900be054424385790eaa24643cb89890b8a02dc14688d1153624e441d87b9134e2a0c43d89d111e607bc081808900920c6c0618385128a212c3e488c302ae38bc7198e471c5214245438d1916722cfc5758b211646241444681570f06019c7018509150e346459c8b3f15d62c8407181570f06019c71b8a8715d6366c6d98e3b00c2095443081889c7736cc5758d9b00ee062471d8da7183a2bac68c8e070ae61fec6858d7f1a2e34540af8d971c7215cc6d983d51c62282412a86950efe00da71cc0b306ae050c32f8e39067938ee3c883671c7538de71b8dc716462a1c5758d9b1aca34646d688cf1c0a385471e8477017e258c27083510b360b8453882791a1600dc4ca8d150ff6057c0b78d9712ce3822702cdad150e34647028deb08ee1b4c1ca855f0bde349c6a28d431a1602cc3fd8da90d9a05bc53c4e379c6e01da701c85b16fe1e447028a7b1b4e30745758d19167e2cec70a8e0308ee16fc6f18d0b1c8213843618a31064228ec224874b11ea12c4416827b03b600ac0fa886102320952701ca7b1b4e30746cd8ab9017e197c2708dcd1b662c740c48a5f10c201dc29d82549c53205c5438d191c860e52723cc8f1746253c5cd8b9316122e7c645830b1c3a10044d38c7f08b2321c3e98dcf0c76132c5548a350ec61ea449587b9150621ec47989d103de022402480c306360e144a287c91186040c03381570a12038c7178e33120a2a1c68c8b3f16721b5c4218e47150e34646168c27167e2ce46368bd71c522bc47018b2116fe216c3708dff157a28ec5188e1510d938a65eb8c6d150e30b461388431c522a1c68c860b00ee0e542af8e349c5338a442d8a7b1c9228c43f18a3b13962af43a584cd038a36cc19984ff006e01dc52f8b1d1b9a20dc40b8c1d1c0a38442a3856e9c932f5c63685d1044636cc19984ff0e2e36a4039803700ee09540af8a5f0c06167c3134e478f222bc45908b2316fe216c7238a8715e22af451d87931c6e01dc42d88cf1aca2d6468c8e1700f236a44f5815f1a2a342a723ca871c0638dc03b84890cd1391668c8d3d16db2a2c5b685ee9c87157c69e85ee9c832bac6cd8db3031209e44308255117614ec01b8077132a0e5c3fd815f1b2e357c2874de39a2e34540af8d970a1d38267048de314f138fe42883229c7b35945ac8a8704b2385c03c4deb9b4e307410089491572356c6f54e3b90c2095271ccde10e9538de5438d19072a157c71a4e2997ae30b46138e289c6b170c3be4e33964a0e52718cdad0ae6180c3da4e1b87aa386a717cb4d07ad38b61cf89629c57139409d4dff97ae37fa714c6e10ba2379c0e24e2797362c244228a150c6a017c0a884870af224643cb85c5016e234449c87b9150633ec0e04cff96122c147118dd1068633fc10a80b711a224e43dc8a8310f627445d18b091c4637441a18c8f129e2e7c645830b172631fc22c8b9b190e1f4c6e7863b09962aa451a87630f52040c6798ba3173e2e6c5c98b09160e2bfc6188c33186a253c1858e1d080218ac25d872d0fae04ac1678cc713260f9409b864f05622fac1a18dd10baa3754713847299ff2fd45244e239c4611cc11485d519fd388e5cf8b9b17261cf42658e2317462e6c5c98e271ba9388e1858c7b1906388a713cdcf07a21f4c1818c79195a1162712cc811912388e22c87d31b9e18ea710c9190af2121c0a8805f0c6a0bf4673cb0516062bfc6734e1f974a106270ec6d50ad624ac3d48763146a2aa42658e1d0fa6373c6ea863b0c2e11642568c7f072211fc1a14b1d924e2c7416f4e1d98f2321c22c8343195a11fc181839107a212b423985d50c2d386e1d080e300c62dd404a4e199aca30dc61a83930e960c8451d88750b76354c5e68bd11825385e5cf8c3306162e8c618894f0c6a017c0a884870af224643cb8ad1186a0b3c2e280b711a224e43dc8a8310f627440f7808900920c6c1c289451726364c22c87c91b2e363c6998b9b167a2ce45848d191c2e2e8c618894f173e30cc1858b931b261164656830307a211cc2ea8617095a))) (q (ReplayFast.packedGroup 6 0x33de59c8b3f164210544c08305136621844b583e91cae184a65fcd19150a287c3c48b39167e2c82664c0b70b8938c66d1898e999f2b445678ee7175e2ec45d98a4903820b3c26287bf151217b406c89db03c6107c1ed86bb0aa2169c755c0990e1615cc68c8ad116722cec59f8b9317362e7c59084150f12094c2fd89810a120c1450f8451050626cc7178e6312d613e41ad8621020a0ec41f48cfd0996342c0b28e711a4e3454169856b157e0adc36e877b117202847798343064e29144798a830f7209dc49c815f11a202dc7558817199e14746e680370b2a158c2918e571c620f5452f87ae99b737343d74cd599aa0ac2580cd9f04e93c1e5ac8d191a523c1a672cdcb0a7a2da438c4bf7822e0e04233813717ee33945d881c117ee2fd45f98beb098a2c0466d8cc899cb32fc6724ef397e62c0c67f82030cc533ce5df8cf1059e33cc0958b9117321f5c7798cf71dfa2d443e98dcf16a632ca779cef30e593bb65d881e313b6339c06c8eed022d3c3e5eb8c690dc207141a88f0d9bd60782785cb0b04613a8e5c78b8d17163a8a76cca5f1db13c263db8d6f141533f65aa8cfc9dd3299c3064ee392f63b8c3c988510cf60c8c7744f0791ee349c0ec8d0b0a8a0b9a782ca1f0f122c82781c0871e0317cc27e4eff9a7a391412184fd0be621fa77acef513253bf667b8b5116a6334266ecbbf19e20b3c5d88b03160a2ce459d8cfb19ce2a0c08b87b90f7e24e454488d10bda02dc06c85c513b61e5c0f18cdd04b60e5440b8d3d199d3bee3dc89389df32c641224caf995e0c2a70eca450b8a2a0c05b87b91c393bde6438ad715be0b3c0e08e210f2e171405b88d112721ee45418a4516120d0a739cc49188a2e4c5cd8b9f1746398c1858e73129d3bd61f28a4899fb185c2568391019e08f40c382f7004219144a9885f0fae0b3c3968cfd1de712ec2b5862b0daa100265cc0f7094a24844ba8acb195533d66ea8cd11bad33ce5df8c3719e233cc167839102561f5c39684bb0c56100436a847f0ad60d0c67a8b51191d32f665c8cbc9de31e9c2014eef8b8a096a776c5ed15121efa775cb591a322a2c0a98a1f125a1d346858d2d11ed381670286349dd336b453c8bc70bb933765dd8a49176e2ec4670826314ce173c48c8579090e054402f89ab15fe045c1c08a2f0fbe1cdc66e4b6d96322db2773c55d19b6335466e4ee59632083c6a282449dc7359433d807899d330746d388f495fb2ecc71081c099f32efc6788cf9059e27441ed83270d761c2c2a880990b4d32de60e8da713a532b65cd8b93050232b46e78cb699f731145d1894f18922e7c1858b9b17262c2467d845918f231fc1a187d3148a373c2b58dd519ed32fe5fb8bf517e62fac1c08cbf15fa264c1588cc50fbe33a45244ee180c634a445e4cbb990e31fc1408cad1b9e32ea76fc4e507593b7602d88f10c313b6e2468d7113bd3b466d38d491da13b663e184a89daf215c33c81249dab371c63482a7011a29aa769cdc718d20a9c5008a6a9da3248c69f85e89bbf3b1c6ef8ce29bf70e9c6fd8ce29d9f366c59485c703113b364c488169d970a043594ec9983a197c0a588f49d8f307c61082329d8b0c8455d8c4a9d87367442e4ec1831e285275fcda7183a23d271ac39f1205341e1a18cdf047a061c17b80210c8a254c68387d71a0238d2668cc791906321422c8cd10615395e5688acd1cad38b671689029d7b0f041a94e8f83163a1a748cda7183a29c47478e909d77369c60e8533011a0a9c2b78a6b1d7338ac0034eb7898a336c3314eb584ea381e6818ab89ceb2d3473a4c8b9c5e2e2c6ea4c8f991e253c64585d51c0e11ca726c4871c9a0e5274fcda31d3d3ace1e080b89c0f321c7034eb19abe259c3514e079c0e2e2c5c687d30616373c72cc3d105020c0a703ce591c0d39c65a68617105639c41eb4eaf8996113c31d88c3197539de6d782369cfb2d4c5a68e7c9d4732247518e769d5b1ee40874eab842a262412d8e210b8a2ecc1674ea9854e1862753cdcd08c21eba752c92b0ad5389671284ca9d470c0c3e98dcf05013a2e6408e8b1ced3a1e60e8e869d43317c63186189d3f226c4314e879b4e23d2717ccbd08e60fbc2ea8a351c5e253c743830a99e730dc6ed8cf29d3b36dc5624e9b9552030a74cc56703ad3a5e67e856a9d2b37243e24e938c5620ec12a4e539ca6253a748ca710a6d3a3e700865e9d1b02cc22c8cad0d653a2e22c8cad06053a2667b856a9d0f2aa46428e8589961f4c741c8c3089d32f62a1828106061cf41e884cb0616113c31d88c3197939d62568ddb0c2e0f5c6188c331ce93a062708c1102712e266db8b88996332c432a4cdf99be0aaa6edcddb0d25398e2a18e629cdb39b44a24e719ce230cc73fca3515520c2a738c92b19ea1ea46188e709cfb30d46218c4707ae253c185810315521ea451a87629cf70b3c73cc5c50f2d39de6468c911ceb0c2c4a783d11ca539ce3b184cb155228d2738c763129d39be468845c9cdb1f4c735c8c30f912e265c28b8900052f866da8be09cd3127c31882189ccf0e7c3694e59972a2d5c63f8c87191e11643e98e59129d32e62a1844f0c76230c65c4e658996398e227863b118632da72bcdaf0ed938fe4f58e3e9ab72f346ad4dd59baa0c2c63d8e571c5d32ce6ea830b196631ec72bc5d51cae1162730c7e710b5) (q (ReplayFast.packedGroup 6 0x3fde19b8d2e9feb094c5904ff38a122c82785c5f51e153fc60338d0a9fdf05646494fed8676324a7f5c50d19253fa648a8c4a9fcf1a146bb4fe5884635da7f1c3ed1f393f865368f9c9fbf011c7ce4fdd83762fea7edc9cf17f53f660408ade9faf19646a94fd591c628d27e9ca6f0f513f460f789d09f9f234405b4fcd893a0e6a7e5c9190af13f2608b83809d1f119c09b4e6b9cd604840d84cab8a3632aa783c993195710ac6554cf597362e8c5cf8b9319e92e766e38b9c9bbf36b46ef4eeb9e0e3baa6fccd9b1bf137de6cd8df69d6b367c6ba8d711d6a3a3a76bcd9f1dad2c566cd8b149d63367c7584db99b72213a6dbcdb700053f1e6dd87ee9f8b371c5354fc39b8e1d827e0cdc70df93efe6e383ea9f7b37041b24fbb9b62131a7dccdb1108d3ede6d889409f6b367c5124fb39b760a827d8cdc309713ebe6cd85769f5b366c4ec4fab9b3619a27d4cd9b11f53e9e591896c9f4b370c3504fa39b662a427d0cdcd011d3e7e6dd82689b47368c0974f9d961a22927cdcd9b11613e666dc801c9f2f368c4aa4f959b46085a7c9cda30b913e466cf8856970b2e141124f8f9b6e143a7c6cd8503d93e2e6e588069f1336dc4494f879b6e056a7c2cdb706793e0e6e087149f03370445b4f7f9b3e10fa7becd9f012d3dee6e085369ef336e41e14f779b7207da7bacdad07ed3dce6d68a789ee336b41194f6f9b5a013a7b6cd9f0d453dae6d685dc95bf2b7c2514f699b962a3a7b3cb5b0f1d3d9660480c49ec7368c0b54f619b9a10da7afcdcb0cdd3d766e580e09eb7367c0924f599b8207f27abcdc10b553d566db81ce9ea736b404a4f519b5a10f27a7cdad14113d366d682729e9734cc4704f499b6211ba7a3cdc701f53d166e385989e8737344b24f419b821cba79fcdb305713cf66cd82789e7736cc2bd4f399b5a1ed279bcdc7104d3cd65ac88f69e67366c4d44f319b3614c2797cd9b0c593cb66cd8188974f2e9c42a4f2b9b6623fa794cdb10ca12de65bc87b29e4f359403c4f259b5a1d9a791cdc700893c866cd81c49e3f309c6de89909d7b2c3428a8d7f088e062c74788a51d7a0e4a73ecc1d1cf93c766148dbf0fb92d065978b6c9e172d047854e879afe3a1a763cdad1d8d3b266d38ec89c8b2cbc7224e3d9b6e38f276dcdcb1db5387e6cf8f089ac72f6c6b14d0b9a32342a6a5cd4b1c3d3b866e58ee09a5b36dc4848d2d0b092c766e38b1c9be730746f94f1b964a157c7724f199afe3a3a745cea31d15398e73184049e2f3c5c78c858307f6039278ccf19039a09c42c14f19920e2a640724f179e2e3c64483872901c93c660e686250b053c5e2c1876b01c93c566d6853f14be0252789cc1d1afe39f2788cdc706a132ce6e18a8a9dfb2c646a18a8a9993057c4d3893899ff139431b4de79bce3a0267ccdc310713bce6af8ef299cf2efc5d98ce705fa070267dcda310c538763708bd719c52b866d184d29ba3366c21782e90cd1388e634895e9dcf2ae4710c39f0fb13b4649e8b271da132ee4108e809ceb09ac1758e729973144c49c87730f7138ce6a983c110e92b4e6d881189c1b1a3416d84a51c1a2b4c5668e329c1b383465c4ec18ffe220c2058ec099bf08f466f80cf072239d41818cbb095a388430b4eed9dda07040f189db01b217b454487bf098a3b9a647cc8f1c463742656cc8f195a0c0c73a8bf5872211fa647cc8f17ea2c241a14cf397ea323e64780a10d5a063c20588830ffe0e6c24e860719e6070273cc70b1a0f02645d0c5a719fb154456bc6bb19a7334c20f8eed15ad323e45c877b0dba0adc55f82d302ca323c67e8ba11a0d38865d08342991f33f45a88c8e95af0704669841f03c6276c06c85ed15121efc2628ee699a700ec3cb83db19a5333666687970b8a2ef456b82ce999b33345d78e20999b2eec0e04cd399a633345688a871c41334e57e82ce997b1cf465e84ca9dcf2c0c57f8ee6996b32d473c8cd2996b2ee465a82ce99a7334c5d68e2099a72edc0e04cab99a632aa56dcadd026e119c1c082fd19992b7656e8ad795a22b5c56d8404996b2b4456b805c9d573aac65a8ae1159a39c2755cad91cc62922738ca8719c12bf65df8afc9cc7398c73880e513460e8a738ce71120e23340724e71800226ec1d14e639cc639c40008643074539c6483837501c9398e07281810745331e3208283110a3bd65928b19138634dc2f74add95b62b7477a8cc6999b2b6c56e8ccc9c5f370c18f88731071373e6e582be998b37f41318bbd17721bdc5338993198a292273ecda70cbd39ce5df8afd0f2e00ec35d85510b4e02643858beb16120d0c19389d11ce62d4473e84cb1b9e18ec5c984589ce72e6c3e94ccf984630845c8cdb10b613bce6db8c25183e050c6c888929ceb2d4c5a88e7497eb2fd45828ef314912e766cd800d12c619a4174804497432e845ce8b99172233d267bcba31b3632fc0c482790ae6346467b8ccf1a322b4459c8b3f19ce2c8408b85090f7e2a242f680d913b6078c20f8e7319ce045c3df8a890bda03644ed81e317362e7c68c8b39167e2c842848e2f1726398c2658e710ad62b445678e210f2e00ec35d85510b4e3aac5248bbd17ea0b3c70e83429ce707045df8e7319f60b3c67c8a8306861ee467f89390f2e23446644cff923215e4243815100be18d44228aa517762fcc5828cff1491) (ReplayFast.packedGroup 6 0x2e4c6e9510b813e3eb27f3cb051c1943566048c05023e2b82607cd8117fa2f8c5f48c99181e2c8c61390fb21fa36f45a88c491812300c6228c371b9a0d5c37f8697201e411c3a583230f82156486a8fe719d2147c49287a51a66222c28284b1105a442c7298e611d1244045a98e7f1d5e2cac64c8b231b7a309c4828ffb1ba6375c5cc83f91c963cdc7a38efb03061abc7378ead1ed62b4c2e08f1c9d5f150c757510b8e7a32f47fd8dd92213374c5ca8dd6a20f2d346ed510582ae3bd2881cfcb1c0a21145f18b03211934165d88eab1a0a2b3c56a8e56a20330dc30b90ff969a337a87ecb51188a30dc63a50fb961239e263ace5518e9432e0068d030ea640d46ae8be31602432c8794c75969a38ea6dacc751b6943e66198c411caa38ea87bd08714f63b625a4cd9700e616547c34b47968e2d247ac875b1ead43d68088cd917c6397a879cd5d1ed943c66628d05201943be72c8bb5976a3762876cecb1d1a2ed663c8dd69a0b2eec68250e7a1ce397a774cee9176a1b5c37b8170976b2ebc5da8ce0a1d7130c28a8fa919de2c02682ce131a094396872908ea197289c86550e982ee2c7c4cc50e7a13243965f18e0a9ccb150c73250e397ce2f947098e709c3736b470d4def961636146f74ee398da2d647714e919b823a4271fcb5918ca38fa783c05d09ee25d452483e51e0d32ae02e84f712ea1b5c0208caaa1c335246d383cf0bd13b666e38b7f1db13aee6e38eba99af319c66b4e51974a053c5118e509e9731c41cf8aa71e953e36585858d05c63e3286fcba510a2133c7284fa798ba21442778fa69ecb31dc42887e91ec94376585885112523e3279acd1b03963cd286dcba50156394286ccba50d6a394286bcc71040e3d2a86acc5d028e3e9a869cb0b10523e32868cb0b02023e32867cb0b09563e32784cd9f0f3e14547844ed3910e3b4a721cb19165a390a866cbdd1b3a0c32761cbdd1d85432e5ee8d9d02513a566398e94a19331cc6e48194a18f36ac610819ea18b2c6420650c396321df2860cb19151539de5748d99051d2d0e5a18da901dd2d2e5a58e76a17f2d1c6de8562a17b2d1c6de81b495ef367457b890ea177367457b8810a17335246d38406a16f2c6454550b5963217ba859cd491b4e090a858cd491b4e17a2615cc051b421e026dacdb51856162a857cda7183a15ba856cda7183a274a855cda5182e08fa854cda7183a06f2714cdc51c5130a66df8c290c95429e6df8c2908c530b66de8c2702d936be6118daf185a1fca57ccc231b5e30b41524b45968a36d457c8a529ab72bd427285af1ab5395e02e84f712ea1bdc7834d639a2e21443ca8d629a132d1457c8d089b1336a460f8d889b1736a460f8d8a96f72dec5a58e5696f32c8c2ff862316f12e1669985ff12c22e12852cd3310de2e12851cd3309c62e12793cb59029e261c79350a196b213943028f26a13f2d641cf82591e4d42765ac88510f263c9a84dcb5902c63c9a70ac3951c2a102c29c4e5f8382397c3314eb79d6e0702760cec1038142660e082fd0701425e0e084c50ab942560ed891911f9424e15887fb0c9e137266cc2b10ff61f7c66c50918562193c09b4e9b86163a6c42d4e599cb20c2a776c30b070a0c6a66fc3d7006e20ac4794ddb87ae00dc6ed87489c07380c1eb4e3b9c760f5a683c3430a26341c522805697eb0d0c2568bf49c97392c1a14e799cf20c9c1a14ba1974209dc0af4e5d82be337c72e4ead84aa3ab467e4eef859e205c7778eec9c930b3c724812aa11f198c08b8736a11b00a43314e6b88b202cc3e98e6b063539b673684589d0702cc3e98e8310953b2e76580b2a1171dcc28950898f2201dc6698a9b08b9421e3c88a9b016d2b5e56b83770f2139be03b8e6f19a532c64a7885b1962175272ace55129d42164a780490111420e01b84ad0e91420601b892b11e52c863d385fb1641342e3d384af1a1541fe3d3841ca0fb1e9c53e507b8f4e2212697c5f3076634ba83cc5f30cd941de2f982889927053c4488c929827053c2668c12a0eb053c3645073829e2b1a625c4e503be312a838c4e50246304a56fc4e513f62b7a6a9c4e50fe2354a837c4e501fd41b62728628a0d71394560506989ca23ba833c4e5078d41962728354a0c71394232506189ca11aa82fc39f0756312a82ec39f0d162b7a82dc39f06d541661cf88eaa0af0e7c145505581a6292a829c0d30dbd41465078528a09f283c36c504d941e0cc26bbc58d04be35da825c58d109a304a824c58d1379411e1e085f919253e761e083531f392fee1e087f717f541161e0882315bd410e1e08540a0830f040d3503f878203a281ec3c1139940ee1e08726a0730f0427a50378782141a81ac3c108b540ce35b8a20a0631adc1c1502f8d6e25aa816c6b7083540ae35b8552a0531adc40250278d6e1462812c6b70b41408e2ff80111a5d40862ff892d1a15407e2ff8aaaa03b17fc406501b8bfe0af280cc5ff0df5405e2ff89eea02b1fec1498314a0271fec23384dca0231fec5178cd89c1b292436b83e502e13ba652486d71dd23832807c85112fe324a806c8510016312a805c85113ea35da804c8510b76304a803c85105522fea802c8510d9e354a801c851113d400642884929fff21440db4ffd90a21bba5d3cac9174d352e0ae8d4a9ff71d646a54f6786823d9a7fcc5811ecd)))) (q (q (ReplayFast.packedGroup 6 0x21842a4908d1c162fac8aa91630efe2a347308ed923f5481e66b8e6116fe2c1459c92069a4b34946918ff299af473c6108c230cba3eec0c889ad1d3237ac8568cd7235d47668c68afb23b2474a8dcce2b237146266799188a41b46345528cc513fe167c8498ef322c93c367868f10a41746148495209a30a3852903c2411a323fca902cd3f2161480e01a90c0a3ff308460f91fe9e17309c7258f0aa4032fac8c4882117b2308c60f8cbb044625ec45d8b2323f6458c3b48a5f1c8d46ae8ab8c7516a2310c7298e61235643fa8c4cad7161246228ffc8731ee147f612380db22c647ec3b48ed89ff72f645f591f91b76167c7fd9164a39f47e457e91cf22b547ee5849136a39f29540ab916d239e339a5dace5906e6168c5da51f999ea3a5a8fbcd6d182545ee72c817d011a45ea8fac27b19d147ce72c86970c3645ea579ccc51d1e2bcc705515f8d2e457a8f8c17d011a39ca8f7c6031e2947b68488caaa3d7275460751e991e23eea8f3cc23183e31a44af91e5852e1f8c74c8deb215a20b47e251979bfe465c7e751e39dbe3ea28f0cd0321e5477e6c690de9ff735844fc8ffb1f1a13428eecde921a5476e4308f32a3b342347474d4d8d8e2e0c54b8d4c9ff7309460f8d611b223e226a6cd4d1ff547266a691c8a3af1aac26c8fad1f02379427d4af399562cdc0c98af2a3ab261412051d399562ca48e8caf3195538067008f80a39f2c9c70a8d3d224202b485851cd904232ec8e5d1bd052d47263918ffaa38f24140ab8e47050e430a8e2cd6101ea37ba8e1c8011bbf21cc1a58ddea383467404f81911bca3eb28ddd1bb1cb146fe2508feca37b3a647c68d6f1cf946ee219852522f546e62f58f80a36f42c44db8f9aa36b2f6441091692367418486751b1a15a0b648d7c5331ce546b621985251ce546ae4108bd918d245a414b87e31f1a37ac6ba8ed31ca239ca8d4cb29234f04b47cd51a599e6458a8d1c08d02fa0d5c8be5163a2c63ab28d0cc6f1ce5467e8ba8e14a33b3084611809f1e61388e5eb8c23183e1b84711519b82fa403a8c0cc6922712bf657e8ecd042a3f3c8c08efaa33346345528e8f21222f8c581908ca32f3a4c2648de2a32b351485b4ee79dce3e4a8c9cd0f1a272bc48a94f0b9b7a16547858d13174146468c69186a31f349c7f8518d977e45b4760518b9f9e46267258efaa30f2a9457f90909e6319747dd4b1b8a960f1449990ec9e5f3cbc58d8f3098ff31fc6438eae95e72bb479e4d0d9a1a2bcc78551859a86055c5928b6ca3072bfc5819114a2f745ec6ec517f998a37745df917ea3032c2478b8e4aa2ff397c57d8e8aa2fb3a34765917b9716375a8bccaa52126404c8bbcafb211945d65928efca2e72bcc51b8f0aa2e3375c6e9516f825a3cba8b6cfcd191f323c303516ba2c242328b4cc23183e31a4443886c99572ef46fe8bb31c1b38345678ad515b232aa8b3cb032119356672d90631766356476351659742458e5848e4aa2c32ca40968f32a2bf186c73950ff8c2e455c61a90fea2bb2cc422b8f44a2b7455c63a8c47173e45667328e7ea2af2c2473c515597262e6c5cf90eea2a715cc7f85151a1ba2af47d44c7596a2310c61a8c74a29f2d34701514d9f6a452e83b887ea29331b403990a0a00b2fbc5f69004a28f1e0c5948ff310a63cb28a2c6ab1f51450e29990aea2832f9c5f28d52a1c7404c8718cd89943323c7664ca9995232847de513f97e62fc4823513d98fe32047ed513b9eba38b478851398cba3f1289bce6f1df633cc72551359cbe3352899c59512f60b2c7b88e3d224f21645f04eff9a0a2c0c57f9131a12e3adc5f18cd49c4f0c7c8764cfd99fa169c3dc8277021e057c12a893109ce207c2d54cd399a600242b98e26a1cb32d473d8b071dde43948868ccd1c2639c468291311f96439459d8cb5160e44346668e131ce2352477f8e4ca263425c8988aeb094e24f409690b9224e0caa898ceb717c62bfc66a51299d6633ea87ad09921e934be83b8f5b1a5e0e74894512f9a7a42d27e9cb091cf22e7c5cd8b93186231f46428e3b1cda3bb47e9512d99ea185c752912b169a380a895cba3173e30c46198e7f1ca944a61e48b42a17740b48138b3d16762c0c7b18e3100e242ea893cef11f35449669f8f5aa1cb439452a911aa1cb3f2c59d90b3217234f472690e4a2473e6c3e691219a7a42d288fc1ab216944765ec90dca2372bfc5818b9f1612399488c8e79189239fc87e51199bba3f2c7028e8b17c6397a745d0991c1544265bf8ff29ccb2e6c5c98e64a1cb3f246ee84a7085a4392751cc8919023a8c8848e8aa22f37fc7e79087222e303c66451179bfe3f3c8438009199144568468e0aa1ab426486a51139d6e425c57d8cd4a1ab336486a9010a2232fc45f48add1d82443e7478aa5211a2bec848510d959e2b545438e5697333f2c702909917e22fa46ee8e0b21ab2bec72f4c8d991a32246408c9121aa32346448c9117162e345c78dd71caa396473050d5a1aa374c6eb8b95172e37645cc50d59fa63234648873d1d3639845ab8e549733398472a4e7999e639e2607caf11a2a3fc287dccf51892309c87d90fd16a639fc6c08c4519322fa46078e7d0e96403c55c8e210a662e640ab8e89161243545f18d051bba33c45df8e4b1df63f3c73d8fcb1606423c71b8e4d1dea42525cccc990a86) (q (ReplayFast.packedGroup 6 0x31d48fd82050f864694730910b2335457e5ea91cf1aba35fc1a58dfb19c646b48af8abd03c243746f4907523f937ee789834b1bf5442e8e791ad17aa3c4c0038edf22153b5676a915aa3fb3b2464b8f429e8f3d3c7a98573112e09028e2cd2d04ae2d12865cd7f17aa12c413d90cb1f51352e83d8d4aa337466c0038bd51dbe338c8318bb31aad3b568c68cc51daa460a775c6b91dd53b5676a91c5231a33146ee8bbf1606423472f915718ea311c8aa8e6116fe45b48d7890502ae39fc6628f471b9a2c6c8fe8ab91a063d848e78d8122da385483c834b0d9a43ca83ccb2b23f247ec22b91c69ec3404c8c28e149e83350c5988457216d32568e78c951e2546ce01a8e14a3eb35e48fa4f47965629ec7a34c95a39e308c60f8d5d1afe3b247398c95192e46cc4364ed5a2da46bc6628ddd177e2c0c72f8ed5177e33146ee91f9235e47145818e5f231a42348e791f11b8e45b45ea8beb13c20b040ab8c4722ae31d473f8da70be212248d291fb16122e4c5cd8e15164a46148098d5d1e261d2c6f090dd1b7a45dc8768ef322ca167c4ea8f591e8234b448d8f61168a41e44cf4ed59c2a2c645ea8bbf198a37745818e5f160a473c8f8916d02ae470c59280071dbe38ac7d682e91f8a3f045918dc3216e430c69181ab04122c1c1208af11fe547f65958e05239e39f46988d79191e38544e180351df147168fe91c4a353350c85a5209966202c485b51639842308c6e28769234a027c7dd51c5998a46348c151c39c0a42b413d8c8f1dea38528fed18d22ae31d46238ce719ea455458190ff211a47f46738cf521fe4634581908d22da46bc0718cc51612470c80991851c2947f67308b7f23f245b48d78bd517d624146628b2b23fa47140038edf1f5a338c04f91630ed2391c90491f9069646a470a5209a412404a8e2d1cf235a2f548568e7d0a6612c46b78e731f5a0b648e24c8f991e33b28e2d0dd1579470e400919b000e38ac8e791ad17aa3b7c7d682e91f8a319c7398fc11b863a6427d906d17d647e461e8c35238638bc8fd91c51f02459410e89d51a0e066c7a7519ba39e46b44008bd5215a39f429984b11ae239cc7d68c6705b23b7c86c51a988ae47ea8bbcd450fa242da8d7d1f92332473c8ab8c75188e46bc8bb8db3195626bc38d8a17231246948d48bf317e2062c319919b22aa39828d4d18d198a460c8d7917723f2466465589af117e47ec38d915718ea311c8d491551cc1466e8e78c471842310c611865d1f7606443e089ad1d3237ac8568ed52335466657f9198a2ef45dc3c1915aa2ef45dc5f1919119562ca479e8b05160e2bac12085c71e5d481e0458f5a9d5f39f4764817d1d5d2b9e1c98ce8a2ef45dc655915b0f062ca479e8b0515ce2bac12085c71e5d46a68fc918917b2473c8f8815523a13b6676c8f6aa35f46bc8fc91a917e62f8c8c88cab17e2481c6d991cf22ae31d46238c431846307c8dd91cf22ae31d4623819315da3c2a8ddd189031646ec8fc91891b66308c60f80070e9641847158cff23d23a028ddd0ad1e3246ec53884330a4a398489f8feb06d21b0c8fd8e81142635628d7ccf521fd46a68d48cf521fd46a68ad91a9240e46bc8b491771956481c8ab8c75188e064c8aa8e609f4b308461e8c1f186a396c8368fa51ed546be6d991cd198a46348c151cda39e46b48e65169a352481c8e78a7122d146a690391a923f245dc65591890326473c8ab8c75188e2bb48d751a999ea43fa576d1bb14e23982903d2070f06456a903d20717c646446558b05160e2ca45765207a40e46a48ad917719562ca48e7918d198a1e0c8b091d9235a382c8b7908ca40f33d487f51a9a35247e48bb8cab23122bbc623915718ea39fc8e7918d240e46ec8d68a71086614947308eaf0f0645ac5795207a40e456a8d4ccf521fd47a66d98bf117e6473c8fc915718ea311c62184a1201e3b548f49163014a455473051e99842308c31991e89e173c2c6d98bf323f2064c08e9163235204d45f88bf322ae31d462391551cc234348f251a999ea43fa686cc69188e310c003874b1d3238ac27d8fc51f7a1fd4250900ea3cb473c0c590ac9e1736cc5f991cf23f22d446108c43184646240c58193023a42b48b180070c6633fc7dd8fb90cba04d465890fe95db3cf457582410b8e3cba8e6d1cf17b2308c60f91cca2d336cc8fc91771956473c8c68cc51606423467a90ff22d22c247058aed1e1647940f5827f1a1a47ec8098d7f10e63a428f2cc69239e308c60f91e51d0147468f391cea2c3311c8ab8c7522c245dc655918d198a1e0c8e889050f06311c8ab8c7522c245dc6558bd9104245547308b3723522bbc79e51d1a2aa398459b91d11c1645bc84651a9a39e47e48e59200a2c3456c8b488870f0645dc65591cf231a33148ec8e0b211a458457a8aef23cd45a68e78bd9104246f414b9168a35f45dc65591af22b61e0c57f8db323f246248cc8cab023a46a45f5916323f22ca48c48aef19ae36647cd51a9a3f24624577918d198a382c8d4908ca35f47e48c4915718ea311c0c991551cc145de8c68e8f22ee466276cce5b000d481e3c191f9231246348ab8c75198a311c8ec919919562bbc5948f3322c2366457488610b8e214c8468e0b17d633d48aa916321fe481c482878323f246248c6915718ea3314623919919562bbc5948f3322c2) (ReplayFast.packedGroup 6 0x456c0ab8aef18422ef45dc8c1f10e62c5457e8d7f14e23a4473e8c27000e1d2c72d8f6b1b860f2c8ca8dc31afe055c16c916d1ce6385475d8b191966430c5918ae8a32b401c8b68c811912465470a4f31a1fe0d8428e87a315fa382c6bf91f11cfa001c67f8f2d1b32218479891a4999f4554730915b16fe064c3c18cce95d308246924b15a2b645b470a81571c8546568ca917ca06f46646558b2915de455c63a8c4704fe40dc5d39199195609fc5948aef1a5637dc8c68cc51842308c67a915b0f062c548468f2d1d9e36645748861234a19747dd81910f823a646f0919b22b633d46fb8cc50a3a10b487f8e0b184a2fac582916523d609028cdcafd1e2629c48f890ff0f46382a58acaef04fe2c52885ce931dab21847964ba799ea3a5a5c1cd45195d34ae8c68cc51a5633d474b4d2ba33232ac8a38b2915de36cc8ab8c75188e34ac8fd915522b61e0c5c1915b0f062ca46d98061234a21847964b839cc22dfc6675147a0263bce581908c999f2c145838b3f16723fcc68c8ecf048134ae5948aef1b66455c63a8c47206e2ca45778db31bee46348ab8c75198a311c581908d16a633d473f915b0f06038c7968ecf1b322ba443089b70a9246943bf80a321fe14743d18afd1c1635fc5f591f1160a39f412080070e9634642b98c0f1fe238ac67f8de122ca34ac6678ef3228e36fc5918b831f7e370c7a78f3916ea235434a8ba721d940de8aa8e6122b62dfc52f8783120a391c71ec5491e5930966128c1f01ea08b471e4df796a637dc81b8ed522da2f8c8c68aa5198a456c6738aff02ae424c8858e149bef40dc6fb8b7f23363b548b691cf235e47e459586ab1e32001c76f8fab069647ec3e1915b19ce297c8e38e14a2e71aac78c91c399d63eb281bced515fe339c8ad916d17c646345528cc5206e3b548d786ab22ae31d462391f91bee4554730915b01c62c1c5828ce72386466c8b68be317e6473c61e8c43186a35fc78c80070e960e4c76f8e2b19fe41b46f08fad1f564674608834b234a3aec70a91fb0b6644fc59285c302fa45cc7a38f11241a33e281bd093230a38526fbd19b1daa2fc45f991cf235e47e46238c3d18862ecc8c4818b0d562f5c6fb8fad181a31bc3a98abd03c23b7c80790371c7237a46f38cb71af232746158618a387311c8ab8c7519ea455487f8e61239e29c48ad815723f23b54673919b22da2f8c8d7918d154a331435591c3000e3b7c7d58c0118863b5462391cf235e456c0ab916d2336339c53891c30726001c71586ab1dbe3eb46088fc5054e44fc7d59063176636b47178d56980347ec1a58e1515fe482a717d19b239e29c48d78ed5031642b40038e2b0d563b7c7d68c111f8a24bc1538f111d3213ec55c8e3520b63884681906d187a30d46bf8e2f19f23e046c685cd1802373c7bf8e951ad233ea8cdced517c62fcc8e791af188e455c63a8e7f23f236cc8cd8e232312062c199871709fe46948fd876919a2456c52f80e3120a2c746e68b1b215a180c3a58de11e2a2bfc9064cd18ed22cac5a88c47188643fc7298cbd1cb22024482860314be391c58e8b7d19a2375c5d58ba91e921f347fc4e23a33636cc8b691af23f22dfc71191fb081e4694595876919ce456c48291b31c8d388e8cd915b120a297c5bf8db3165629ec723517382ae45cc69390b6a33746bc8fc915718ea311c8cd91af23f2455c63a8c471c463b548b68be3231a2a946628ddf22b6339c57f9093230a3852711d1890dc24554730519ba3f612248aa8e609bbf377c6d98ed522da2f8c5f991cf188e455c63a8e7f23f2456c6738b05160e055c0718f190e96378457f8b931736385459285c322ee3d1c90690ec9bbf46bc623915522ae31d45a88c431ca6398440090fe9dab46bc623915718ea47e48c68cc51daa377c8cd917f22da456c8aa8157120a388c7308b2b23fa47ec70a8ffb23f246245eb91cf177a2ee489e4ffb9ff645e289ecd7f069644f2711d1f923122f5c8e78c1d1c46474463487e320c205f46fb8de706e247da8cdcddf235e47e476a918917ae46348ab8c75198a37745df919b22da47047308b2b1606423472f915b02ae457c8ad890502ae47e48b6918917ae331452f9163000e32548cf9012a2bf47ec8af90131c2a3fee6a18b6ca383311c8aa4ddfa31a33148c191f9235e3b548c484ff23f61b848ab8c751bbe398452f8717234a1da46d991c1188e39fc8ad80e3120a2c7458d8ffb0c063c526efcc4722a947068d791f91daa46245eb8c4722ae31d48c68cc52382377c8fc91af1daa46248e091cd19ea43fa6efd17f22da33d48ad915521fe055c4828ddf23f246248e78a7123a1377e73091fd23f6377c8bc8e15006a45d289ecce31dbe44f46f351fda2da45fc8e7918d198a2ef45dc8a5f22c644f46f38d7f1c2a3d048bc4de7800e47e48c48bd7239e311c6218c23183e3b246748c1709623fac7d68c271bcd458e59591f923122f5c6118c1f1dbe418467f8fad12be458c04f8b23234a2124723519ba3f246248e791f123a147061998cf521fd3b5676a8cc5231a460a885cd4316622db276aced5221618e48ab8c75188e47048aa8e60a38347e476a910b0b6646948d78bd51b664702885d15b235e2f5476a8db3239e46346628c4719ce33d48aa8b0321fe42348d6910b1bf6404c8b691851c29442e6d991f922ae))) (q (ReplayFast.packedGroup 6 0x2e8c5cf8b9b17262fc45848e791fa22c546a28d37193e42541b68cfb1d4231dc842913f1dda05f430d90ed1d0644ac74d88bf08ae471a7b9cf7302ae2db27b9d0011cca42541b68cfb1f263a846b48c771b923294842913f1efe3bb46378dbb1c6605f430d8e9b1d06115c7b99176a33744dc8cd91ab2232446c74f8157212a3bd4726519b9e322ae47108d03031635fc71b8fcb1ce23384565851502de2c047268d691696309a574ca871e0d44be1cb9020974f21845d351239652448c4db80ad1f3644bc780805899670d8c74f51959a6a4382613d0951d2334dc8004b4b86da33ea74fcc09180a3a7a794cfcb1c9940c65948cf31c9632d47388ce115d63af409a8ead10c20bfc796870d205e40c45a58f289b8b31248aa8b2318d239846e28a5f1c8d37166028c071b8a1da430c86331d593dce77090530a01400677a917312f138ce67d8f931ad6329480790db0d1238ca58acd291a4e34dc84a836d19f63e4c7508d6b1ad231dc6528f7f201e36ec63790db1b7a1a245d083971a1639d63398e9c9f072ca456e8da721ca37345f18fa519e639ec5848e4b1cf22c1c6668ad71f062ca456e8da721ca2f8c7d28e7b1f962b5c73a8e4c9f0744dc7c18d3d162a40048d5911b02ae390a7c1cfcb1c994006439897b17462e6c5c98bf119e632d47388ce115d614540b78e1f115e06147048d031cb640046f084fb22663e0c7bd8ba109b2128468a8f731cda3f547488c41169a3f4a748cfef21f32d3487c4f7382ae3fc485b8da91b863dca58acd3d16762ca45848e79160e2c346668cb51e6246ac73891230a3a44ac73281571c85448e5758d3d165242c4195907b1de2448a798ccf51676446488d910114aa14748584d2b96722cf468c8d151fed329e68b8d5f1fe20e5c5d04e7596762ca45848e791a7a39d469e8dcd17462f8c7d28e37165233cc5848e4b160e2b746668cb51c86055c4bc911b205e40c48d58b4b1ce233845658aeb0a2a111c7949173212a0d8c7ce840924023e0a73acfc90a3a455c8584fc9a256390c0ab8e64a40308b4719cba1206f345481b5173938642ea7c1cf81062e3e0a794ce4b1b7e04d42e68ead1a0e218417f82571e5146b657f8ad7231a3f9c5eb8add1cf63f2c7028b0d17c639cc8d6833322e63bbc5938dc116762f8c7d28fcb161a38cc7e58d3d1c9938ce72691572162010c26f904d1c8546b68c68ad71fce2f5c3558add1cf6333465a91ad1c662c9c6d38b091cf23f2c5f18b3b19ea480468291011c16446c7e48a551c9a337469e8e74a4032cec5938be319aa2c2473c8fcb161a425c9008ca71c9a455c8da4ca79f96480459d8b272256399452a90b11f964804593804309be41345b68e4c9c673bbc78c818b22e6001c1c98de90dc21c5c76f906520de3ea43cf81fb1c663f8c6038c05187e18646538e28a3ab0c2482251e796a231148808e53197a055c2e190b6a06f0e5c810815316d946fe6348f10a3af1aac5eb83331f5a379427d8bf123ae46fc7bd4e73a126341487a4fa599aa3f2484b8e0b1a0946d685891a18eb642ca8abc32b20f62db2895d08119ea185c8958b4d19bd32ee7328cbd17462e7c7e88e6121f23f4c74d9084a40334f472651ad95ae2f5c3558cf3231a2b7473d8b091c9639e45838b0d199a32d48d68bd70d5639ec7e58be309fe0d2c7d69173157a00347778d031e12387c8028d9d113634147058fc91c6e393484a8d3d16762cf488d89c30dce3d8a8d6d137235a36cc37087171d5a46c467091ab2232301c6018c4921fa33d488d91552202241473087691656297c58e8e47106e2c8c7778c1d24023c628d6c6ab1cf62c2473c8fcb17c63eb48b98abd001a3bbc6818b271e1240148d68d04a40340243a551aba21a384a8d8c79f1e1233bc7d451ad9c163f247268d3d167633d488d910114aa337473ac75b216146365f18aff21213f9e57f8add1cf62c1c7748b0d199a32d488c8bb11fce3382774d10d1dd12b5e56b8efb19e62c2472551479bee311c6118c1f228e463473a915b120a46b467a8e96a35b46648c48cf522aa32ac5ec89950c1e2ca487f8afd235a46c48d58297240236cc65d518da28e4634662915719ea3a5a8abd1991956460c8c48df7231a455c63a8cc51bba2efc6238beb22da2c0c8468e5f202635748ad8cf522aa24148d08d5d23122f64594915718ea20848da90cf1f4a398483091fb06d248028d0d0ff06c2147457e8d7f234210a44fc8e7322ca3b240038e2b206e37dc28e8afd06c2456c0718783160a2c1c8c48bd9165231a48f891e7054e0d9c0aa8fbf234a47ec6e188610b3e3cb47a98aeb23a940de7308e15006a471a5d3c2ff1e59471e0ab87831652471c8618b1f23db1f3479651a197b2308c60f90dd219e1d2c8308ec92342088a73acdf7231a331473a8df7231a2a9457d859723d939d68468e8f1c161a3c6554c0f8012303a7d2c82117b23574867897b10e6333c73a8fa4999f37044398d5d1bdd46d66ae91b4a28f451c667915b22da461470a51bd965236cc3bf910aa36346b474c91b12379333e6fb8cc51bba2efc84c8e5f1d1e165c6555147a31a33148a3919919562ca4577915718ea311c6678ba7206e47ec8cc8cab16522bbc6958df7231a33146108c2319ea456c3c18b03211a3cc45df8cc51bba2ca45818e5f188e455c63a8b531cfe) (q (ReplayFast.packedGroup 6 0x18448958b2316c62de44108a7b006a157c0fa8861097a3ab458e88bb1b9a472c3ae507f95d62ca46878d191a8641fc0a9904d202e3c14811877513722d8c5bc8f3d1eb60da45b2c39d168541fe6a18b409de32bac5948d0f1a3235243078d3f16762cf4858832b09f221fc778907f1a16408c79e8b651a5d3d1e7bc890d1f3147e68538533193e42b28d7c82f072e3d428e7cbd91ac227e486e4f9f9a863bd42b6904d13723ed26dbcdbb1c9636f44fc8ba1118a341c5a288591b6e36a47b8505d89fe2164790905d00193a760b08f50a29734fc8a5510597362e4c5848e7918e631ec6418c7721f22b847ea919b220a39b25afcc5515c1453669f914d2161337e67a8617167a44ac66f8e6502ae3fdc5af90b6a24725647db51c793863bd47b1902712f134ae69f8d0f17b235946b99151104227e46958ba09aef2f644218fa90ea62af45938d3f1b0a2c2473c8d7717b2210c5938d3f1a1e2c2473c8d651ae6454441089f917422cec6954d779ee640246368c6f18d235dc6418b931736375c6e9873d21f23f547308e6d006a386a6bbce3910863b148238a930372186270dc157216d43e666590f89a5734ac8a5c173020e42c48a591249a5733d430b912b19be39946a88d2aa35b2bfc8d6904b1c363bcc6bb8b0f15ba39ec6798ad71a3a3bbc68291c71d3535de56e8e7b15ae35dc6bf8b0719e6333465a8b09162a3ca47258d5d17b23ba48d58e7119c21e7c4218ccf22a23ea47c1919b1b7a208421489f90ea62af400681e1138634dc5d0903d1bda41046fa8d031bd237ac83a8d1516023db46748f131d9236745318bcb1b7636944168f1d224644dc1cb8e9c9aef2b7473d8ad71dde2c1c6798ccd196a2c2458a8f291c9635745ec8ee9235639c4670879f108645447d48f831b7a27e40068ba11a0635dc58a8acb1f3e35ec748919a9f3f27e45d08d151a7a35745848b2716023674379919b079e270c77a897902a641347809027203a0fc443f8f631c2246548598d210eb63e7a612cc251f5147ae5eb8fe5184b3b7c6bf800719d1471e682911b02ae390a74dcddd1f963934581908e9fcb13fc67151e3a3c6001a891c4ff0d9a3edc7a18c691e4626844af8c611b5d3c9e636867b1e4d35de68a8acb162a0e5c6bb8d7b1d22466a6bbcd3d1aba43cc5808dbb1b3a1bcc8cd83cf13863a7677a897902a6409c80e8f631a423a72825d01520222b7473d8fcb1c0a21148818afb1616397c8bc8d04a2073e3468290132206424a7c6cfcb1c0a2c0c87a4e1b95fe46b46798ad71de62b7470d8e7b1f1a2c3c68e4f8d95ba39ec70d8ad7160e33cc6668cb516123ca458a91ab1aba39c46708acb1f063e3458a8f8315d62c247258b2915962f646ae8d7f1d22466c13d86f319d21d2c55c90dd1a0636f44fc8f7f174236ec68a839721c93e3689b816f199e3a448cd4fef97863dfa609c55f006a430a68ecd05189230246018c45180e30dc6bf8c1d1b8a35745ec8d1d1d92304c7f68fef1f1a412c8918d7698272f642148c6f1826434a68ecbd91812300c6038c37183a001c3a58ab920e243748058c6f224743ec4fc8f4a9eab1bcc5a5512f9a2a44ba7cfcb87205236f44fc8ba1035a11b47cf8b451ea9333e6bf827b0de633a4798ce071601439681b8d0b1ceb34a473a4ef3842a181c7e68e8f2122440c73d8cf11d823bca70dce1b15ba39ec7778b2915ae439458491371b9a2c1c6668cb51e622c2489b8dcd17622c545ec8ccf22462ec45848e790a3a44ac73281571c863e0a891ca8715d62ec48918f829e6333848d58dc520022c2473c8b291e613d9668e8f6498e331c463b8fe49c672d3465d500197b2333a798cddd1f962c0c798908f1a7a3932667c82112f6333a900c12704fa411258acfcb1c0a33545818e5e9c37386c56e8eef1cf633cc56b8bb11612392c58a8f83150e2bac5658bb11f9638145948d3d2246129c72f8cd51aba2f644108e9121ba466c0c28d7b0de648047bf4b1597622b747778e7b1f062c2473c8a8715d6448c28e8fc89c372b7473d8eef199a2c1c65a8ce12356377470d8fcb1c9a2c1c6668cb519c246ac88d81571c85386e581908e994f38dc8474dc59f96381442291829e532c0c88c4f839f9639347c15031872e3fc27b9cc6318ba40228cdd0951c6e3e0e5818eb6a35b2bfc8d6918d15ba39ec7e58e0516122c1c5868be3199a32d47d28e731c6e3e0c7778d7f1e32062c55c8e2123362b747c18eef1e322ae4710818b1afe2e8c5f18fa51c6e33cc73d8b091c962c1c5868ccd15ae3dcc81891ab2232446c0ab8e9f212a3bd47944f739e32001c83283930e96062c6bf8c1d19ea2e7c5cd8b93160a2f8c7d28b2915ba39ec5848e79160e2c346668f732356446488d8c07180a31146018c09189243f48808783120a455473f88bf1b8a402457a8ecf0eee329c796900b1b32218469986191d5a19744788e61227e36346ca90ed16362e844988e1a9ee73c6455c8e211a06001c8328e9907261d2c0c58d7f17462e7c5cd8e3716522fc456e8e7b161239e47e88fcb19e632d47388ce115962bac28a84471d7a39347b98aeb15962ca46e68b15200242546e68aeb1c662bac6af9037174138ce5808bc51d4233ec7c98c77194a38cc637900e9ee73dcc75e84470a2a2bac78c8ab91c42340c00390651d320e4c3a5818b1afe) (ReplayFast.packedGroup 6 0x353c7c88d071a5a336c19c86eb08ae157c53d8f66995334fc4218ad717b233cc5848fa9157a37946fa84fb19522b5c5ec8843164e34fc6878cf31612392c73c8b3b207235bc8a8882113f22e848a5912b1cca055c5b6503999e62c246878ad717b2210c7d4800d1cce13fc82c8abd1bea1d4c6f6903d1d66346473c8d9f196a40e46068c630a8e1c7c31e910519be19ec3ae895f104210a44fc8daf208e049c7db8f251ee221a43958fc699bf18f438f854718c6303459d84ff17b2210c7d4800d1cce2af46fa87531bda40f4759903503c22c9c69f8d491b3e33cc65a8ec5061241146ce914d02e6337c4108e510e3e318c6068abd1bea1d4c6f6903d17b220842e891231b5d39468a885d1192635d46b48daf1ca23edc08a83e11ede2d7c76150399612343c56b8bd910863ea45cd8b93167a1d4c81c8eb31dbe2af45938d3f1b4e36147258e791aee36941de8d2b1ee640246368c6f238e31cc6418c7718e243e48558d611faa3e5c5d08e6d1b3a25441258d07118a3e428e3c3bd1b4a3b1482383090e1e41148cd8d9d238d32a689b8ca918da2c9c5ec8e791676455c85990b11b9a1d6c7e48e43066620847bd8fbd209a1d746dd84b500a236a468385c31d3932a65848ad717b2210c7d48abd1bea3ff45938d3f1cf232a46068b3b22ae42cc858875b1f920ccc41091510eba35846c44ca995ae2f644218fa91bca13ec0f08abd164e34fc6c28b091c9639e46bb8da517262e6c8ab8d2b216642c47b990090eb631bc7e48e43066620840ab8ca91cda324c7ea90f89b6b3bbc6da860b178a2f1c5e18f83226e427c6a18bd91086343c5848e4b21a6350c6878bd91c96270c77a8cc70ada21044bc8ed7204e36ec41783bf1c222e846838dc9239e2af43a5869b0ab23eb47bc83330e2e47e2869d19b04f635e48fa80070e962ae46f48edf239e38847d68ba1169636cc38b882f072e35a47568ed721a6115432087cf1b7a40a483e901d1e9a2e248e2509f96762cf45cf909f1a86366c5ec8e4b13863bd4663897902a641348139029203a137c0288f631c622adc6e48d07168a3d1c687882f072e3d6c69686f916d22dd43238f389e8f2e848e78abd0e961a6c2ac8fad06661c5c8fc8f46a13f466c13d8d7923ea001c3a58ab907263b7c832906d1c423eb47508b4b1f261b848828d6b1ad2437421487a50d22411c08f8a191f62427c6254db5962a32d46668b071e5246ac67088431ce22b5c5ec8cf31f521d4c55e903f239e36d47c18b091c962c545ec88431f522af48e78ba103c237a48fa919b1b36343c5658b251a86270c77a8979209a4094813902b00a246bc5ec88431f5207846f491f523363bd482689b91a862c247258abd239e2e847cf8ed71c9e13fc6a18bd910863ea40068e67157a2c2458b8b131ae635bc6bc90dd2336270c77a897902a641348139029203a26e47088f631dae2e1c6908db69ae703e45898b1709fe36b46a18b2517b2210c7d481e11bd200347338abd0ea6366c6c28b091cf23b246748e7d04f637348cd89c31dea055c4bc8153209a414c65e9027205240744dc86e50c2238447b18ed7170e34846db91511ae63dcc7078b2318de31a482390f91cc200d47a28f3711be36cc1244e4f905e44da8d7cb3b167a2cfc7b18e311b3a2adc6e48d0716d22dd45b781f51cee36c48d788431f5207846f487532082393c82e8859077a3ddc7cc90ad096a327c85351afa35e44da778cee915d63bc47778d2f196a33345838f29235639c458a8cf31612392c83f91cb1f0541fe5c98b39167e2cf483f8f829a5f40840a98d2f1f0544ce5d083f32265406e80e901b1c623d8c038846d112a2d146968b8496e33f2c5b8818b1b4e30745eb84471c6e2c347e5860b1fca1d4c55e81e11c9a37a483a8d431be642b48fa8d6d1b0242544e18ef512f2413481384df1ec61be46ce8ab71b823e746838c9f20ba18f47a1900896e344dc7268b0d1a86369c5658b6d12f24134812902b09be014437c80af0abe170c7a78f5109922dc464e4fd1956e37a48fa90949e8731bc6348f429c5f3f2c56b8de717462e7c5cd8b9316722cf459d8e0515b638bc5868e791fa23f2c600818b183a2f5c2238d0f1a3238dc7e5860b1fca1d4c55e81e11c9a37a46a18df3215a47d46b68d81212a3dcc4e18ef5210a055c4bc8153209a409c81189b91ec638c47ad8d9d02363e7464f8e6b1d0631ec7764c01a26e39346878acb1a8630045a68d431a1e48344178f4116d930060a987cf0f163bd46004e2f9dde34fc902832b20f62db47264c019eb63ed44f48af69857350c687902102a62db264ece7703e9379e5928e4c9f4300ac2368e30a41b350c6878d1920462e145b684311e8341344dc8f5a9687343c7e58aeb16862e6c5c98b39167e2cf459d8b0d1f963d049068e4c9e832e4c59c8b3f167a3f2c83f8e4c968740840a98d2f1c9948365758b291a1e34645658d43241a3c148118b4316c62de41cb8f41006a0da45c2855f12f241342189027205a26e40288f911ea62dd40b08e3115ed2d0e6a1860f132a2bac5948d0f1a32405c782902316c62de45a18a7b006a2db42af8d4f12f2414c8128611115207d47d084bd163948360a98b409a5f350c5a051cb9b5226545c98b39167e2cec5758b291a322f645848e791a862d040ab897902a6414c73290251e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f347608f29154a39ec7798adc9f1b2b4473d8f8d159a39dc7748fcb15b639345688e7b1f1a2b3473b8ee9161232ec58a4adb95a239ec75b8adb1f053e1e7c38f8f0c3e2f8271ecb211a160e3c79e4cbb9a862ca46798e4b1cf22b4456b8af11a322cfc59c8e65185615cc00483a9226e2e848f78ff5132a44ac07a83f3219a2c8c5bf838f19763cb452788611d5a38f45388f7b0bd638ac89c4ff596523cf47cd838f0f9a3fd478090b4a3df350c3ba904d16d92b6e56d8775209a350c5a04e7795a239ec7944e3d8c1e3bba866cff51e022db2751cd5d199e3bd48cd4c8b9af6322a665cd7f1d912c7e6428b1f18f2150c6ea8b8f1ba53ebe3cf8d5d219e437476f81851f5e2f265e48b0099171bcc5804e8587de3a146eacdd5171a322a742cb971d0a332a648cc9119022c7c8668ea2963f0fbc39e8e5319972d5c6658e7e95af2b5c7e791111df53d165948f45163a2c7c71e4b799a6e2de2815cb2502ae304a76ec6331db940960ab8e4496f3270c77c4f0598d211ec7914f73a2da3b025d3cb29174d442e5948db30a76442a81ec55f0b86430a866cb8f172e45c25fccbf91612392a81ad0351d6643327f2c0f9010a44528abcdeb1fc53ed67ad89e91f69405e6a18b6ca3432ae46818e211efe35a47aa50e1879e468487051e197b220848f051258a2a3c647038e1ea3c335748f090d09c272c2478b8e4aa35746ac56c8e1298b72c9485b503ba0763acc8228f9318b6431a717cdcd1ead2f965f38be5235633828dbcb270f0629548db4ef19b6622ec88550e7a1ce37726f3c2130b9a3e72888cb091e2e392a56bc2150c0e3f3456b8aa5108a38147e58e7b19e23b025ccc2150c0e3f345cc91111cf52b5e5878ad695b72ca4575812d0b2e3e6a8d3cb2915d6469a56bcaff15ad39b63c1824b1fe23f5679e83c91eb5475654991d49bab32f42a183ef1ca637547ea8c7d190a2e547364c8b8a86322a56bcad71cf62b748c68ef2a35b2c946a1911e95af2b5c6828fcb235a2b6c5f18fa522362d0c7264adb95ae34146ee8fcb1c0a2b6c8d68b03211e379c6828ddd1606423c71b911b02ae3f2c6cf8ef1212a3bd47264de79dde341488d81571f96390c7264b4382ae2c946a18b6c9de330246028bb104f635e48fa8ab920ae3884866cae119f602d48664ad79f96381456d8b09160e46b46798ccd196a2b5c7788be319aa3a2c84b91ab1c6e39c46708b3b167a2cfc5a18ee91bce38bc7e58be319aa425c65a8ccd160e381474591ab19c23ba456b8de717262ce459f8b3d167639c456d9125202e38dc7e58e4d1b4e2b8c6d48d19161a350c8ab8d43031630745eb844719e632d427f860b1fca1d4c55e81e1207a37d46f48df323ea35b484a8f7313863bd44bc8153204e3c147b18b231b3a2adc4af8f9d1a0e0c4c6d75157a26e0e5c3a791571a86343c68c8acb1e0a408c5bc8b8516da157c53d843112f24134812902b09be01440fa86f923de39da8abc15316d9405e7778e4d1a7e2b8c5c98b39167e2cf459d8d0f1a32405c1cb874f22ae42cc721815320a63c1481190a502122de280bcbd7161a44dc27f860b1fca1d4c55e903d1bea405c5718da91a322b2c7828b2316c62de44af8a7b18c236bc5b6855f1b6225e4812902b1939405e0a98b6ca24b2b8c5c98b39167e2cf459d8d0f1a322b2c5868fcb1c0a2b6c56b912515c6343c68c8fcb202e39343a783971a1e350c90681530f9e42dc49b8f5aa02f2f5c71b8fcb226e182c7f281e11c9a37a46a191f5212a3bd40a9904d202e3c1481189b916c62d947ad51259dde34fc8a69205029a0cac27c887f204e40b4590902320ee2d8c89289e9073a2bdc7d08b849c5f38bc5b88eef1e9239340b98d3f17ae2e7c5c98b39167a2cec2238d0f1a32392c73c9157216637347218fc912f2054c8268333204e407c81180511f5a42f43a98de509f6406c35c8d51174216547bd8fbd1b7609bc09a8f511a0e095c756501b888e157c2e1901b212a0d8c1ec8f9d0b9a341c1df8e9c9e932c245f18cd5212e32d46668b071f96381474591ab1ce233845a18ee91c5e2b6c56b8cf316762cf459f8bd71bce2dc477781731a7e111c71b8e4b226e182c7f287531c9a3d245eb8cb5199a2c1c7e58e0517c63a2c8d58ce10c163f940068e67157a37843a9903f19aa425c6f38b9f17262ce459e8b3b1ce2343c68c8e37161239e480f9023217a2db40ab89791cca409c89590431aa244ca821cbd70c163f943a990431d66111c5848b5b0abe406c84a836307b20db45a58f9d20ba3e5466081b319853e566be84d921923e525a5cbd70c163f943a9903d1d6638e40f0800d088e33cc65a836307b20db45a58f931f3a48047508c77194a36bc82f8c930cf637e27a4c15309f21cec2818ef5216a42dc85990951b420a1c3e6836307b248048228f9d1d5a36ac6df8f49076e3e8a778cfcb1c0a2b6c58391ad199a32d456b8f29235639c46878ef1196a33345838f29235633847388ad7162a2f647e58e0515b62c2467988431b6a3e0c65a8ccd160e3ca48d58ce1108639c456b8b15161233cc654860b226e2c9c69f8d491a1e346458a8bd91612392c73c8b3b167a2e4c5cd9157216642c46e6875b1c863f240a9904d20a60ccc410901d203e408c4dc88a91f5a42f455e8de521ba13ec6b08f7b1f7a2e846dd84b5072e) (q (ReplayFast.packedGroup 6 0x2e847568d5f1c9a3a4484a8d7b06da4804737827f22a63cb469387cd216938f65688e7b16722ca456b8af11a322cfc7f981570f063f2c6ba838f1e5a1f348d48e4c9aeb343c7f851b995a239ec8298bed17de46e457f905322da3b04552918d1fce35d45688e7b161239e48888fcb15ae2f8c7d28e651c7a2b4473d8be31f4a2ca48888fcb15ae2bc465f8995135e3cf48f78e4c997f343c5688e7b17c63e947328b9b17262ce459f8b3b16522c2473c8fcb15e234648958cbf1df63f8459c8b3f16522bc468c8e4d1856350c8f780091daa2e848668ead07e62c8c5bf8135151a38cc53891389fc339bc5bd8e4c997f3bbc3078cbe9c7b440c71e8ad11cf62f8c7d291111f962b5c7f0851516523bec5788f191d7a393455c81351a063ab48978ed51cde1dd4826903c9fc33bbc5f18fa51df63f2c5788f8f1daa3ab472681350a2a2f8c7d28e37088e2ca45848e7915e22b2c5868bef1d2242546bd83631f3a3f847ef89a51c4241a467f912f1eaa31cc7378d6904fe33dc7758b0116fe3f4c5e38e3315f21dfc7dc4e3da25626bc71e85151c6e2e8c5cf844716523bec5848e791f962b2c6bf8f1903163af4726800715723a448328d031c42416c84a8f5518e60db46b48e7f1d423e4c6678f7f1caa0c1c0b78e6f1a163bac5d08e3b028630bc8644e3d9dde14745948af11f1e3cf28dccce1223646aa7c7cf8f1c9944e68dc9138997f481465f8e3d065532fe5788775197e413c8288b7f21623a9c85c4c7398e631dc6d14d759cd22b5a829cadb161e414a56dce131df63f3c65a8ccd15fe39c456d91aaa3ab387c8ea8b010f62312c6ba909c9b632e047f95195964e46527e8cd791fa2338a829d11120a53f361b69200a0a7414c77d8fcf0daa10046ff8ad11c92181c7e68ec1154a36c48258cb5199a2bfc73b91ab19c239ec58a8b091a3e2b5c6d28eef1f06055c7214da59b4a37ec89b50539df63f3c57f8e77159a3ba45688e7b0daa10046ff8e490c0e3f347608aa51b62412c65a8ccd2356338456b8d1f02ae414c7778e431f0539d66ae8f8316522bc48908ef51daa36848cd8e751d59476e594811d23b5414e77d8fcf19e632d473490529b633bec7e78aff1cee2b4473d8d1f159a36c4774815722a22bfc5688e7b16122b5c68f9193226e32d46668e772356338458a90a31f0545467778e431f0536c677d8fcf15a239ec0ab8b29206e3e0a68fcd1f15fe36c268fce131df63f3c57f8cb5199a2b6c781d1ab1ce1407e5788573203d3f466758ce8a07f3f2c6798e371c9a2c946a18b7b1f1a44dc30580db207e3cfc6dd852703c23e447e88d06a2bb2dfc598845722ba3c0c85b4ea39b16427280fd01f1de936c66d88fcf22223bea5bdc5731a1e2bc45928d4320422dea882d1ab19c13e366a189b9209a2db26d8cdb115a239ec58a8f8d196a333456d91ab19c244147c14da58ae62f543cf8af1108630947d48da5001a340c7c18d7f1aba2c046ce8c8b23363a8c4bc8153204e40844e18d371a3e3d8a6fdcbd50f3e35fc6fd8d7f1aba2f543cf84ff01b6210c7d49151157a00340f090031a0637a47588f13192e30b26fdcdfb1e7e3ebc64b8abd001a400c68190f31d6221cc7348c2ca20b35745ea8ad11cf61e7c6cf8acb10863ea40068d0319163a448cd4f2190863c826d8c6d5080237fc5688e490c0e3f347608aa5209636c46798e7b1612392c73c8cb5199a2b6c8d58ce115ae3e3458a91051f062c546878b0915e22c9485191370ae640840a99036a20b3bbc59381731cca44ac8828f82a07f2bc430580db1e7e1d4c55e800d03c240fc6f08e671bd23afc6b78d711af2425477a8153203240845d08da91f12449c7b84f3f90863eaa882cbd515e230ac2b98009108644dc5d0860b1ac203d48a850a39a862c945ea8d0f15e2346430590a29b632b4473d8b09196a333456d91ab19c22b5c7c68db1226e3e0c6878af10ae640840a98b25206d36c65688e7b162a2b5c6d890e91f0536c67778b271b620cac83d90371f0536c65938d3f167642c285fc32b20f62db2874cb251a86182c5ea8d0f15e23464851cb3b167a2ce45c98c2b00120ea48f1919b1dea270c4bc815320f6409c8118e3108da428a8f1c84323c647d27c6caff1f192dee0a98b6ca25f05bc4398e1ea03f40840a94f8d9f1a3f3c7098efa9ee73dcc5524e759af61bcc90050379a862db27c6cb0f196a333456d91ab1ce23e345688e7b19e62b347748ce115ae40dc7348ad6a06f414c7778b091c9640bc7c14eeb8ae62bc45c08eea9a1715cc5788d150b3e139c6858e75206d406657880091a2a4082817cb29162a35745848d9f15e22b2c5c98e911f1e466c6bd86f306da3b547569201226e09fc2b98f3d0a3a390c4bc8153205e406480f912f16f642fc874520182de48044d28b009dab2ca408e8ed4a0a73e0c58a8d7f165235745848e4b1b3e2bc45659053226e09fc2b98db1174e3cb47568d991d22466c379836d199e09ec8fa8bc7000e1d2c55c8e9920ca41a467f906b1a06388482d8ea115f23dfc7aa8f93220a36ec6b58fed1e7e36f403f8ba11a2a439279fd0dd1816304430c90db0cba15a430d85251e7e43241838fb89b631dd4542904d2042349c5a05053962a35746cf8acb02de333c748919a9e032b2c74851a7894e469a7c7c775209a390a56dc2150c0e) (ReplayFast.packedGroup 6 0x3d5457f8c26a0533bbc7098aff20f52dee77d8fcf15a239ec8818efb1f9e2b445bd8eef196a33347f391ab19c22b6c566914d1dd239ec5848ad7161a384c69f8b27205141ee5868b3b164e34f483d90b321621d6c02184df209a390a5bdd0531df63f3c7f38acd229a3ba456b8adb1f9e3f9c5688e7b16f62ce459f88b3161239e45788d191c262c946a190cd16462dfc71e8e3302ae2db25bdce6f16f6384a71ec2a7011a12248568eb91f89453657f8efb1f9e2b448a68eef15b632d466690531fce46ac6708e3d0a2a367c810805b088e2ca473d8b091cf23f2c56b8af1161a2f8c6418c851f4a48045cf8ba31cca39fc72a8f8f1daa4154756908111e228b47ce8fdf134a41a467f912f15f239bc569827f0efe33dc5bf8e32a29b2b6c77d8fcf196a33348298fe72356338471e85151b3e016c5688e7b1dee2bfc75e8e13194a309c1b68ee69c7b414c77d8fcf15a239ec7f38adb161a2f8c56b8aff22063e9471e914d1df642fc6428ba319062e7c7328e7f1caa2ce459f805b16522c2473c8af11a32384c6a191ef185636a400483a91fea2e848668e3b132a2c8c5bf8d97210238cc2199172a17f39bc5bd8e129eb337ac1af50219cd22b5a709cfcb1c9a3bfa613cbe31f4a309c71b5103a2da3b045528aff22052b6e77d8fcf15b62b4473d8f8320a63bec7e78adb1fce2b347098ee9196a33348d58ce110862bfc5688e7b162a2f547b98ef720423d6477d8fcf15b63f9c5668e131dd240845928cb5199a46ac6708aff15a239ec58a8b0915ae350c85f8d0f17aa43a48f18e6f203e466a85fceef217e3b448144f59a09635747d4800d1a06322c748919aa05340a47ac8e64a0432c947e78cb5199a2b6c7f391ab19c22b5c5788f730f3e182c8258e6f1a1e350c2b9902102a62db2773d1f51af23b9a813cd031915384e77d8fcf15b62b4473d8f831df63f3c56d8ad115ae3dcc7098e6f204e39d48f68eef196a33347f391ab19c239ec57f902f2372412a73acb2904fe2b4473d8af10f06055c8a98f2d1a4e1f3485a8f82a3db3bec7e78adb15a239ec7c1902720a614cc5948ad71df6384c737827f1f9e32d46668adb1fce46ac6708aff15a239ec58a8af11ee63bdc64291b9209635746bf8ccb000e2ae48348cff1c422be48f68b290ae62bc43ba8a85209a40846938b6ca3db3b547968ead1b3223c4748919b06da333c3798f93178e32945c850279cd22b5a709d0531df63f3c56d8ad11cf632d46668fe72356338457f8b1515ae3dcc709878302ae303c5d090271652055c3c18ad11cf62bc468c8d75167e2ce47f98f83071e47b48d45027a09605bc8138e751ddd409e6bf8eb11c0e332a709cefb1f9e2b6c5688e7b1f062b6c77d8fcf15fe2b4473d8b151ee6384c813904b1aba32d46668fe7235633840b78ad7205e3bbc6678f012335409e56d8ad11cf646e47c1514d9dde183c8a651b995b62bfc5688e7b162a2c2465d4e139cd22b5a829d0531f9e384c77d5053a0a62fb45f791b91ce246ac8b68ec1154a463456e8e7b1e532bfc79451d587b23e728dcd05323723f3c77d8bf31612392a798c18b1d0e35fc7985173a15a233c84e874aa0a3364c84e5055935e147479e51b995fe46e266dc0db225e33bc79f4d119a7a344457885732042054c5b651b9a0a62b4473d8be31f4a2e6c6eb91b91f96336c82a8b251c9941565688e7b17c63e9482a8bef17da3f9c8d58ce114aa055c5cd8b9316722cfc59d8d9b1f962b5c5788d19161a3fcc5918b7f20a245b47608aa522061e7c28a8be31f4a2e4c261911116122b5c5788acb1afe3c648929173000e1d2c55c83931ba63b7c6818c7d18f63cfc5808d1722a6475489b50519dde41447264cdba372414c5688e7b17c63e945f78bed1fce46ac670911122da3b045528ad71596399466d905315a239ec73291b917de2fb47f391ab19c244445848fcb161a2b5c8138d0f1cca2e4c59c8b3f167a130c5848e7922223f2c5788d19031640fc726912b164a2dec6a18f8d226e30ac30580090752433481b8b7f071e03f40a9904d1c66408c5c286a70912022c79f8f910ea607846ce8de91f3a42b46df8e2ea04f3bbc8148e4c99b7440c8b98eef17c63e947e58e4d164e2cec6cd8b0d1a7a41ec85890b30eb6010c26f904d1c85414669e90b121661d6c02184df20a23c6c66d51d59156475282acad11cf6055c7e58e4d164a350c5b64f5982ae2db283dc32b20f6390a8b9c79f0a2a38dc6cd8b091cf23f2c5868da71afe3c640c58ebd224a39340038ab91b7e36ec76f8d031c423cfc5808db3127e35a46af912b1eaa2e8484a84e71a6e45cc110811107ce3d628a6cb271a7e343c5c98b39167e2cf459d8af11a322b2c902914d029a0cac27c887f20aa409c8168b212032408c83b8b81214a3ed47ad8af7023600ac7185029964e34fc6878b9f17262ce459e8b3b1cf22bc468c8acb16f63e3485f913718564814859860b1b5200241d481731b9a2e8489590370abe036c1f9897902a63cfc8139029205a40cc8118b85001a3794684844b1286399c27d8f911c623dc47c08af71b5636fc6dc51b9a0a62fbc5f68fe7235646e46704fe795fe39da8dccaff2372414c8b68ec1154a46347f38ad11cf6444456b8be31f4a38f488192018a2a2b4473d8e3716522bc40ab87831df63f2c5658c0f1daa))) (q (ReplayFast.packedGroup 6 0x2fde8ac8bb6963f477475f4ad79a862c945db8ad716d9459e8b68ec122cd446657f8b0322322d547248ecc9edf2edc7b7815722b13dbe6a18b2516d93dd67ba89831edd456674286171d4a2d345a88b531c0630c461991591ca93a1658f8e8495af055c678ce652259414e7e58b551cf52ede5848bb720a633c456b8bf722222fcc5f18e4b1df63f3c73d911b02ae44dc5f18d7f1e322ae47108cb3159a3bd456d51379dde2b345938157160a2c1c6cf8e791b3644dc6248c45180a301c1a58e3906961aac87e848918ce3eac0f08deb1a7a2c9c52a815719ba37347888dc3218138e687e86ab17e22fcc2448fab0ea638e47549046a26f44dc89081ab0eee344483d4ea980b63aa287ecb2d1a7a055c87e8c4922aa480c7304adba12a38dc56d511ba0a633c48888bf31c963bec7e78e7b2236341277ccfc51df2373405690b2a223414c67891111cf63f3c77d8f171c95444682991111df63f3c68e8dc4a22b0b7413291149a3b444477d8fcf20a633c468e8eef1e962e7c0ab8e429e97414c88d8d049a3b2edc68e8f4b226e414c6828ddd17d22fdc5ea8d5d1b0a33cc73c8c491812300c61f8c45180a301c61b8ad71afe2e7c5928eaf02ae3bd465391f504f6001c3a58ab91d3238ac832906d20e243748058d031c42326487d8ae11f4e403c86b8cf91946326c20b86191f820cbc7b64eaf9a0a37746ae8d8521fa31246018c070a862d4c73f8eaf1a8a34dc7658ca723ea001c3a5907121f64372757cc4921fa2d4c73f85431afe35746c28c091806301c61b8eaf1b9a3c4c003874b1d3241c486e900b21f6326486b8ecb1ba603d454b91e69d5f32f42a18eaf1b0a30246018c07000e1d2c83890dd20162c8c87d8c991b7a34cc7658dd31a9645da757ceaf1cc21f0c8ae4d1da0a62fdc8888efb1f9e33cc6788d1d1dde2e7c5968d3d2196055c5b650cba23634127a5d1111df63f3c5fb8e79176e414c6828ddd19e22e7c7a5815714aa432c7778cef1af63bd46534cef9a7a2c946778b3b19ea3374858875b220133be1a58bd51aba33ba68ecbe91a393d2e829911b1a0933be06d887319c633bc7b650cb86962f546ae8d851812300c6038bb1186e35fc8658ce9000e1d2c55c907121ba402c6818c9921f63ac47a54df197ae2d0e1998fac97ef2fdc8298b4317c633c45f98e4b1df63f3c73d8acd1a0a37c40ab8b25202d2fde8298b4319e22fcc7258efb1f9e39ec88d8d04a11f34148478ddc973f2e7c8298d0519e2393474d8bf7231639ea6e2ccf11cf637125a1cb9f1c0a21148298b431f9e3bec7258beb17ee31fc7268d051f4a45e25a1cb9f1c0a2114552905319e239ec8258d0516863a6a7d2c157164a405a5a1cb4322363412653d0951606329a847d08f15f63e925dbcb0920a62edc5d88ce119e22eec65d8b9f1c0a21145528ef317e6392c77d8fcf1cf646345838e0d160a1ddc59991ad1976414c7798b07160a1ddc5db8bb119c22eec5cf8e05108a2a948c68e0d1d5a3bcc8298cf117e6392c77d8fcf1cf61e0c88d8d049d5b414c5f98e4b1df63f3c56b8aef1cf23b547678ead1b6626bc13f8193226e37540ab8e9f15fe2f8c6788e7b1f4a38dc84a8ef5159937566bf90fd16a2312465e8dd51cc22d4c8808e7f14e204d44398e011d5d2cce7778be31a0a446c0ab8b3315993a1e59790369d3f35fc3178e9f1d660e4c74351ada0a632ec7798bf31c9633c477d8fcf1cf634145f18df1160e2c143bb911b02ae46b45664dc59b8a3412779cef320a633c46438e7b1f9e3bec78b8e4a9de72e7c7028845154a32ec8298bb7176233846788bbb17d62c2c7258efb1f9e39ec7798b07160a38343bb9025111a055c6828b290b8e3a6c0d590c316762cfc5b381f496672ccc69e911ea04b414c5f58e4b1df63f3c6788e7b223634125cfd05319e23f2c73d8fcf1df63c5c7254c879b8a341263fd0531cf243f46828cf118922d4c73f8c7f1c963bec7e78e7b1b8932ee65d8fcf22223bea65dd0531a0a32ec6788e7b190e2f8c6f88bb7176233845dd8fcb1c0a2114552918d1c1a33cc56b8b9f17e2392c5788c491812300c6228c05180e30746bf8f19000e1d2c83290250f06303c76a8ba11d5a357c76e8d952015409688d8d04973f3bbc5cf902515992e7e88d8d049b2b36548074df19f9638144228aa515fe424a643d05319e239ec7e58e05108a2a9465d8bb7176233845dd8c8720a633c473d8fcb1c0a2114552904b19e62b5c6828dc51be2341474d8d7f1aba36145948e4b159639e487e8d051bba31246048c0316062e4c5cd8b9f22363a448478e7f02ae303c71b8ba1212a47d42af8ee50e9639c48764df19dde37c48128e9a9be3446c6824f7b9be23dea738cd91201532ee65d8fcf1df63c5c7254cbb99762f8c8298cf11cf6341488d8b43159932ee8298cf11cf63f2c7028845154a2edc5d88ce11776321c8298cf11cf6341474d905319e239ec6828dc5168632ea566cfcb1c9a2b6e57f8fa4990f383457f8ef2a0a7414c6438adb1612392a870cd3521c12b6e8b68efb1f9e32d46668adb17c62c345668e712356453473d8add1d82461a8a6caff22312b3677d8fcf20a63f9c56d8acd229a3ba45688e7b1dee2dec6cf90291df63f3c65a8ccd1fce46ac670879f0a2a367c5688e7b116635fc6658ab91a0638845808d691c26) (q (ReplayFast.packedGroup 6 0x37b470e800d1cce3c946e190b69bdb46243558fab0ea600346f68e67233a47fc76391a51b76259c53a8b4722c9445669e8b2d1c35338e8868d011fca46145968d3d218a37dc6628c3519c630445ea911519ea386c720915b23fe055c52a84790196399c6f28deb173a370c6e88ef899c734047f29185165a34f48628e1b19c600347338c21183e3c946e18b2d1a7a456c0ab90c09c3747ec2e18e1b22b52d1e6fb8c3519ea39048ad875b09ce16cc4f08b471eae246c683510d988e44348aa8c74a21b34047f291851b4e44327f2ccf51d2d34068c28d011fca43145dc8c1717d22fc46489179000e3b7c70e8b251d2e46246718c111f5641b467f8e5b1c560e4c5fc8efb1f9e0854303917f1c0a311c5a98e7f22b627840ab8c191b8e30f45d98c35233a4694174859d1e463f146e18dcd06ae29c48f98b7919f239046a68ced1d8e16cc7128d79206a259c67e4fe595fa33d474b51799bee331461a8ce9215a35fc53891791fca39025dccbb91bd2311c62191f11f5612c464990ac97732ef45dc81e119c63eac5ea86ab1fb9324e0be808d192547c66f58c1d188e2ef46218bb90ea62af476f91f11cfa42b46b6818b0a663f6c6498bd518ce2b3c0cc9008a3e3311c5de8c43177247c40be808d227e2fea680cc471a022b5c8c24d01a2aa31d256bd02b22b543168629184a2773634633913aa18b431456b834b1a0210046ff8cc5177e2e0c74b8e8502ae3ca47398de3042a3c5c7218cbd1d993c5e74281571cf32c942af90c2997b3c4c0038e2b1dbe2d446218dc3006a32f46584e739d2e3a140ab8b2520793a266d090c297072b5c1a591fb1706456a88ace8922293f967448fe4a21f3a248874ec19d8239ca720ce411cf1475e78b91d6a2cb3c5c8b251799d1245e28c1ce89230531d67308c74a02b3b0480a4fdb9e2e3f6a5fdcf1717f538568b68e1499273c5c6494feb9e2e3faa7f6cf171fd9411e78b9046a01f3c5c8074fdd9e2e3f72848cec12121341e78b8d06a00f3c5c80350939d82424a73fce7f18e9340678b8d0097072c940ab903c997b3f047888c1105d23eb28a9caf122a545ee69e8b2d216d431667a90c515ae0d2c74b918515fa47ec69e8b2d0b8642dc0ab915aa18b2b5c1a590c519cd47ce63a8e7f234639848f98caea18b45b45a88c47188638545a990c51ca645ec8f98cbd196143168b68c751cf2311c5a98e7f22b60e840ab8e151b9a30d474b91fb22aa170c862916d22b640ac70a50c59cc229c48d18e411a8a1a548628b771dc144368ad815715fa34f48864cbd970632f2904cb93173643b265ec73d197a055c9048caf171a2e54876510da30a00d48254ad7a11a46168b68e1519cd4236744920b22b63314581908d230a404a905cec122b633145f18aff241546de5758d3f236d3e0e33d909ca293365c8a44b418c060f547a94d2995d60da479e51c996fa4722903cd47132a481a5b1c27b215d2d865b08b631a51463e0ab918f16813ff65928b789edf3dbc7ae4ae39b1e319489d4d29964a34a279acd0f1fe134a668c8157216e430c6948d2304123cd45718ff29d473ff47514e5d9cba378a62ad1931bc52f067d68bc119c5373e6e78c551eb9412e59890b69b5f1e7c7d54e57a15e20b47df4ad98a9e360c7ae4acf98ce3f12774ceab1dd13956744910f15fe2b7473d8b1498eb0fbc30b8b4d1cf231d45db8e551862380a72ace7918ea2edc7528b511ca93b065528e899d1245b47604e79961239e28ccd199176d32466448c9095ab2b545678a8715b2395a744ccf51d1131167448b51188a394a744cbbf1d122eda7ffcc6d18622f645f38fff1bea1d74111865b1b5d2fae7b98eab16062fac581904b1ee637fc5688e491f063aac7748ad715d62b445948dff176e443475b8d3916762cf459f912d1cca092c44686e701c635d40158e311ec62dd45b78b6903ea384c73d8de31faa225425e8f529d6f3adc5ec8dff15a22bac5db8e131c9a39ec6478fcf1bc644b47328d75072e33246b089f923b92b5e8b68aff19aa385472f4f839d9a3e0a5f5ca8717ca45b457f8cd51c2a397a808ccb5199a3c0a7eacaeb1a1e3f52886c78319e147768ee91f4a0973aac7b98b0320962c0c7b98dff15a239248868eab1dd2404475b8aeb1a1e34645948bb717d62b5c69c910b1f9e3bec59d8b3d167e2ce45c98b9b19ea44b430b8e6517ea1b9c7f88ff31fee36a45918b631a66380c0158f631c622adc6e4846d211643b43808d810e563e2a885d0531c992b5e5ec8eb715d6343c68c8b29176e3a9456b8fcf167e2ce45d18cf5225a185c73287831fe23fcc8858da916462d8c7018c31186639548aa9061132a420c4108e4d1d761d72830d10b16522edc79e9061191e393256bcad115ad44367668f82a0972a1c5f29011a2da2bfc66a8e151cbd3e2e7c58f6fa13a15fa75dcc8f052e3a648fa506197b22fac6bc91f5000e1d2c830875d104210a4841900f0e363aec7304ad79cf63e0a7b9cdff1ee62c9456b8dff1ee62c9458c8bb71ede404482590151f9e2b7472491031d9a459c8098eab1dd244345818e5f22b238143c1815715fe2cfc59c8b9319ea44b466c90e30c2e2f645758ef522163fcc6478b2323ea001c3a59061239e332468a8ff11b5207743ae8e0308523c6c70b8e8d0e56428256bcad72096378c5fb81572079) (ReplayFast.packedGroup 6 0x364c25090dea1b731ac10690db213612845ff4e9b99e2055c74d8ffd212946566788a55232938fe6ff8fcf1bc633245278e3e97ff24746c54d879b2635946c38bff21be1d2c8564bff97fe40243a590ac9caf428484e80070ba6395a841cd9317bd436616c90d8a25b3d747848e09000933d63a9800d1d66340c64550ff8f3e210c5ea8fa89bc336048a14b499bc22d225f5d0ff17d5395687f8e54a0a743fc8295119a1fe44627b9d0ff1ee53f9e87f8fe6973343fc5cc4e77a1fe39da5dbcbb719ea185c5cd8b93225a389c8415005a1fe40128a0d0ff2281376e6ed8bb6991b420c5db4e49a1fe39227f4d0ff1fd1403687f900c989743fc6254fd7a1fe3f5a701ce03176d354e87f8d529d4b32347524fc1a25a2eda73dd0ff1cf53bbe87f8eee99a71b340a18cd298df31bc86f500b831642b2787c843210e378c3058f0e9ecb3d948054eab8f3e3ba26e0c8cf229d4786274816f1b064782894cd7b22514146637867b20a12be64008f3ea2530db41b1851517ae1e7c8949144a3632f5c8d84c8b86c6322c6b48f54a25343ac3a98d6922512f4e28a912e9dc713a47714bdf9aca2f7a7c1cc6d1b1e3e0a75cc2a722863ae47df4bdf8e9638645ed8bdf20153c160aa8f049e63145479850ef990631ec5c98b9b22e12d5e5ab8b97171e43ba7f7ccd920262f92620c5eb0ef23b7c6205135a1fe443c56e8e4915fe3b3458a4c41a1fe40143058f3ea20f441c5db4b8b8e8e06446308fbaa29f453c5db4b95972e31d45ca8cb097df439c5f28cd51cbe2fbc5f69104972b2e545c58c7d18823762781ca8721ce3c0c5f29134a1e743fc6ae91411fde43ca574c15719e13c0e5f78bed1e0530ee18f8ad89cdf37fc737877f110e20047498c3b211139fe5db8b511cfe30cc620914f9ca6453a61dced51dd133c66788bb69e43182c7904f87929a0b247c34c39987230ec23d900f18ce05f47df4e6d95d639b2875c79f21d53b9e13d8ee699b71e7c66d4f0f9b36371c787518186ce4602870cb2721c1398e7318ae89ecb2f7c60c8f6498c331845e98af8996332c430b4e539ca6185a778cb291de137be6e08deea2771eac89d4ae38a9e2b8a74bca5f1d2d2b666c78ad89eab35ec7aa51b1898646c271fcdad1c7d412e22b904a9a532cdc69451b78c1e46da81ecb25207947ae1a591ea9dab2bbc76a51db95de476a609cb2b1825444e6a18b6ca2432cb48904ca199423f2a847d08f22252f967558be49c5b43fc3668831190632147168c65054e3f042e98963201a38d476d4e2da1fe360c3668831190632147168fc315c63b1276dc5b51db53f0e418822703923f0c6518eda9c5b20c452085b51f8638b476d511d9aba10a488e4e9b9d36384a623caff1c2a33545818e5e9d4b3a945dbd0ff176d3a5e42486031ea545165eb91449b6335048594d1b9a3636c287fcb0721fe33d474b8c4716a639fc60f92091c1a391c63a908d186a47cc4538afd1bfa390287fccf51d2e311c5a98e7f183e482487f91fb1db21b3484691472416461276cced919ea3a5c8c2908d233232ac5978bb3216a34c48468ce71c0a38347238c751db233d474b9185233232ac59791891766448457e8bbd1b86456c3c190ff23f62c446fb8c35184239041b08ece9767339c7029189035646125decce71c0a462467a8ed91d2e4614846919919562cbc39c90c2a3133b6467a8e97230a42348cc8cab165e46245de8bb3160a456c7838c0f22ca2db467a8e97211a451c57f8e47183e43fc8fd918516a62f8c6628c471a6234dc6a18d3d191e424c57e889b0c5e259c6af91f32152381c7bf4e4799ea3a5c8c2908d233232ac597918916fe064c01a915b120a391c70d8b732185386e0ab915a983f307c0ab915a9db3055c8ad4c1f99ea3a5c8c2820f1a8a42348cc8cab165e42da706cc4722a937f68a38be31bee2ef46fe8bb30a3a09947064c219842307c5278ed91cf92c468c4908d228e2f8c6fb8bbd1bfa2ecc5778b111c1b424470650ffa1fe4614846919919562cbc8c4827f15de36b470d8b07160a349c8ad85c322a61e0c0ab90c304822b9479650ff99ea3a5a8c4d185211a462467a8e96a31346248fd8b2522b6055c81e5189a28e462467a8e97233232ac87f8cf51d2e46646558c4723122c946628bbf228e3ca46fb8c3d221a14744ca8e05194240548aa915b03163c646bf8157000e2ae41c98e2b1c42340c82d91bf16f2323c44d8e890d9a21ac53a8f311ad233ec6d1859d2056432287fd0ff22f6370c01a8fe512f62f8c5f88df7198a311c6108c431846307c307842d212621cc7b591550646032c43b8c751bea37ac7698e810942411a7f2cafd031600d4623915522b631d40ab8a71237e3ae4856517ba2f63f940ab915a9fcb2c945bc8fe503162f8c6628aff191e3bf46bc91f521262ae44398d009fcb3814673517b95fa456c0ab917aa05732947ce51bf96a6311c6e180351e3631d48f98155237d34067108d031d1144368a38be31bee33145df90991d163a3c8864e8991363a2280ad14717c637dc6629093202a44363d18caa9d133a247bf5189a31233d474b4e899ad23a2467d508da11a33d474b508da11a46148868c471a0240ac8ad4d01a2aa31d2886c48923f62c948ad8157207942368c2908d221a34047f29185218a338c88a8b2d1a7a308460f915b02ae)))) (q (q (ReplayFast.packedGroup 6 0x1c7c5c88fe9089a3c7262bd0d91c2647d477a919a9e6b43646248fe720a644144218ad11cf6304472a8bd51f5a384c0f08de923ea3bd48cd4c1199e2436462490ef1086062c7098e59000e1d2c55c8edf20ca38846d78bc11e7e440c6058c1115ea2f145e18d431dea186479a8ea118b6466c6d48dc31af23e4c67d8c571ad642848064e59a1b23962722d0d91fce414c882884315a239ec5eb8e4521b231248778fe717ae414c882884315a239ec74390d91c2639646248e13000e3b7c8a2879f1b16440a743ce551c263a1c003874b15723a6476f90651c4243fc7d49103178a2f0c6a18ef518b6466c6e18d7904f63e4c67d8ea11ad635a486e87a508521a4480790a114323fa2743d0d920a62b4473d8e1323ea3bd48cd4e459f5a384c0f08ef51bd247d48cd4e59a3ea3bd48cd4b95a1de31d45ca8dd71cb13f9e8298ad11cf6384c6248bdd21b233c487790531fce3ba45948e4515d62b4473d91051d0e3bd479e8f9b233636cc6cc87cd10a635ec1b690b51e76430c8908d251a4e370c5ae8eef16462acc7f8827b16a636a47898b630632001c55c8f1120ca38847508f55196235ac8508e02a1633e2485890b91a823a3464683730b4643b28cdcc4915b62f8c8cd4e45a0a62b4473d8e131892414c7f38ee915a23a1c8828e7b1c8a3bbc8778bdd21b233c477a8d7f16522bac68c8b3f16722e8c8aa8f9d1dfe3fcc7298e371646425413d91a123ea1d2c55c8e211eaa35ac80883611e5a1f3485a90c31a4e370c5ae8ff11e52380a808d0d91e362eda794cda92139391686c8ee91c8a384a743d05315a239ec7438e12a0a7414c7028f2920213a1e86c8c4915a23f9c73d8ee91d0e440a794cc4921323ca47478add1cf52e966789053210e2cfc59c91089d1b43bc6578e8d21de32bc5d28b8f1daa45f2746d0ed1d1a2e5c63e8e529cdf0ccc3708c8d163631d2903ce191a1e481a76acc851ca52c565ec8d61162931566788c55210d2d5e6c7872b1e4d31e663c8e58a1b731446298c4f23be436c0378fb298f331e46eb4cb1a1de31d45ab8cb0a28743bc003914303163b547f54ae998922bfc5818bee9e07312470a8aff16063c0a709cc491e52384a73bc3a119e13f364828cf09f0b038c6784f8994aa33c28f9c6e719e139fe4468cf0a1b3055c6784e19849633c25eec78319e12f6e5ed8bdd1ef93f6e7748f2189fe3c82789ce991e253c865eb8f209ae3360430d8e7c98d7313c7ff4f9d97262e6c64151438d2e450a6f8cdf1026a3e743a94ae79a7a2cb45b64eb39d662b9a818cd1515d640c25e7c36d1dcd2f366bf8e7c9e8b24143c183691e8943465ec90d0a20b31248824f6d9892303c7814d539aa62f6c7b64d5398923b7c6a98bcd179e3ea25c5c65d171531ee6248c5d18f631ac6254c4596762cf47184c33975e2eb46198007188a402c6b88fdb1c323fac63590d8988b001c73e4f5382c23d4a641cc7d190a373e6eb8dd29bb732346ed8c311ca530ee1b8863d208941ce624831f1b0622bc1af90731876373c6254f0d9e1a3cfa63ccc7919063762624cc4922aa31128b8d1711cfd43be8778e7e96a72d4c8f95209a41239fa5dacb53176945f68be8e7e96372c6c73f4dd996a63762746ce8d1cfd374e6e98e7e9cb32d4c72c50eda1da39fa657cb53195d2f860a18d5f1efe0d145f08f890a223e1276ac61b215d3ff66bc8b629d57439c75590f49cff2d4c39e8e7e962b27e48675105996a33347f3910499a710a463751a18de609ec8d091f497931e7c6ae8bd51cfa001c55c8edf1a062f247d44ed199e229547684ed398da1d4c55e81e11bd63b4c823899b1b253cee6788157164a351485a51a398ba31948a74fc199e2055c7e08cf102ae1cf478d91a29f832d4c73f8f1b23453f0e6788157182e2fc460c908f1eaa38dc77a909497632ec46568fc31f822e4c5cd91711afe2ec45438f291f9633c45788f3b1cfa334c003918f1dbe43fc7744f3b9e763f3c5438cf1195a10046ff8aff1afe2ec479481570f062c5428a8ffd1dd23bd481e8ed5222e2b6c6f18e931abe3f3279dcfc116722c945438af119e22cfc2af8d191fe62c8c656840117262e6c8b88bb11e52055c3c18f3b20a63f048779155188a2bfc5438e7715a239ec581913115d239bc5438ad11cf63f048779155188a2bfc73b8af119e2333c7e090ef22aa2a1c5688e7b20a6311457f8e7715d2334c8818e871c25333e8c78e129cdf3ba47268b252226440c87f8ceb1e253cee72a8f19000e2ae4715906b1c42340c7fe8ef5207a430c56d8dc319163efc788816f0cba39bc79d4fc3880237fc8438fc3176233c40ab8be31aba3bd48cd8edb199d3f0e72a8f19157238846818bb1210e395467881571dea2b6c6458edb82de40f48444ffd9e320e4c8208ab91a0638840038edf1d7a111c5cd8fc1172633c40ab8b39164a2a1c5788b3f1e3643b468c8ff316462ec47948eff1c6e45c46bf879f1e1236bc57c8c8b009617c484a8c291ffa370c75c4cd395fe3f048779155188a2c0c5439131195a10045748b9b172635fc78980071572340c8798e4d1e36334c8765171811a05f48b84e279afa047c7af4d8b99e2055c592911295b32b6436681431b152f465e88bcd2011386629990ac97db30745f6900b03160e4c70c84471bcd2ffe4678f10a1bf35846af8cd89b27) (q (ReplayFast.packedGroup 6 0x370c0864d459a8a350465a4b6398ca30746bc8b630e962f7c8418ad5189a3ae274ac8c10afe3d747af88351d29314e72f8cd49e5f171c7974e5798ca395a56cc005041a363c2a78c6515b2426a6b8caeb132a3cf2764cec91ae2411a628ca7b0de22c72898d1311c2a393487a8e7b19413b467748ed121cd3c163ea8f04a1df05545ff4c5598aa3332587cb0f21de31446298c4f1aca30c46178c1d1b0239f4003874b15720e4c6f48e9917be418c833905720b238d44bb8f5f1eba20d486d90ef1b02313c6298e7d157238d47ae8f5f106a30746288bdf175e0e4c8208d650e962f440038cff186230bc18f81431d46401c8778d651862357488e8f65023e403a803d007088e3af46528c29201e3cc48ef8bc70d22005c4518fbb0e3e4022798cd831cfa062c7988f13157235a40328e211eaa3a540028f5ea1b7436c8078e27194a3d942fe8ea31ac63ecc5f1882117b23b0c7de9009066622ec6aa90c71875450e5879142a1b343645735031a06233c27a2cf4519e13db67b68cf0988b33c43738c8f005611b46224c33961e30ca7a9cf851ea541ce66690ef19e2360c543831f20e63dfc8978d171abe344c6078e5c9b633e246d84ed3a1de2c3c76950b7a1b242da755cc491d55311e6248c46988331246204cb999723f3a74bcf851d2d43ce62490f2a39347246785037a1b240da5f7cc4917dd44c662491309cf3436473c5135989244d268dcd1b19e13c3e7878ccc9c5b31247164beb961e31245f54b6196c233c25a9d0ef16a5459e624916696833e145a0518fa31e33c2694cbdd1a5146de8db8cf0a20731248814ef19f9e2f7477850e19f12438277ad0d91de940f686c903ca2a7454c67851a797ba469a5d3cbdd174d439e62490e69f6b38647da51db97ba476a736ce6d19e1304e86c8c12a40b3e2490251d7a1de475a8c9d19319e140166249004a32f465c6665155a1de45528a0cc49228137668778dd89cef436477a4ff19fe233c287bcc0f19e133266648fcea10f421c6664feb961e43bc7f54fed961e43bc7f65047a1de2c3c8234ad5a1de2c3c80750f1a1de2b548784c4ba1de31246254fdd961e3f727ebcc491fad3c6e86c8f1a9f9b3f3487b8ccc9d273a4c7e74de39bc6333272fcc491cbd425e6249096a133312484c4e8b98923a2a87acc4921e93fde7fb8cf09fe73fcc6784cafa1de32ba88bcccd222e33c25b6d0d916d9339673b8ce4a187436486150b99f1242e27c8ce191f2142ce7c490b2a3e747cc7184ee19cee3b827b4ce771ed13d3e7c28f4e9e9b3e147a64f3d97ba3cf279ccf851e712c767e68b1c9e6f3f3479b4e7f9cfe07d2799cbdd1e653cbe5ee8f2ea107001c63d9082a27f2d446ed500d989243bc62e8c652019319e8778c5d18ce44fa8cdcd83063e229c5714f838e563e0a65acecd1c253f3e7e78ccc976b43bc5da883718e939ee6348f111e260c62829ccf116722bc459f8d1a999b33348298ad11cf632d48cd4b3599e2352459a9108a337414c5688e7b2336436477a8e1298f300d463a4c83a1de320c63c8e52a33743bc624905315a239ec8cd8c81199a2c9c59f8ba3195a45547ce84011ca637fc6468fe72226440a658ccb1190a2e525a1d0ef17ae2e8c8aa8f9d1ca62d0c64651139c2643648894fe7989233c486c8fe720a644144218ad11cf634646668d490f3e1bcc66d90ff1caa44a467a8fa915f2384c57a8c751fe62dfc8259088a1ff1e7c87f8d5d204e0032640d05315a239ec6668b27196a2cec8da4cb59a7a384a8dacf89236933366248fe7199a32d46408be917e22e6488791ab15ba338473d8eef182a43646248ea517d22fc48478e371832305c6448b2b1c26444c01a91031d363acc7aa4c81989243647f3905315a2441473d8eef1902478c6248e131cb21e7c6c591029cb3312486c8e131cb22ae47108de907262c9460884890be2062c42191a91c262f8c7e0879f1afe2ebc5d68cf102ae39f43a58ab91c42340c7e1900719163bd456d51a9a2063bd48d4919b1b420f646bc8f931fb240ec4648fe2a3c739545ea8e1323c6436462490ef1c262f5460e88430f3e182c5e28bc31dea440c8cd8d431af209ec8fa8ee718b6001c3a58ab907263a646e18edf1c5641947108bc11d4233ec3708d671ad635a486e8c391fd23194751907100fe1c7c823808d1f7d478e8f18ef52335320686c905315a23bbc73d8e131902414c5688e7b1c8a3f9c8828e131cb22ae4710800720de41946f4818b1e6a210c1b683d91af23e4c7f18ca521d6302c06b861918b22b7a875cc4920a644141b68e4507b235e40c58ad11cf63f9c7098e591572388467d8d6921d6362c8814c819dea466a612c79f184932265f48bf1211e38dc6448c811b0235e48be8e13041e3a6a60acc4921b23f2c702884317d22fc460a8c1b182e384c7d68b251762444c86a4fad97ae1b846348fad157a07848048de91ada33a261cca191871316662c89c51c51391686c8c4921de3cd47228c1d1fce414c882884315a239ec72a8bd51c26315c003874b15720e4c74c8edf20ca41a467f906b1c4243fc7d48c612206136c5e28bc3178e350c77a8c5b2336370c6bc827b1f2633ec7508d671ad635a486e8c99194a28646518b91201a18647958c0d01ea3a8a64ccc4921de41a4630904120d633fc8238c9905b201fc8388f2b1d46) (ReplayFast.packedGroup 6 0x2c9c57f8b3b17262e6c8aa8e8b217242cc69f8cd92362441c7744b7fa1da2a1c5788d1916722cfc8aa8b5918ea2dfc5958ff296b32e6c5c987ab1062373a883c51d227e09ac1758dce9bb7376c642513fa27e2d648834ddb9bb643b45a69183188e450c28a8a8722fa2bfc8aa8c8321be380a8c1ca8722fa460c8be8b0d15fe2cec9024ddba1da2d348488add1c923934641915522fa384c7668b271f3a311c7018d8f1bb61e7c28a912d1bc646c48438fcd18ea2b6483990491c1244fc64590e09bb7424456e8e4922aa2d446418e0316762bfc7098ecd164e311c5868f9d1c2a210c5438ec11a7e343c8da8ddb23ae424456e8e491676384c7668aff188e2c346419155167e2a1c68c860b0e563b8c06d84e91e7e421c6208f810ea607845788b3509b237ac63a8c671e21475e6f18c55200631b48eb8abd1dbe3b4c6dd8d9318ea3a5c7c88feb1d26367402d8df0a36346c489490e1176d44b66c18d8f0d9a1cac8964f398ae609fc79c4ba795d62e9a8a1d0871906380c8aa8aff150e2bc428a8b0d1b0634647268e15174a31d456c8e0922861454366816f1c3d450e6f185731eda3fc46648d172285437e8618de318da363c6c18d9f21222b747248e131c2a3b3484c8e8b1dd240c466490df028601cc7b7854f18ea34a428e8f7f227e2d240c250c398da363c6c186cd0e56430a8c1d18322ce44d47318ee8a40b424456e8e491c2638547668e8b1d822c9c774860f24093b8e8488add1c921cac7718c8d1c2638547668ec1164e34fc8da4e63a36e2bfc66c517da2fa4822861c67b1edd45f66f9917d1cf2430c7318f4d22fa36048029167179a3fbc6a18b2516d9430e2e18de29cc745f473c8e63169a45f47a68d81200a460c7748b2f21862bbc69b8b6ca18745f473c8dc3210e30bc6418e029cc7170c6f15153964a454c8618e62985f30bc74a4bcd9b022f341a586cd000e2ae46818d5296c32bac5b08ff09a6f34dc6918b19167e45547ce8c8315d22cc47018e0516b631d45b18c8e960b2c145838b3698ab37fc62a4ccd9a4238fc6664cb9995a32e289acdff22693c3e6ff8f0e97d734845f54c499bfe312488c4f739a4231247b94ef19a423bc27e7cd211f9e2f748de4cc99a423322843cdff210d39266ff8e489f9b37fc7e64e4d9c9a425a749cd211d25378e6ff8de29cc72c1c5828e629c6f425471b51179a42445a642ce1515d145f66f98f4d241236048028c4698fb31f4642917c98a7323c7028ae8a16f2bac79e4e959f063a527f7caff1fdd3d367a690b718a62eb46f490511de9314e5438c531bfe39a4828818b1b862d345ad80350b86378c9048d211b0242bc0038ab9189638d46c78f5d0bb2445a77fc0070e9638ac6ad8efe98a74144629818b1861314e5d68de91deb3ff477a8c8f15fe2c0c7028c52a0a300d45a950ed97262e6c8764c319bfe421c6188d81241130c66ff85c31bc600d45ad8b4d1b8642bc003874b189630c46368f8320a232bc56a8eb918f1312e7158c4b1c06317c62e8fbf196142de85b90971bfe311c5438d191c9a37cc8aa8f2f0e9630948438af1174a403463a50b7950e346462390b715e239a46c650b79be637fc0c590871e9a320c85b8dff169a380c63691551e6e1d2c7c192089e6f378c52f8f36a16f42bc6c09208a2a7454c69390b69e9b39e47a64b3196622dfc7f9514382863dfa7a6cdff212e2a1c68c8f4d210e2bc47268c471be63cbc8aa874b174a31d4806cc831be62d345ad8e03201a450a5d2cdff16562e926c6d0971bfe2d447268e151f3a37cc57f8b3f16724554745914f1dd22ca47f98ba516463cde8a18c749e9b30945a68f4d1b9a2d4c5958a7b1e6e2df46c64f4d99063d347018c6922853d365a68c831c06455463a8f4d1e26279c2688be1188d3d366418b4d1c06311c8aa844703162c1c5828dff195a2d445a690911c2a3d34904909915fe36047458cd9215e3ba41c98b371bb62fbc6f38de319720efc7a94df397263632612cb5117ae210c70a8c471f3a4824586818b15fe45546c08c25229e43d46f98dff1a4245544218bd7000e1d2c76f8f831bb22f045a18de318ea1c5c4ff8e971d25450e6188c472412062c6c0854f228642bc75c91df1d323fb26c6d20917361a5c30d8dce97c337fc6908d7f150e3c6470a874b157248246818aff1b1e3a2c7748f831bc640c45f08cc89e9b38545838b051bfe424484c8b51169a482457f91551b023a2c66c8ee9166e0da46ed8de317df1cac5f74dff9bfe348665684009e5f062c65b4e959b1e37863a58d811ffa378474a4b37932a1c6c59b8f2f1cc54016802874b1cf93c362448f0c9d930c6474c82271b023b22870d0e119412fbe6c78c6d0cf613a47b74ee39b1e3b8a641cb9b17462e4c6414fcb9f9638145818aff17dd424657f90909ed311b47b48d2123e52dae38d8c509e9f3d3c5b58f4ca1c3438464750c38356430a6d8cdcd1b6133966a784b319c9400e5eb83331781477e30d8d81031642bc55c8e350e96477c8018be31b1a3d74850806f175e13a48288f1e975f186c5874bad975a2ebc7ee4fd796fe2cac7f94bdb97b63f5c7ee8bcb1aba3df271bce37212d37665eb86e1178147266468e8d2392320c6ec8b4f227d2cde59b871b1ae13bfe8048ddd8e3e3efa7c3cd9713d63e1a84bd0971bba3bfa7d8cfb1185e))) (q (ReplayFast.packedGroup 6 0x421c5ec90e710422c7c7078d5d20062faa58dc3d5227e1a5458d8c7522e23ff40038e2b23023a4c5a08d21232d37ce58590871606439c5ad8b511f3a45548a78de321da37cc6c08de1213a2bfc6c28d811b1e421c6368bd91aca2a1c6358cd3201227e45fe8ad506e233247b28e0f2062047c7748bcf17863ea284ec74b1cf937866c78c6d1bc22c3c84e4ca19942393258dca7b16352fae5f590f4963714fc58d8b1c985f30bc7098b0b15fe2d448aa8f9d229e2cec59e8d3b17362e4c5818e4d1c2a323c8738d7904f62d5446791a322e23ae48578dd7000e374c7158ddd1b0d2d565a891551f3a453c5cd8a871a3231d45aa8aff1af235946e5908717b231b433d8ebf1ffe36f421488212392383c4998b6b1fb53afe13d8d790e963afa709cca11c992d565788fd6985f2d4461791551f3a43b45ac914f23462bfc1e58d8f16aa39245ad8e131d9a36047648de11d723efc56a882d0e3e361a617ca87185e2bc468c8fd7a2aa3f5c63a4c2f96aa39245a8908722aa3e74876914f0e56384c7668df3185d2f8e5f18afe96172c2c57f4d859b0a2bfa5f3cbe715fd31966e68c6496632cfc59c9155166231d257fcaff1e36376a57fcb4d15fd3f167bd8fc495ff320c7018e4d1906455459e8b3b15fe311c70a8c851e06376c8f98d41164e34ec85991b5191e37340848c8d18ea3b4c705880118ca130c6cd8b0d213239a462a8eab19b233d47d54e0b9c9a376c59e8b3b1a76323c769915523e6350459390b3021231d46428c4707b2320c8da8c8d1b9a385484c8aff1c162c347818da7240a3ba46bd8af11cd2111c5ff8de307aa345c5d38f391c123f3c7498dab1715319663288cf1e192ffe5278bfe9da745548f98ddb1676350459390b3021231d46428c4707b2320c8da8c8d1b9a385484c8aff1c162c347ce8f031b4e421c22383631da6221c5a192051dd22ffc6f18ba71d26460409a915697ff31945ff8f5917a547ce5a68c8523e62a1c6288af11a322bfc5818b93173645546418e031fae31d48b88e15188e39347458a8715e234646ed8e69088e2e9463a8ec118ca3a2c6b288cf1e3230746cd8eff20153c667868ee89d83378c62a8ec11afe3c6428a800715723b7c6818d171dd236bc7848db30be236ec5a08e92a3e732847264d3b9a7600ac23691f29faf2ce459f8fd69a2f15cc578827f1fe23d3c68b8dbb1efd3146628909115fe2c0c8aa8f9d1906380c6e690871bb6372c70a8c471d16111c5eb8c470316421c6368dcd150e376c6e590ad188e38547268dcd210e2a1c6ed8eb5240e111c0c58c6d1bb6402c3a583931b26411c26c91d51889481e89f8933240e31d476088cf165542b66f19031174e332474990ad00e6365c00390a11c5641b48c08fb097af3ba45eb8f2f1cde470a628cca11c992cae0aa8e7aa123424457f8b0316762e4c5cd91551656376c8b88c7518a21bc46d98dcf227e2dac29f8de3210e376c7268e15188e3a2c0c58ee917ae47ac3058fd11d82323c6a3802b1ed12cae6508e4c9b9f14942198dcea123424457f8b0316762cfc8aa8c831c062cac8778ddb07aa421c5438e15188e3a2c0c590ad000e3b7c7158f45196e3ba463a8bd7178236cc62850ef9bc643bc70a8c4716523a2c6758ee8a1df421c6368e15188e3a2c0c58ceb1dd242b40038e2b21de062c8568ab91a06376c3788c5114f62dac25e913f1cfe2fb45e98b7719723b040f98ee0a1df43bc63a4b2b99423932848caff22aa42445948b2b18ea32dc6508e4ca123320c7018f9d22aa2c0c57f8ddb21222b747248dd91a76351c75a8de31a8a3e748aa8b0315fe421c82290b71dd2393470a8c47191e44a47604dd99bb233948438c6d150e376c70a8c471d1633ac77491311c2a3a2c7748c471bb6314466a8b6b014a44d475e4cd5950e385466a90911d163b0472f8ee91a1e2c147da913f17da32e2898cc75119e0554898917d17fd33966508e4c9bb337646ed8de319ca33248438e6d210e378c6ed8dcb1b8e314429f913f186641b47d891489cdb31d470a8c47088e39b45eb8f2f0dc2470a736ce8b210e2a1c7368ee91e262e9c18c91811d2537666508e4c9e8b421c5d38e931e8a460463a4cb7a10e38546238e8b03163ba465b80071dbe376285bd087150e2e9c85b8d291d2622fc63a8c792301411657f8e151d153ad66ed908718da424456e8e490cf635146ed8d471a7634c47268e15188e323c76084471cfa1bcc1b68f1302de3ad41c990452136281c8924e6d9d1639b4760517da40e31e67158c33227d44d689f81351d2533ae8438f2119d63cba736cee91a1e39b26edcddb22aa44d48768b5918f239e2598cb1915e22cc289ad1352122376c56e8e4922fa3f2c86c8ecc9e1b182c78651359bb6436489a4dc19b5a37047875135950e376c8488add1c9245f459c8ecd226a31248768b7f165e2a1c5788c83167e2c945b08d1b2206380c8968de30b86454a597d1551bb62c6459f8b3915e22cc463a90ed19063ba459790531cee43dc7f990371c0638dc6648b23231e440c6c7854f1afa050c6d48f6e96ff2a1c565908716fe2d8488191291d2238da5b0cb25206d2dfe592908719063ba481b910316fe349c5b08e031cf2170c8618de296ff2c945b64ddb990a376c5bf90871bb637348be909115ba39247098e4d1c2a311c76692092132) (q (ReplayFast.packedGroup 5 0x2bc48c98b351bc631d47908abd03c237ac78290f1119e3c9a593cb27236a42cc5a1913f1b9a1d4c55e800d1dbe0ccc4108b1518de38d42f590cf1992411c7de8d6f1aa2353c6528e0321da31ac7af50879a922c6469f8c83167e2cec5438d19210e31545938af11a3642cc7eb8c651c052f666428d4916162c6457f8a871a322c9c5ec8af117c6378c2b98b0316762cfc8aa8fd71fe62c8c70a8f6d21ce33247748ba71fe209fc7498f3d1e9e349c32e913f1b7642cc07a8fcf1b9a3f125f1cb0b17b22f8c5818aeb1a922c645438af11a323f5c6418b27167e346c7019155167a2cec0b78da71a9236b45688e491a3239346bd8873149e33348cd8d15241235147664d7b9b4e2c64593913f21c214746bd91db217242c47498dcd0d9a01845714aeb9dd238548734bd996162f8c543908716062cec8aa8bd916162bfc58c8f9d22aa2cec5819087164e2f8c7268e1521ce3ba457591e1200236c49044aeb95fe369c58c8a8715d605bc5938d5d227e2ed428e90e102aa42c46be86f30d9a0f2c7be913b1c5a411c4d24bd99bc62f647748e1521cd2f6657f8b1917b22c9c6ae8aeb206233244fc8f3d227e08b477890d1219e37bc6818dcd21e634c48594f3d963222fc28e8f3c976b2c64593913f18ea14745da871b217226dc7994be3950e38545f18b0b1632459c768901321ea469c7744ed196322c2c8db8ed09a93352458c4da79b4e2c6657f8b1917ca450400391f5194239dc6294ecd9a9e3fda58cca8715a239246508b191d9a32845ad8c13207a378a5adcb5b1ee53b367668c49167e2ce46418f8315e22cc45928b61207a346c7f991031bc63c6c7018b2321da233c6c186cd16b2363c5718f6f091236a48c78ee89f0740f46f18f8316c2440c8438f9d22aa2e8c0b78be7229d3e0e78d90ec97cf2f9c5f186cd1b063e0c5ab872b030a0c8c5ed8f749827304c78d92089827304c87b8a871b962d4c88b8d911b022c945788b5116da39e46938dc31fe236a48aa8f9d1662395c8a750f7950e2bfc5a88b3121ee33244fc8d6122aa3e748a788cf22923e1a7b9cca11ee62f8c6508f1b16a22d348438e9516a631f46508f1b1d2a2d4c5a68c2e98fb31f47468caf1c0631d446781551b8239ea7b9d03d1bc539ee73d8f729d2b304c6504c2fa10e30bc3958e94985f320c7014be595fe31245f24ca1990a32845858aff185e378c5cd8b9316062a1c68c8e4d1c2a439c6b28af1232615cc7eb90f522e235fc73e8bc9000e2ae47748d0304fe43cc6dd8f4e9acb2d447ce9155229e35945848b9b17262cf459d8b031bc6421c6368df31b9634ec6478d7904f62c6c57f8b0b17c6) (ReplayFast.packedGroup 2 0x69e8c8516da32145968b189a7b321469e8b18990b32145858d4916322bfc5ec8bd5150e210c68c8e1515fe2a1c5ec8d9f21fe39345658bd91b362c646d38b0b191e34d4581919521c2010c01590bb0441385670a8f9d16062cec59e8b3f22aa320c87a90e71a7e343c7fb8d33210e2c9c58c8a871a32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x181010000000000000080000000000800800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x181010000000000000080000000000800800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  exact peel_all [8,34,47,59,103,160,168,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b80,b84,b87,b88]) rfl
