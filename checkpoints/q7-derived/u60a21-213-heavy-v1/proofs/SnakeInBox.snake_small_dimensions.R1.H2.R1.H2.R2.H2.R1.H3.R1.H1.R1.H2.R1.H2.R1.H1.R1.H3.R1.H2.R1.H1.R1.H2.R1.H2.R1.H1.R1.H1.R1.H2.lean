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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4407751)) (leaf 4211023)) (.fork (.fork (leaf 55530505183301) (leaf 85222151577731)) (leaf 653))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 4407687)) (leaf 138005018599603)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 53332287234073)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53328528777233)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 130307497500845) (leaf 767577834835439091427274276902)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4440541)) (leaf 639)) (.fork (.fork (leaf 4522497) (leaf 4292941)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 470624609051)) (leaf 57039645)) (.fork (.fork (leaf 57729796874309) (leaf 53286355050)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 54139323) (leaf 53689057392)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 131403384741935) (leaf 4440525)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 440556167885)) (leaf 66526426767385)) (.fork (.fork (leaf 461496689413) (leaf 4571575)) (leaf 4325655))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 95118293082253)) (leaf 629)) (.fork (.fork (leaf 4506031) (leaf 980510172086854270676569718796)) (leaf 66528037642343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 91818415939715)) (leaf 4424105)) (.fork (.fork (leaf 55531042021381) (leaf 1163730740281207899548793618518)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 460154348287)) (leaf 132505178546321)) (.fork (.fork (leaf 95115071037453) (leaf 443777786579)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 54319569)) (leaf 138004481663099)) (.fork (.fork (leaf 4473237) (leaf 461630923525)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 123709085573325)) (leaf 464315605771)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1105924)) (leaf 4588013))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 95119232573485)) (leaf 139105067245805)) (.fork (.fork (leaf 118208171532423) (leaf 1218209169838954549289179250796)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4292929)) (leaf 44532435656719)) (.fork (.fork (leaf 124805644050563) (leaf 132506252353737)) (leaf 121510062301381)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 132506252353681)) (leaf 105015105904807)) (.fork (.fork (leaf 4473239) (leaf 137996964618331)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4571543) (leaf 133605898084451)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 58399683) (leaf 55531042086981)) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 35738221977645)) (leaf 56908557)) (.fork (.fork (leaf 4571561) (leaf 130306960629963)) (leaf 861672762837928402911926845468))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 48933972287513)) (leaf 4587977)) (.fork (.fork (leaf 54909465) (leaf 1208304440598833875863278780520)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 950815326183454880137596502112)) (leaf 80814775779332)) (.fork (.fork (leaf 58384665) (leaf 141303419347177)) (leaf 4260129))) (.fork (.fork (.fork (leaf 55450203) (leaf 4391277)) (leaf 53332555767885)) (.fork (.fork (leaf 29138736029701) (leaf 1129071441495734758279226654792)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 102814874558491)) (leaf 136905372803273)) (.fork (.fork (leaf 4489613) (leaf 4489713)) (leaf 4424093))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4555249)) (leaf 66526426865737)) (.fork (.fork (leaf 15940171481205268579) (leaf 4506057)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 38521659407)) (leaf 5014110)) (.fork (.fork (leaf 100617059377319) (leaf 4522395)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4506059)) (leaf 141303419347153)) (.fork (.fork (leaf 53331750035473) (leaf 585)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 451160662759)) (leaf 4506001)) (.fork (.fork (leaf 112706183635021) (leaf 443375084243)) (leaf 250))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 475188568873)) (leaf 4440531)) (.fork (.fork (leaf 139103322218653) (leaf 66528037642313)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4260121)) (leaf 24740152582149)) (.fork (.fork (leaf 53330676293661) (leaf 140204578889967)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 85214097530899)) (leaf 72022507970563)) (.fork (.fork (leaf 4276535) (leaf 70926889590881)) (leaf 137997098901611))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4440469)) (leaf 68727329169461)) (.fork (.fork (leaf 57465681) (leaf 4440571)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4555259)) (leaf 58006419)) (.fork (.fork (leaf 641) (leaf 62129454243913)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 688339999733882083300511727622)) (leaf 645)) (.fork (.fork (leaf 4587981) (leaf 65427854876743)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 841863304062557166928214507588)) (leaf 58383297)) (.fork (.fork (leaf 132506789388457) (leaf 58384767)) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4309263)) (leaf 583)) (.fork (.fork (leaf 4424185) (leaf 139103322218709)) (leaf 53942691))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 4538781)) (leaf 99509627953173)) (.fork (.fork (leaf 99515801968661) (leaf 86322064891931)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 87421577519247)) (leaf 132507057627309)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53328528744465)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1025081454921766890906921844766)) (leaf 439079592649)) (.fork (.fork (leaf 4456905) (leaf 99517815234611)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 62129856700463)) (leaf 70926889525345)) (.fork (.fork (leaf 136901614280873) (leaf 140202833862863)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 42951385169)) (leaf 4522397)) (.fork (.fork (leaf 4407767) (leaf 53332555702301)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 827006209981051255601953849358)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 113811198697607) (leaf 577)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4587983) (leaf 39058595863)) (leaf 436126442177)) (.fork (.fork (leaf 4260169) (leaf 4473333)) (leaf 4522461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4456897)) (leaf 140204713140347)) (.fork (.fork (leaf 134702591025205) (leaf 56154801)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 4276485) (leaf 54155709)) (leaf 128104447402121)) (.fork (.fork (leaf 99516339658901) (leaf 4268551)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 125906229502117)) (leaf 4210967)) (.fork (.fork (leaf 623) (leaf 1242968575382764907675556167798)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 127004935774343)) (leaf 4588001)) (.fork (.fork (leaf 118208171548823) (leaf 123709085573321)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1119166712108022117865006071876)) (leaf 455456154355)) (.fork (.fork (leaf 53565813) (leaf 46574649350)) (leaf 671))) (.fork (.fork (.fork (leaf 470893077275) (leaf 137997233135739)) (leaf 87420906365063)) (.fork (.fork (leaf 127007083520135) (leaf 130304812884013)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 226)) (leaf 54494462076)) (.fork (.fork (leaf 647) (leaf 72018481422339)) (leaf 4260225))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 4473337)) (leaf 114912858317001)) (.fork (.fork (leaf 70927023611969) (leaf 4506065)) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 57826173)) (leaf 133605897822307)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4243717)) (leaf 56892171))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 70926084087873)) (leaf 46732801122309)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4366867)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1010224359954776731096469012504)) (leaf 114912858284177)) (.fork (.fork (leaf 4292909) (leaf 62126769446957)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 673482904471784551806394269704)) (leaf 16480616639220310139)) (.fork (.fork (leaf 137997098901619) (leaf 87421711769627)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4456929)) (leaf 4440461)) (.fork (.fork (leaf 139105067245789) (leaf 107212249784323)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 455724622579) (leaf 16476112489837125755)) (leaf 85216110796811)) (.fork (.fork (leaf 443643552467) (leaf 47380054034)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 140203907735759)) (leaf 53331750395977)) (.fork (.fork (leaf 96214716899367) (leaf 46734412161093)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 466060649233)) (leaf 4358529)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 86322065875085)) (leaf 62129856897103))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 58384765)) (leaf 4276533)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 57990033)) (leaf 4596271))) (.fork (.fork (.fork (leaf 673) (leaf 122610110881991)) (leaf 98416693764227)) (.fork (.fork (leaf 112707257344069) (leaf 66524279119897)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 55810695)) (leaf 434515632827)) (.fork (.fork (leaf 16516610251866202171) (leaf 15971647750865510403)) (leaf 4407803))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 101717107974297)) (leaf 51944013910)) (.fork (.fork (leaf 68727597867061) (leaf 458677773053)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 41743278143)) (leaf 57449295)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4538773)) (leaf 4440493))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 135805324288227)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 123709890896077) (leaf 4358455)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 128108474425541)) (leaf 53778831)) (.fork (.fork (leaf 4473267) (leaf 121510330736797)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4440523) (leaf 688339999733990172990103502854)) (leaf 85214231765019)) (.fork (leaf 655) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 136904835899593)) (leaf 99517816021045)) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 134702859460661)) (leaf 4456927))) (.fork (.fork (.fork (leaf 58384713) (leaf 911196409186092210184164016176)) (leaf 4407731)) (.fork (.fork (leaf 4440475) (leaf 62125695688749)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4334095)) (leaf 16516663028425121947)) (.fork (.fork (leaf 56548065) (leaf 92919001325703)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 4489723) (leaf 53385567)) (leaf 140202833862815)) (.fork (.fork (leaf 136904298930329) (leaf 57432909)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 89619526868995)) (leaf 48934106505241)) (.fork (.fork (leaf 119307280507017) (leaf 55630449)) (leaf 4358453))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 43433863553039)) (leaf 35736342749201)) (.fork (.fork (leaf 141304358969569) (leaf 138005287166179)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4538829)) (leaf 102814739554331)) (.fork (.fork (leaf 106115691372719) (leaf 85221748859011)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 1238016210762704572061983604852)) (leaf 4424157)) (.fork (.fork (leaf 123709622509721) (leaf 30239724199943)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926084186217)) (leaf 130)) (.fork (.fork (leaf 4538769) (leaf 85216110796819)) (leaf 55056939))) (.fork (.fork (.fork (leaf 4489629) (leaf 679)) (leaf 48934106603603)) (.fork (.fork (leaf 61029808365639) (leaf 124806046703747)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 62127843418185)) (leaf 134705007239381)) (.fork (.fork (leaf 42334217707533) (leaf 4538831)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 53331750363153)) (leaf 46843117578)) (.fork (.fork (leaf 4391271) (leaf 1188490447982663666200514658400)) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4243757)) (leaf 52883652708)) (.fork (.fork (leaf 42682916941) (leaf 14844950634499)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 54712833)) (leaf 4260193)) (.fork (.fork (leaf 4235779) (leaf 836910939368709853920291733522)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4211027)) (leaf 135804250415255)) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 1049843277800703140339202981928)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 451026428647)) (leaf 124802288115811)) (.fork (.fork (leaf 140204578824383) (leaf 4456849)) (leaf 140200551833775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 442032743119)) (leaf 4424129)) (.fork (.fork (leaf 139105067229307) (leaf 4440477)) (leaf 4596271))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 26941189365801)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4243795) (leaf 56302275)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 812149115899473287231209766920)) (leaf 4424161)) (.fork (.fork (leaf 130303739125805) (leaf 21442020302851)) (leaf 4456945))) (.fork (.fork (.fork (leaf 42145980485) (leaf 138004750229731)) (leaf 136904298930377)) (.fork (.fork (leaf 129207986053219) (leaf 4309321)) (leaf 138005152948451))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4342033)) (leaf 665)) (.fork (.fork (leaf 44535523156041) (leaf 1267728283084220674327277469824)) (leaf 4227333))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 123709622395033)) (leaf 123710025179351)) (.fork (.fork (leaf 138001260109979) (leaf 464584073995)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4505987)) (leaf 54303183)) (.fork (.fork (leaf 4334095) (leaf 1109271653573455062323789299776)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 51132727140421)) (leaf 141304224555201)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 109410601984131)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4522489)) (leaf 101716973494325)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 62127843434573)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 4465183)) (leaf 44535388905541)) (.fork (.fork (leaf 53330676293663) (leaf 43433863536647)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 132506789404873)) (leaf 615)) (.fork (.fork (leaf 141304224751841) (leaf 70927023808609)) (leaf 58384669))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 132506789388489)) (leaf 96210556149799)) (.fork (.fork (leaf 437334549187) (leaf 16079760531812474907)) (leaf 72022508003331))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 24740957921293)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 123709622493337) (leaf 114912724066501)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 48930482233367)) (leaf 4440573)) (.fork (.fork (leaf 128106594902153) (leaf 455321920243)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 65428391780451)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 136905641205941) (leaf 4440501)) (leaf 56351433))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 95110776004621)) (leaf 96214716899343)) (.fork (leaf 458543538941) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 871577492225609515379708264480)) (leaf 83022322917507)) (.fork (.fork (leaf 58384741) (leaf 52642485)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4342021)) (leaf 4497955)) (.fork (.fork (leaf 127008828317795) (leaf 68726792429613)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 12645390409731)) (leaf 56531679)) (.fork (.fork (leaf 54663675) (leaf 67627817787491)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 141303956250849)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 120406926319643) (leaf 89619258433539)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 817101480593356630685620125706)) (leaf 4506055)) (.fork (.fork (leaf 44964896879) (leaf 1138976170440675999679115264076)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 4506029) (leaf 1138976170883411369896697168012)) (leaf 4309253)) (.fork (.fork (leaf 128107132035271) (leaf 4465183)) (leaf 140204578398331)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 472235418401)) (leaf 139100905971885)) (.fork (.fork (leaf 44535388905489) (leaf 4407755)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4473305)) (leaf 130306960629957)) (.fork (.fork (leaf 4538777) (leaf 103916265447477)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1193447346517305449837751713954)) (leaf 55530505150469)) (.fork (.fork (leaf 4325685) (leaf 35738356146207)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 62127843434569)) (leaf 98)) (.fork (.fork (leaf 14844279480323) (leaf 135804250415303)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 141304358985967)) (leaf 4309317)) (.fork (.fork (leaf 92918464454791) (leaf 58219437)) (leaf 4522465))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 140204578824415)) (leaf 141303956283625)) (.fork (.fork (leaf 135801968418967) (leaf 105015105872015)) (leaf 54729219))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 51272843340)) (leaf 35737953558581)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 123709085556937)) (leaf 54122937))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 58384687)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1158785629363652716749034913876)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 140204578791547)) (leaf 457066963705)) (.fork (.fork (leaf 53795217) (leaf 48934106112023)) (leaf 4243821))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 58384753)) (leaf 62128917192777)) (.fork (.fork (leaf 70926621089897) (leaf 841863304062557166928214392852)) (leaf 54483429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 39192829977)) (leaf 64327403610181)) (.fork (.fork (leaf 4391269) (leaf 66526963769429)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 52828443) (leaf 119311039013063)) (leaf 129208120270947)) (.fork (.fork (leaf 44) (leaf 141302345474265)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 124801751228515)) (leaf 72019286728707)) (.fork (.fork (leaf 47834058006599) (leaf 16084304263614980227)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1188499817268455151218130681952)) (leaf 4440557)) (.fork (.fork (leaf 130303739076653) (leaf 4260113)) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 132506252353743)) (leaf 473846227747)) (.fork (.fork (leaf 4587973) (leaf 61029808201775)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 42817151055) (leaf 56695539)) (leaf 67627146567723)) (.fork (.fork (leaf 44535523123217) (leaf 125909316690019)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 47782756376)) (leaf 58186665)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 990414902064898750246649167888)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 881482221023039860632889884708)) (leaf 138004616012003)) (.fork (.fork (leaf 4473335) (leaf 47832447000599)) (leaf 138004481728683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1138976170883411369896294056012)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 70926889525313) (leaf 4489645)) (leaf 4555235))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 693292364427837482149534138376)) (leaf 40669405231)) (.fork (.fork (leaf 57105189) (leaf 4456841)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 43354087511)) (leaf 114912724033613)) (.fork (.fork (leaf 4473321) (leaf 4538775)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 4588009) (leaf 43891023967)) (leaf 131407277777123)) (.fork (.fork (leaf 4407711) (leaf 657)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 84122371432583)) (leaf 123709622493385)) (.fork (.fork (leaf 16480603444543774819) (leaf 42334217674757)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4563499) (leaf 42280214599)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 57613155) (leaf 437468783299)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 134702322327605)) (leaf 66528440279095)) (.fork (.fork (leaf 99509896388629) (leaf 35736342732825)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 65427989127267)) (leaf 55958169)) (.fork (leaf 112711552868493) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 16084264681195659291)) (leaf 473577759523)) (.fork (.fork (leaf 129207851573347) (leaf 55237185)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 432904823479)) (leaf 57645927)) (.fork (.fork (leaf 140203907735727) (leaf 141304358904033)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 130306960662733)) (leaf 69826572574767)) (.fork (.fork (leaf 120407060602907) (leaf 1178586625400023222798062420060)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 92919001391241)) (leaf 35737953542169)) (.fork (.fork (leaf 99509359501333) (leaf 1228113899115955198962762645616)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136904298930389)) (leaf 105015105871919)) (.fork (.fork (leaf 136905372803241) (leaf 127008828350631)) (leaf 599))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 455858856691)) (leaf 52822711)) (.fork (.fork (leaf 66526426865689) (leaf 69827109511223)) (leaf 137997233119291)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 29140078338053)) (leaf 141304358772929)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 649)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 441898509007)) (leaf 4210999)) (.fork (.fork (leaf 141303956250817) (leaf 53975463)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4587979)) (leaf 58384761)) (.fork (.fork (leaf 4506083) (leaf 70926621089889)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 4506095) (leaf 138001528610971)) (leaf 137997233119347)) (.fork (.fork (leaf 117111747322053) (leaf 53331750412305)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456911)) (leaf 4227373)) (.fork (.fork (leaf 453979579121) (leaf 673482905652448238364382052364)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 931005867666333557035696324664)) (leaf 45631544647683)) (.fork (.fork (leaf 70927023825015) (leaf 70922862534689)) (leaf 56711925))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 138004481400955)) (leaf 66527500755017)) (.fork (.fork (leaf 55614063) (leaf 87421577420827)) (leaf 56138415))) (.fork (.fork (.fork (leaf 53598585) (leaf 127008962797667)) (leaf 138001394393243)) (.fork (.fork (leaf 58022805) (leaf 137997098901595)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 137997233119339)) (leaf 141304358985975)) (.fork (.fork (leaf 457201197817) (leaf 1247920940039705221737177874552)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 55941783) (leaf 990405230067978467210733617168)) (leaf 140200686117039)) (.fork (.fork (leaf 96218744217647) (leaf 4407779)) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 112711552966797)) (leaf 30238247673863)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 911196409186092210183895384112)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 141304358969585)) (leaf 132507192058031)) (.fork (.fork (leaf 137997233119323) (leaf 1010224360840251973481320742936)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 901291679798411096616602468428)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 72022507954179) (leaf 105014032031887)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4227401)) (leaf 4456961)) (.fork (.fork (leaf 4325697) (leaf 62129856897071)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 463107498759)) (leaf 101716973658265)) (.fork (.fork (leaf 442301211343) (leaf 67626072694811)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57596769)) (leaf 4588031)) (.fork (.fork (leaf 56187573) (leaf 120406926254107)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 99513654517813)) (leaf 96217938911367)) (.fork (.fork (leaf 58203051) (leaf 56875785)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 70926084202577)) (leaf 122608365592731)) (.fork (.fork (leaf 105015642808479) (leaf 138003542139035)) (leaf 470356140827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 139105066262651)) (leaf 55204413)) (.fork (.fork (leaf 4407791) (leaf 1143928535577249675704961974350)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4571565)) (leaf 124808194449539)) (.fork (.fork (leaf 53008689) (leaf 119311441272983)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54628696190)) (leaf 4522421)) (.fork (.fork (leaf 105014032031895) (leaf 96211495673871)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4325761) (leaf 16084238292916330507)) (leaf 4522491)) (.fork (.fork (leaf 110511187435657) (leaf 85218258296859)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 55417431)) (leaf 4342093)) (.fork (.fork (leaf 67626206978075) (leaf 4358445)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4424173) (leaf 1158785629216065251710269030484)) (leaf 4555181)) (.fork (.fork (leaf 122609976598687) (leaf 118207768879239)) (leaf 138001260044443)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 124808731320451)) (leaf 70926620696633)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 117110136348821)) (leaf 4506089))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 139105067032699)) (leaf 105015105904687)) (.fork (leaf 119307280507029) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 106115288703145)) (leaf 101716972740661)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 109411541508227)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 4407763) (leaf 467671458581)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 48051224604) (leaf 128107668906183)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 57252663)) (leaf 86322065793051)) (.fork (.fork (leaf 4489697) (leaf 130306155323469)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 51809779796) (leaf 648721082183211673325238550535)) (leaf 4342049)) (.fork (.fork (leaf 4506093) (leaf 119311441666201)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 16512158879041937563)) (leaf 85214231748619)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 438945358537)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 475054334761) (leaf 66524816023605)) (leaf 57088803)) (.fork (.fork (leaf 85218258542619) (leaf 1168690358751333829216279134296)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 139104933028021)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4489679) (leaf 4563499)) (leaf 55433817))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 762606125262424593148619816980)) (leaf 53330676293649)) (.fork (.fork (leaf 138004481728715) (leaf 473711993635)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 55530236715013)) (leaf 4555201)) (.fork (.fork (leaf 40132468775) (leaf 45099130993)) (leaf 4456953))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1143923699357457876775989264462)) (leaf 58384717)) (.fork (.fork (leaf 55269957) (leaf 4555261)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 476665144109)) (leaf 56631493189671)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 127005338443943)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4407727) (leaf 478275953455)) (leaf 114912724066449)) (.fork (.fork (leaf 95117218521101) (leaf 7129)) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 886434585716887172541300916262)) (leaf 635)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4538849)) (leaf 4505997))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 141303956283609)) (leaf 443509318355)) (.fork (.fork (leaf 53823291506) (leaf 141304224768237)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4243797)) (leaf 4407703)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 138005018534011)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 4407775) (leaf 1049828770395719859609753681960)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 85214097530891) (leaf 140204577906811)) (leaf 1188499817268455153417690808416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 134702322573365)) (leaf 55073325)) (.fork (.fork (leaf 4571585) (leaf 131403384938543)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 85218258280459)) (leaf 54430456635395)) (.fork (.fork (leaf 58384725) (leaf 46173003905)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 56335047)) (leaf 58384647)) (.fork (.fork (leaf 51407077454) (leaf 4292973)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 124801482776643)) (leaf 4292939)) (.fork (.fork (leaf 58384693) (leaf 56515293)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54548973)) (leaf 56628003266567)) (.fork (.fork (leaf 4440533) (leaf 4243741)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4309323)) (leaf 128106595147973)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4374849)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4407707)) (leaf 99517413531813)) (.fork (.fork (leaf 4276505) (leaf 133606435217507)) (leaf 4391281))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1109252612881106658073752371264)) (leaf 4358509)) (.fork (.fork (leaf 62127843385361) (leaf 56924943)) (leaf 4276553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 70925010083873)) (leaf 138003407855771)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 76424849481731)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 945862961526514563876414799934)) (leaf 55253571)) (.fork (.fork (leaf 4571549) (leaf 140202699514015)) (leaf 54431396159491)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4473271)) (leaf 35736342732817)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 136904835915945)) (leaf 4309293))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 70925010280481)) (leaf 47833655336967)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 106115288703129)) (leaf 96214716915759))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1178595087880760525202285363292)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 454113813233)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 4227393) (leaf 100615985504407)) (leaf 127008023060679)) (.fork (.fork (leaf 4588017) (leaf 110512261243017)) (leaf 54172095)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 116008879808643)) (leaf 4506061)) (.fork (.fork (leaf 575) (leaf 53025075)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4538779) (leaf 124807791796355)) (leaf 136905372803301)) (.fork (leaf 67623924883483) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 55990941)) (leaf 861672762837928402911926845516)) (.fork (.fork (leaf 137996964618299) (leaf 40266702889)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 154) (leaf 112706183602245)) (leaf 68725718556749)) (.fork (.fork (leaf 464852542219) (leaf 4473303)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 141303419363537)) (leaf 4391241)) (.fork (.fork (leaf 7194383321030331514884) (leaf 53221707)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4374829) (leaf 121509793800333)) (leaf 114912455172233)) (.fork (.fork (leaf 4432411) (leaf 141303419248833)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 1129071441200555326253214793800)) (leaf 4432411)) (.fork (.fork (leaf 56122029) (leaf 66524279136309)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1084492905179650891422031331382)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 35737416622125) (leaf 57629541)) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 66528440148023)) (leaf 68726792233005)) (.fork (.fork (leaf 70927023349823) (leaf 139104664461493)) (leaf 4506085))) (.fork (.fork (.fork (leaf 54352341) (leaf 57809787)) (leaf 110512261111943)) (.fork (.fork (leaf 76425118900227) (leaf 4309327)) (leaf 4325687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 466194883345)) (leaf 4555177)) (.fork (.fork (leaf 55220799) (leaf 136904835670185)) (leaf 1148876064014398190837610709072))) (.fork (.fork (.fork (leaf 467537224469) (leaf 96216999387271)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 50601672770) (leaf 58039191)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1242968575345848894931856703606)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4571573) (leaf 53331750395921)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 57285435) (leaf 4456951)) (leaf 4260161)) (.fork (.fork (leaf 52212482138) (leaf 54499815)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4260119)) (leaf 100615985488007)) (.fork (.fork (leaf 140202833862871) (leaf 127008827564131)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4506097) (leaf 132506252353741)) (leaf 45501833335)) (.fork (.fork (leaf 4489725) (leaf 58384705)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58384719)) (leaf 4227353)) (.fork (.fork (leaf 4522423) (leaf 58384737)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 43756789853) (leaf 137996964552763)) (leaf 1188499817268446144018875940960)) (.fork (.fork (leaf 122609976533143) (leaf 55089711)) (leaf 124802288148579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4440565)) (leaf 46734143692805)) (.fork (.fork (leaf 95111044505613) (leaf 57072417)) (leaf 4571547))) (.fork (.fork (.fork (leaf 601) (leaf 136905775325399)) (leaf 464718308107)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 106115557138605)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4456937)) (leaf 54532587)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224686305)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4522393)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 123709085556881) (leaf 132507057823917)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 734096635537178628)) (leaf 35738356211759)) (.fork (.fork (leaf 4424109) (leaf 119311307448473)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4407683)) (leaf 70926620958785)) (.fork (.fork (leaf 45636067449) (leaf 29139004465157)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1134023806189564056888371396682)) (leaf 4407759)) (.fork (.fork (leaf 131403384971431) (leaf 64328745918563)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140203773255855)) (leaf 123709622509769)) (.fork (.fork (leaf 132505178595533) (leaf 62129722695761)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4456873)) (leaf 4325725)) (.fork (.fork (leaf 57056031) (leaf 140204444672215)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 460020114175) (leaf 96210421899279)) (leaf 134705812644067)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 643)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4456855)) (leaf 139103053652125)) (.fork (.fork (leaf 123709622509781) (leaf 4342041)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4309357) (leaf 55974555)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 121509793800269) (leaf 136904835899561)) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4555189)) (leaf 4538783)) (.fork (.fork (leaf 107211712913411) (leaf 43435608825863)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 56679153) (leaf 56629748359175)) (leaf 4587989)) (.fork (.fork (leaf 439213826761) (leaf 633)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 50467438656)) (leaf 4505993)) (.fork (.fork (leaf 57662313) (leaf 5021876)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4571523) (leaf 119311441764563)) (leaf 70927023743073)) (.fork (leaf 136901614297269) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 44025258081)) (leaf 59928820162629)) (.fork (.fork (leaf 122) (leaf 35736342749209)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 131404458745903)) (leaf 52229017165851)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 812149115899509319876720754696)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141304224751857)) (leaf 4309265)) (.fork (.fork (leaf 123709085573265) (leaf 822053844696854088489839919116)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4588005) (leaf 4391297)) (leaf 4530727)) (.fork (.fork (leaf 464449839883) (leaf 51129505521691)) (leaf 140202699579551))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 139104127590573)) (leaf 48933703852101)) (.fork (.fork (leaf 141302345490653) (leaf 4243829)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4424189) (leaf 4391285)) (leaf 105015105675311)) (.fork (.fork (leaf 68727060930605) (leaf 18144022454287)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4440499)) (leaf 124801482793059)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 70926084202601)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 78624276406403)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 56482521) (leaf 4243805)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4424081)) (leaf 4473315)) (.fork (.fork (leaf 138003407790235) (leaf 123710025179345)) (leaf 58384743))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 136905775440055)) (leaf 140204578857083)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 693292363247137775041065943048)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 96210421866511)) (leaf 55401045)) (.fork (.fork (leaf 53205321) (leaf 4366867)) (leaf 54680061))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 70927023743041)) (leaf 58384685)) (.fork (.fork (leaf 631) (leaf 1262776220732490710621275799678)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4440549)) (leaf 437603017411)) (.fork (.fork (leaf 4424177) (leaf 72019286745091)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 72019286777859)) (leaf 53331750412361)) (.fork (.fork (leaf 55761537) (leaf 70927023824991)) (leaf 15935667331822084195)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4473299)) (leaf 4456887)) (.fork (.fork (leaf 55528894341157) (leaf 125908377215173)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 53926305) (leaf 26)) (leaf 4407799)) (.fork (.fork (leaf 16079734143533146123) (leaf 4473257)) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 134702322065461)) (leaf 4497955)) (.fork (.fork (leaf 49796268086) (leaf 4522495)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 62129722662957)) (leaf 54876693)) (.fork (.fork (leaf 140204578660475) (leaf 113810124972175)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 5014111)) (leaf 103915460059181)) (.fork (.fork (leaf 4473317) (leaf 4424089)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 54368727)) (leaf 120407194820635)) (.fork (.fork (leaf 4588027) (leaf 140200551833759)) (leaf 4473289))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 58384657)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 135805190037703) (leaf 4211019)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 29139004497941)) (leaf 56171187)) (.fork (.fork (leaf 136905775308983) (leaf 54843921)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 54893079)) (leaf 4301323)) (.fork (.fork (leaf 132506789404841) (leaf 55040553)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 55531042054213)) (leaf 4473241)) (.fork (.fork (leaf 100617059360903) (leaf 4489665)) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 64328208916533)) (leaf 121506572230797)) (.fork (.fork (leaf 85216110829595) (leaf 1257824460501553204927940493436)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4571533) (leaf 118210990497927)) (leaf 139103322218701)) (.fork (.fork (leaf 4374789) (leaf 53762445)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1183547452611514839356069363806)) (leaf 132507192074449)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 44535522664463)) (leaf 4268551))) (.fork (.fork (.fork (leaf 56367819) (leaf 67623924949019)) (leaf 87421443301511)) (.fork (.fork (leaf 57416523) (leaf 33538661785629)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 53188935)) (leaf 80823433846787)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 625)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 54696447) (leaf 4260151)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53332555767837) (leaf 66528305913909)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 123709890863261)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4530727) (leaf 57219891)) (leaf 54335955))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4588003)) (leaf 101717107974313)) (.fork (leaf 53959077) (leaf 85216110813211))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fa70bc36b1ba20e9a70ac739184e0c2a709cbf917fe2e846fb8a6900e228344818e1189721692706caf71c19383e3ac8e0d913e1342705ce0b184e30c41858d1b16b1382e39c8d191a460c2c6148b589c1337046e48e0789d232ec4594e05997a3314701c4e91b7e22ca700ce011b0e37045208cbf09d138061b58c8d197a29046e184e89bff32241b58d87190e29026fecb271bf72ab46fccbab07c137de3f486a89beb1fec3184df387ca18c26f8c9ad0c6137be0eb86309bdb2ac43184deb8e1618c26f4c8ad0c61379e27186309bcb19ec3184de384b218c26f0c4610c61377e02286309bbb2dac3184ddb8f7218c26ecc2970c61375e3188863041d375631884a1041d374e318807f041d37463188aeb041d373e318874d041d3736318831f041d372e31888ed041d3726318852f041d371e3188109041d371631889f3041d370e3188635041d37063188215041d36fe3188429041d36f6318850111d136ee31880e311d136e63188b4511d136de318879511d136d635187489b670a043a44db1909e1d226d7c4890e9136b603387489b572e5c3a44da991d21f743184da791d20f2c3184da591d226543184da391d217743184da1948623a26cfc25f11d1367602688e89b3725e44744d998b7a23a26cbc8f911d1365629b88e89b27044c4744d91905a23a26c7c8e9083214b26c6c8e913c214b26c5c8e90c4614b26c4c8e9040614b26c3c8e915b614b26c2c8e90e7a14b26c1c8e9061a14b26c0c8e90a3a14b26bfc8e901f214b26bec8e916ba14b26bdc8e90f5614b26bcc8e9072a14b26bbc8e912c614b26bac631045e041a6b9c6310876041a6b8c631002a041a6b7c63117a6041a6b6c8e911e610926b5c8e90a6610926b4c8e9021a10926b3c8e913f610926b2cb170e91358e08387730c61358608383550c61357e08389230c61357608385630c61356e22f87489ab31d24021831c9aaf1d245b4831c9aab1d243db831c9aa71d241ce831c9aa31d2414a831c9a9f1d24430831c9a9b1d2424f831c9a97109406188e89a93109459288e89a8f10943bf88e89a8b10941b088e89a87174c0834d41834a041a69fca93020d34f636f81069a770acc0834d399112041a69bc43f020d34d600d81069a672f640834d318a2a041a697c10701e227ba696c10716a627ba695c107071a27ba694c1070b3e27ba693c10702ea27ba692c10714c627ba691c1070d4a27ba690c107050627ba68fc10710a227ba68ec107091627ba68dc10700d227ba68cc107173227ba68bc10711f6109268ac1070a721092689c107022a1092688c10714021092687c8130e9134361fe87489a1727043a44d09884a181c0834d07884a07b40834d05884a2b140834d03884a1c740834d018236109267fca0b084933f6324842499f7005c2124cf997aa109267bc821084933d6206842499e7273c2124cf1884a05bc0004cef884a29640004ced884a1a740004ceb884a09dc0004ce9884a21140004ce7884a11fc0004ce5884a018c0004ce3884a2e340004ce1884a1f5c0004cdf884a0f1c0004cdd96de083a66dc3a3041d3366042820e99af083c5f5863099ab083c419863099a7083c4f3863099a3083c3148630999f083c1038630999b083c57086309997083c3a186309993083c1898630998f083c4718630998b083c29186309987083c08086309983083c5b18630997f083c3d88630997b083c1cc86309977083c4b486309973083c546852c996f131c18e4cb5815a0c72659cb0d063932c63b6831c995f0d3c18e4cad923e0c72655c52d0aba083a654c52d026a083a653c52d0cbe083a652c4ab0a59328e578852c99430c942964c9f91ea14b264ec10f0a59326e4fe852c993318ec2964c978c3e14b264ac1fd0a59324e56b852c992314b453388e8991f14b435388e8991b14b43f388e8991714b44cd88e8991314b42f288e8990f14b40e288e8990b14b444e88e8990714b426788e89903083c0b589ee98ff083c52989ee98fb083c34c89ee98f7083c13989ee98f314b439d800098ef14b428d800098eb2efc18e4c7393de0fec1074c7193de26fc1074c6f93de180c1074c6d93de07a41074c6b835e0c72634ca990639319e373831c98cb2c1418e4c638ed20c72630c3470639317e48a831c98bb0c74040874898b71d3c18e4c59863a0c843a44c57863a27d43a44c55863a18dc3a44c53863a085c3a44c518a1e27ba627c0ed13dd31365a789ee98971e744f74c49971e27ba623c9ef098a041a622c9ef0156041a621c9ef1612041a620c9ef0696041a61fc9ef1236041a61ec9ef0ab2041a61dc9ef0262041a61cc9ef144a041a61bc9ef0cba041a61ac9ef047e041a619c9ef0896041a618c9ef004e041a617c9ef1766041a616c9ef0ffe041a615c9ef07d6041a614c9ef1362041a613c9ef0bf2041a612c9ef0b460002611c9ef14ca0002610c31d07561d2260fc1930639307653e831c98370a9418e4c1990ea0c7260bc4b106393056000875513dd304e000832d13dd30460d48000981f2a540004c0d911a0002605c01d000130260008a3b0849301e00086770849301600080410849300e00087b508493006000896f08492ffe00085b108492ff60008a6f08492fee00086b708492fe6000829308492fde000849d08492fd6000807d08492fce0008ae90849) (ReplayFast.packedGroup 6 0x109c7b282049ee73d845284f7181aa111c2104f6f885605f45354f6d9e462a5c3998b829c233b6c4f54e23980238447114e0b87fe1f34237868f167e230440a8e0a9eb73c0c7ad4f6b8e0a27aa7b4c7af04093d9e6728ceb1c593d9656582249ec734341cb8f631e9e2b727b1cd0d1b6a14fc1cb894c9ec3107c5f74f5f9a1a35ac6b38add1e9e29327aec93516813d6e0e189da9eb3059c2c786ac9eaf08d450a8b4d10b2179a7aac44709ad3d4e4ed85f31ab53d46565842a9e9f2d0449a8be49e9b185431f4f4b8f5e25327a4c3891e8f24d412d4f4590b229ac5a68acb142a10ac11a8ec30e6d3d0e3cf8f41883e003a79fc4310b1e002279ecbef083e2f7a71ccc2718521ce45ac88151c713cee59f868e9c0305041ff8e211182182440a868f0ad61ce40ff8c3119c62d647168e2796fa0aba729c66d1ca628c40f78e269ca7394c0ff82af1cb7338c6748e2c9c2f385c72d88e904fa14b272dce5b0c6216641074e5b8a5a1dbc1074e179c2e396c2968351041d396e3188959041d385e47486a10a59393e7278e171e72140c1388e4f1cb63cb46438a411af236246ea83a719823ccc72186190f46123437a855f100e22e40ac8c8b064d385e70b8d871baa0dac66683a69c2f29046468cd11c2d390e3708e429cb7396c6e58dd5116633241d34e5b9482331c66888b31b9a0e9a79ccf39103215c46468cc71cb60d8c22e8e0106d61c1c6e48f349e7329046c38dc31b963ce479688b31976331479b4f39903215c4169870706c611747004f3789d20dac6fc836308b93cd679688b29c9f393c6438a409c9f069c6bc8d8919160c9c0ac88b9100e157c37a848d0a2e393c2084f3385a60d8c22e850308f21a5c5a38a411796370c798c5710e0e13a2797c26301a626dc514889b17362d5430c86e11c9a152c2088517091a1bd42af88071172056464583269e5b2eac3fb4df99bf207426fdcdfb01893cae4e18e269c4303747104e2594963892794c0b716353c9e3ba83569e4b24942b34f23827228aa790c66904993c7e22a80329e3b2ef44074f1b87f226f278cc60103cd3c5e56187189e2b0ba445e4f1389e2035a788cb370f153c3e1b889489e1b16040ae4f0b88d60142784cb770f893c1e1d7897c9e0b17040ca4f0394fe1b32780c2a910f13bfe25a80969dfb045c5034efb8c8608aa77ccbd110393bde20489c89deb2b243954ef385f62342706c60b1c193bc60f98e0c9ddf2b1c7064eed8e463832775c2f51c193ba64658e0c9dcf1fa43614ee58fd221a2771ce0d099a1d22770ce0d016a1d226b2cd651c193b7e3328e0c9dbb09247064edb88a6383276cc02f1c193b5e5dd8e0c9dab202c7064ed387ee3832768c9b91c193b3e2ff8e0c9d9b07947064ecb865e3832707ce0d11fa383a764ce0d140a383a763ce0d0c82383a762ce0d0452383a761ce0d086a383a760ce0d0022383a75fce0d179a383a75ece0d1036383a75dce0d080a383a75cce0d0c1e383a75bce0d11521d2275ace0d09b61d22759c7e901213ac65798e0c9d5f1d4c7064ead86523832755c7e917813aa63f4868c9d4f1fa42cb84249d4b20fc7074ea388e2383a750cb7f1c1d3a7e3e78e0e9d3b0ee47074e9b9c1e00d418e4c7598ea383a74cce0f10220c7274bcb391c1d3a563c68e0e9d27252c7074e918b06383a747c15f1c1d3a365238e0e9d171a247074e8988da383a743ce0d103e383a742ce0d0816383a741c9cb1c1d3a0670786131c1939fe70782fd1c1939f670788d31c1939ee70685091c1d39e670780e91c1939de70783831c1939d67078b891c1939ce70782ef063939c670788c3063939be70783091c1939b628c8e0e9cd703d47074e6996ae383a733c7a51c1d39961c88e0e9cc7257c7074e618fd208e272fc7890bfa198c44d82c11452062c4db8a5709da022a72ec94319160c9a72dcdf917560b4c3fb81d1197e331c7014e599c1a260c22989e30ee2395e0078e55883e177a6fecdfd1bf22eac01f867506c60dac16981d10fee3812729ce271c4218244e18b3f01ba1a3c5be8e0a9ca3362472887a30c3239346c686970a06394c6fc8bab1bfa36346be82d303a238f43fb83a71c0a145c1b584110cea0bdc0b481a71c9d394e1b1845d19120daa728cc871481393e3b18e409c9b35f43708e429c970ba445e8d691ada2882724cdf9175607441b1845d0a061a5c722861912ba2d5456983a71c8e373442088b3168e1fdc5e587070ae1391e6bf888b024e3902722c6e11afe390e4858e419906119271fcbf917fe300c60288569c7b37e45d58cc919820b4c0e887f71c0530be7108c3b186e30bc71e8c37185e38cc1858d191a3a38ec39c4e3d96b2346c691830b0e72205406e4e3b9c5a20541578e39967e38de3478b7c9c6b1c7c01c8e289c6738841ff80dd11822054347873916fa3494718c2af1c5938be564872b061d38b657d8e2d17e62fd453485a5013a150a716cdf7141a0474481809d14d22fec2d24e2b9bf22eac16981d10fee3822714c30b1a321ce2713c7911c4309a4712c985055e2bec7118e2517ea2fec7104e259c4a0ccc43f8985076a0abc5ac809d19ce1692712c11d0a8628346fb8bf314d2337c67085a516b21d741da887e9c472fdc5fe8e21974237dc5348e1f9206283270ec36308ba140a70dc28911ed38665fc8bff10ae)) (q (ReplayFast.packedGroup 6 0x3e566868db30d2609ac78783970b561fbc78280890096022c14d818b16e21b1432c86f09f9321b460e8f7718b6317465889411f9225045d08c1d17ca003c1128b4d0a1a2b2c4378bef12a2317c0458521128226d475b8c8f1ce23e544878a1b1f32023c7828aef031639b47304fc99f9220dc5f78003169a143417f87bf10de2f7c4cb88350e7e148435888e101160a6c0258f790c42297436288dd1f6e35947818ed513b61cdc16283c3043e033c01d8fb89f6f3adc6478c6f18da23dc7db883b1c363a147498e89019e087c2fd8eeb0f86023c58982bf0d7a3b9a7dbc8f71d6e323c6378c6d1f6e1aac79485571d0a033c2fd8eeb0206023c0b68ee69f932e847bb8c5f0116148439f4fc79dea3c3c0e082c3128a172c14d89a100953f1630a82109f871ccc0a14fc1982e3bd478781c10586251414d89a10bd2012c0458a89082e23740c58e0d1d5e16da7dfcf611ea53d267378e6d031638342db4f7b9ef63d245c84cf79e123adc6478ba117de1e7c14f808f1f2e33dc68088469ea73c0c6b28251147a2f7c7558f529f7b251414d4fbb9e8e20a27dbcc6f18da124c47b4c5f97423de446e8efd1ef93ea66868d751ade3ea27dac62f00f6318c3d38fb51aee2e847bb8c6118ca317c2da87bb1f6e249c47b89411aca3b54382874717de14340078bdf1f7631944a085210e7d3eee045873f13b61cdc35882c507860a6c10f80cf0d8a3ee27dac86d18ca317c7da4fb989fa118c4354fb798ca0fc44a04fb59efe25027d9cf090c421b1444a4fb188c6379a7d7cc8308c93eb620f8a509f57163c0b34f699a1a3da27d4c7af0d263d3c1024fa79d6a082a7d2cccb188224a459086ff00ea05fc28f8625140621cc34180d3136e28a444d8b9b1c9207fa727cc4118723e8479783a71c9e098c06989b71452226c5cd895d15a6334c6208fa11e5e0e9c6ea8a41199e37441b58cc31b8a13a46658dcd11663cb4383857117962d1c420888b024e39046698ccf1996330c6208c3d185a35e46bd8d7d14820dac74a848d0dea157c40388b902b20c9c7098a8708de058c38f830b1a420e9c79786971e663e942814e4f9a562d627d0cfa10a0609c434b8e4e9f43333c6658cc3103215c47d08cd31996330c7d28f329f430dac6e08dc91f413e96796845d11660d8c6df8df909d138d627c8c35185a2f0c71a4fa39b8e373c7d0c4e911663cb43834f9f9406189428f817f00ea1bfc1ac8e33987230d46168e329f3b33542534e958f46186450b888b10822d1c5e585711d2a22cc7968f330e0e1b84274854b1b8a104428b83a698ab284c62a83369d2b36fc6e684e9074e37e428b8363082211742a585030d2e1b826f3c423020a01e465180ae9f373adc6bf8d7d082a20a41c38b4d12ae19e47538d031a0e356a7ccc6ff00ea05fc28f8625140621cc5fc8d7d064e1a0c06989b71452333c6bd836b19a635e45208eb71aee330c6388c6d18823a1c7648ebd1d8a3bac7778e0d1b2a13a47cb8421070e03542f78f991e4a3e6c6fc836308ba140c34b86e10a96104444d8b9b1ce237346f383a716aa3cbc28b861914f6123450b8aa11116062c4208e6d168e2f2c2b887810e0e033c2f8839b1d063a4c74a88f70c5a3cf430e4f9b9552073477f80d1128d3e666698d791482333c6bd836b19863bbc2748df906c6117428186970dc2152c2088e0d1dd63b1475e8e870c4a280c4398bf91afa0c9c34180d3136e28a444d8b9b199631c46368c411ce23e646678d7b06d6334c6bc8a410c4a280c4398bf91afa0c9c34180d3136e28a444d8b9b12ba2b4c11b80a100be0df42018a3919863bbc27488ab1c1a3bac7628ebd1d0e31c46368e711e5a26ac383839b0ae224c45e580cf168e21044458a170c321e8c24686f51542157c0c588071cda22e474181591d1a1b2c2bf8e3a9f3322cc6e683a716aa3cbc28b86190d96123450b853b1542222c418818b108239b45a38bcb0ae21e0438380cf0be20e6c7418e8d0afe087a7cbcccf1af60dac6698d7914821bfc03a817f0a3e1894501887317f235f4193868301a626dc514889b1736257456982370142017c1be84031472330c77784e9115636547068eeb1d8a3a1c75b8ccb18e231b46208e711f2e334c6bc8a41199e35ec1b58cc31dde13a46fc836308ba140c34b86e10a9610446ca8e0d1dd63b1474386ff00ea05fc28f8625140621cc5fc8d7d064e1a0c06989b71452226c5cd8eb718e231b47388b550a2e18642468a171542222c0c588411cda2d1c5e585710f021c1c06785f107363a0c74a862c9f2f0e9c6e688b31e5a26ac383839b0ae224c45e580cf168e21044458a170c321e8c2468aa1031639b47418e950c5938ee29d8831043d38ce719830b1a32346c68e87391c762d62719ce211c6620545ac8d230e713e5602d89409f273c3c0e5814712820a6c6d5873300b53e463168cf706313e3e0e08c4d05853e367388f0501123984736818a9f171c143164f7d950a1c147be4f899c4e2d627c3ceb71b6634346ad4f859e0635945f28431169a0bfc33c80091ea53e0e66f85a49f031a3c460830a9eff249c15687051a1a3adc1f887af1eea082a7beceb713d6082c76d802b11ba3de40454f419e822fba7bdcf130646295c75781889ef3399460e8e710c4239827bbcc1d1ce21b4c43e808b11ba18847328e609eeb) (ReplayFast.packedGroup 6 0x2d1c7d78a4120220daa720cd7f1e723902813cf1317d940965e580e4a047185410d4f779d6a1ccc3308f7700b540867268618a03f3c94453501d8dea248414d4f879f0e290280dcb870bcd3dbe7b78736a033033c2748df90f01405e2748df906c5405643b8ecaa027391430c50119796372c807c571116626ac26e4e098be20b4c1b1881908ba15c41b584dd0e0e26ac7044ff18a963ce437084651af235ec7f8500d8b1a35640b24dfd9bfa1c92715ce2b060d3ce679c87629eef3dcc18c4feb9e661b842a58c5d05a60d8c30c88271c863fac0258d7b168e0dac5e5845d0ae22334383894109d2259c1f88a971dc614fc7778f769fab17c47ea4fe79fce28e2805cfeb1af640265a38bcb06d53fae50b8e43111635e47f550079afa36246c6846514820dac0938bcb11162d1c4204fef9fde2e42802c1030006163c41a5003864e400634188729fff374c6eb8ff09ffb107c33e4ffb9db61dc44f58ff9932e3fde2c780029feb329c6558c5a9fe7111c24a4ff186d6290422e8f869fdf14447e28ae49fdb21042b88bcb168d3fae4208a409fd326dc2764fe791663f964d588aa9fc703bc7f0c17d084d3f7e7888d169fbb14f437d82649fb7107c3cf4fcb998a32346e28dcd1baa13a44598fcb14813f664558b471472271a702c5f109ba1c1c4d58e049faf15c47eac4dd0e0e26ac7014fd39e1621327dcc41f160d3aae6818eaa9e673ccc1b58dc11f723eba6ffcf3306d637fc6e08fb98d2e3ee42744fd1919a25027e7c359102935ce6e88d7306d5379e4038de69f9b0bfc5a84fcb9e5a1a5c7dcc7070a0615c440c4fb79082222a7c3c5030d2d3e567718a3e9eef28fc1dd8575126a1a52708ceb51c213f0e22383489f8f05fc03a86fe9f2f2d545cd4e2b97b60cf479cc1a71e720bdc6fec03f1bfa38ac1b14f7d900e22e27e0c807091a3efe37a855e9e93390c4ec804a9bcf0b8c0454dfb88ba37ec0674f8b959625427bdc6150fbd33de5b68e0f0f793e3628f817f00e93d4e22381aa9ae737146ea84e91c3b29046fc8e1d0d2d345e68b8d6d1ae636ec10c4fbb824e2b4a7bcc8a101fa1abc5d34fbd9216186279cc27102d23ce42814c5f8356111c20a4f9384ae356a7d4cda508793f2679185469ca7024c219874116be0a343f684d51ca53ed65d08a689f5f361c70b8a409f4b062c0458aa109da3a5651489b69c9f30d439c8e4f0d9614ec20d88df12ca125c0e38cd3199e332c6618c7318da310461e8c2d1a4234b46b78d711ae635d46e28dcd1ba2375418585a509d222cc1b58a411c421c7c3ae8f2d1d2a20540b18707091a11bc2b886f5150e2f2c2af8e13168e201c420888b142e3e946788f67055e2df434788c100722c840ff4fa5864e3e9401c88c10d1e38945be82af0daa38b46718ba11ce207fc1ac86ff00ea05fc28f86251062280c4398a7b0d06034c17189b7177228a4490889b15422e6c4ae8ad313b208dc09380a100be0df40728403147224c445589ab00f6217c2d78b6713da3ebc6478eb71f6a3f2460b8c5b18ba3ea42d78ba11ce231b46398c1718b631744f6896d10be01ec7c985af174239c46368c73182e316c62e8ef51d6e041442f807b18be2e8460b8ef51e1e3ef403b829b128a07027decf0f182e3bd404581c11f7a3c0c6b28c171ce23de431088dd1cc23b5c7378e6d031638347dd86211e1e118c7d98b0f05361d9442e804a9f77033c1e1816d0e6e3eec1d04fbd90da0f5c7de4c5f98be3c8c62e8ba1182e3bd475b8e711e1226d47a98f8d19ee143406f8a510b1a0eec3278339170e0b0c730804b151239b446e818b0336383452b8f7a9ea73b547a9850d17de3bf47c54c5f8116317c62e8eb7191e01ec7388f8d1bce143433e829f1e92398420b818b1c1a0fc40474de79e06359462e807b1ce22f7c06f8a510b1a3de4310864f11ba398476b8e810e6e379c7918b8707e20eea6f3cf290786012c06784630eca379a62fc86d1daa3efc62f4f93928232c44368ed517263c0c6b28c171ce231cc6378f8d1f26143433e8f491cc23f042c6879316820e1c5a684d71052276c2a7890f058a087c01d823b128a050c14d4f9397263c0c6b28ef517be037c39b858d1e523c3c62a81c116e2251404585e905353ea647b8fa91f2623dc77e864f06722e8460b8ef51ce23e341618e610dae3d2446e85771f8a3df27c9c7051f1a3e4c5a688371f2e3f1c2c680df0a1a0a7c0478f1f07e200ac5db89410116033c5c983db025e31527c9cc171f1a39c45a0825b0b1a3d247e08e609f5323dc5d08c171dea39c46378c6d10da32c44a08efd1f520fc45d08c171dea172c36b804b11ba3df42108bef070e143426b8a511f2607047798945053621747e14fa98d560b0c73d840f1cc13f266ea8cd31482332c6618c41199e37441b58e95091a2a846e284e91b9a22cc79687070ae22f2c5a388411116285c44d8b9b12ba276456982370142017c072837d080624c451c88ab1356049c03d85af16ce04147d78d771f6a27b43178ba11ce231cc63687a7124e3f245d08e711aea35bc6398c6d1b6634347d48c1d1eee316c65889410f5e3da45f28b4d16823e344a64fa99a1a36cc6ba8d6f124e0ab47d4894117263e545a088c5169a2b2c5f288290ae6081478783970b56012c0458b7118aa3ca448c88f71aca3b547c385f30c39))) (q (q (ReplayFast.packedGroup 6 0x2a1c7118b589e5b3c7c58850079e061cda805ccf11c7221cc02787890bfa198c05987e11a4231041d3838f15a6402c64390070ae23cb43838cc309d1402e66588b29e9735ac6b38f4a9fab35ac6b48faf9e1a19ba7f6cf131ada359c0b68eed12e5386e6858d211a3a346c75a8ef51abe423470d84e1175a278c4178be5070e2d344ab86b90cf23a9c6ad8d891b1a37746ec4e1b8a9e41da846c9270e0a41da7f8cc89190e3fc2695cd2b187242345ac50779dfa3ad477a907713c538d66718ce91c5a0abc6768b5916fa351c71a85891c222372666cef5001e294439f834100b533466688ccd1992330472150a599a63bd46ff81c10586188473890a51c3639c45fc8c6d18e638cc62d81410b5e22845d386af01fa2b7c11384af1fda38cc0a088a1174e1abc07e8adf044e332c6678e7118da31cc62d85af1f5e330c7ea8571201618645fc8bf71f3e21cc02787890bfa198c81b8b5919de34ac1938e95074d3fb60ff8cf11fda39241938e4717360e9c44d8e4f145221cc4db90969c9f280c312851f02fe01d437f8929178633b46948c391c9e2d62852cc6d18e6316c2518a7306ca2abc4a28a5f08e63f4c36e4dff9ce22e74594886518da31cc62d509781a61a0a722ceff1501386e5fc8bf71c5233846718ce516b207fc193856b11422e9c35780fd15be089c25784690f1217f4331903781661f843108e7117f231b46378c731986332c6678c5b0946219414c86bb14e616bc1b28b2909be0b545578faf1faa297c2d383c90dd204a421b84731c9a15c47308191201639ec736832b0c322f9c18887ad10b6267c05d908d074e0e3c5aa89d91736226c1608a29031626dc069903711ee386c2e58f290096191c30885cf1fa63ecc2318b71112138c679488909c4338841854f2b9a0a341c3714e159df20afa700ce99027631841444e0b9e4e17ac64d87f09a5b05041ff84f902c634b47058ce303fe34b46958d291a4215ac7008f2b1c29382e7058e30a11b34a461a8e4f04a61ce2720ccf11c7e0c9c72081591982332445c908d1c8a425c64388b31e5a32246ff508da11a201a843cce3044e2b7c71980fd210e0502851cd471a8a090c76e862c9a2f3c444fb8d16a1433e2c112509f988609e27ffccbf197a32ec7ff506d96e241b284ec8991d862c4a726cc8b1c9942165be86d4a10729b4841886f126a1d441c49084a1372ca44328c5aa1333bfc367508fa11e2a1a7e3c97b0995425e7228c87212d38d650186251c6a147c7e38928a12f322470e5095913628a26fdcdfb06d53a565aa86831736034c44d8e94a1273c346b48d6b06b53fb66c78d8b1986332c6678cd31faa0dac7f68a40a12315e473d8786a0eb3bf483a4f4b9b5e3d2a847c46f16b13936370854b082203cc14281bf06a600b438a8a45128622e419388071c9a42362af86190dea1e8c2464e09823a150c5068a6917e637da721cf331c3a3cd2720ccf11afe38fc72083270822056445c88070abe1bd424687a30a2e18641d38e43190e3752702ce051c11422e442848ea1131a0c15150878d5e2e9c4504e3d8ae231ec63f8cc1199238f47ea87810636033c75082129f1b3e3437f50859e122e4467c869e9fb313a445989ab1fb138a63048f2b1c4238a2841ceb70ea2023a840ccaf0892048271bcd651e06276a71ccce51f3e07fa723ccf11c7e391c1938ad308d20e3c3c487e10bfa02cc3314e039aca3c0c56a4df99996330c1698df91e5a380a724cd8b19a629046c78ccf06d6332c6618c411c9213a46df8dc5074e22cc5aa8f2d0c323ccc7224e0b9a5a34ac6948d2107fe382c71c8a870616388c4608e3716b141fe03c8e7d134541f62c78430a0f730643af89989fe73fcc06a50799dea351c6a2873f20ef3d044f5507593063842839c06f13ae1b8a838c5271d8a2b8a837cefd1306418a832cf031d324192836c8a50a8d41ae00482ff02ce41a67918daf060602945c150679e4636bc1818b03170541965078e910d55418e75a89eb1e8238ba830d0551e8638ba7b2c42b1eca38ba82fcef518c61a140e04ff58b5e3fd282eca7b11ed416e1698780a0b3077c4d48ae4a0af359439b817913b541566b38d6904f5414e1c38be31b2141460e38b209f833c0c6b289da9cbb107c4f44e2b874e38ac14281bf06a600b438a8a451cba22e47288fc09c3b36fc6e48dcb09d238741b54fd397f22fd47e9504f891e22141c94fad9f5a27a2826c4470779406e0e190289edf3c0c6b28b871ede406a825cf031aca178c05283030c3a2e0c824cfab0011411e2b58f2b0e71411672a8bde9fe3320c7f84fcb9f5e32ec7994dd19a4634940e19029082a2f7c1c3850d12ae2fbc75387051c2137566ea8a411ba21a5c7e58502a0573bfc8155043888e03527e5cdcd1f9541067578a570ee13f2e7e58cbb197a22cc1b58f2d1ae7117416983629f973f2c6b9500b99061b84485900b08c940fe7518bec9c0f15c426e87071356381a81ecf0b04fd40ee4aa8b12a05f37b437150079912320c8034fff9b9e40bc7ff5039913604da81bc26314f60a8c7cf868319ca0c9a81ac3030dc540ce79484f3112140c650b86189f473e8c2b8502f86c622cc79682d2a02f371c80b8ffea0533594814502d9b4a36a4371502b92f6251a814cf0313b540466b38d69108d3dde03b8f769f5f382428184790d2e) (ReplayFast.packedGroup 6 0xc528dac8dd05da0dda8d9c8dd09f216228d8c8dd167e3892704cb590f4e11bc0ce508596b21e9c8428e08a35f24d45388dd8a35b24d40068d90a35724d457a8ecaa35324d433c8d5aa34f24d41828d30a34b24d43cd8ea6a34724d44c051a1926a14c28cfc93503f1467649a87bea19b2fc48664f9d90723e72887c3a5221d466e317910ea33308b4741519787363a0a8cac29918b5464e2d78c5aa3231ad484f50d5893643528c7c90d1cc1463632a8e60a31701ec73051898aa642ea8c3ca1f217546160c28dd8a3070e7c6ec51818b6637628bfc9ff1b2145f63ab8ecaa2f712cc7655179947a356a8bbc477227145d602e9138a2e707ec698517195a234c28b7c09b180d45b63978ea6a2d7271c5a35169970a222a8b3c23715a545964db80d2a2c714ec20d5161940618928afc14107fd457627c81629bef17246fb515b950e37de25c8df69c87332c6698ccf1986390a666cf231999418678490609eef3bf47bb4f639dea3d8a81dcef920753ece12a8fb29ebf3bd47af50979d42425a83dcef520f53e3e77a8f8ea1033c8c84050419df2410281fcf13207d45667898004a2af3c5c28551559e462e0a8a9cf230fa145467918474a29f3c741ea4f0d9e1a0d6a8a6cf0d0ad9452e786892aa2933c3451951479df22cba8a2cf171695450e77a8adca2833bd439f513f9dea278a89ecc5d14c144ee79480a8a27331144c451379dea266278acf15004544d677f8686a2673be449e51319e4e17aa65cccb904d944be78985b6a25b3b8411a512b9e2625ca894cf130311449e78e87eaa24b3c744ce51239df2132a890cef90161447e78e85e6a23b3c745d2511b9e2a04b288ccf090901445e784827aa22b3c2403251139df21dc2888cf090d3d301e6038540a21f3244435510d9a96039a885ceff032d44267938744a20f3c9c08151059e2e1cb2881cef902a1440678e824aa1ff3c7433350fd9e4e0f6287dcf09015d43e678484c8a1ef3c2458750f59e120aea879ce87138943c678684fea1df3c8c09050ed9e461932875cf2908f543a67948a54a1cf3c7440650e59e3a00c2871cef5058543867878626a1bf3c2437850dd9e12225286dcf231209436664789dca1af3bd455150d5980e262a869cef50bc1434677a86f6a19f3bd40e050cd99ae24ea865cf0d0e41432678682f2a18f3c3446450c5994e224a861ceb7011d43067848846a17f3c8c02d50bd9dea081285dccd7175d393e74c8e4ea09b35bc78c8a82a03731142df8ed709a6070c80d8989209a1052803cd65200d3a6e6b88f1b117d38067818e00a13f31d484f4e3d9e2638f2814ced7205140467849010a0ab3c2482a50579e06415a708cefd1c2133de7898cf6a0e33c9c838509d9df24272759cd111d6539867388e609f3b3a6c7ce507f9e4e41fa848cef921213a0678989f11d0218ca62acf2318a93d6e6b28f5aa1733b5c80d50179ffe405a709ce13092142de85b90b90c62121408350b9a172083c15c8630a17327bc5da8106a16f42dc85c89ef1006041a85cc20f0dde18c285bc6311096041a85acf090bda2dc405750b39aca3b5c80350b19e460eea857cf0d166a29dc12a8720a15b3bd46b58d670ef23d8a855c18b154228a2854c58f0e01429e77c873f001e10c420f858f0bbe1ab45898d3d1339425e7898ad90aa22fb2727cf0300e60b1c3554f4f9e9e40327f6ceaf1fd938ce6788ce51c660d640ff4e479dfe251a724c7af1a1a38ba800ceff0afd394e77a84bf06821cfa720cbdf1aca0f0c8034f6b9d6a3bf41568f6a9a5736bc5264ff197be3e8620f88ba9e5f28b463090649c5323fc8064f83856a0d148054fb58b7228a4429889a97f73c340a14e098eba0ccc2a18e0917f62fd47da4e099f063822828c8df12ca125c8285087a10e07fc1138adf01fa1abc5d388a10ad638a26eacdd51f423cba6fccdd51bf20d8c7f884110a2d37566ea8d2b18820e9a696cdd51a5530be6418c2f1af20efc0508d2d0ca61192617cc87185e1f4c5204c2f95fe30ba6eacdd501761dec0e3849712ca237c20d853b0d9639040ff4e1f8fc233460598e2b8cc639362fe8f9f8f12300e60184af210e3e7a6eac99f10b61eb41888be7065606446ea8e4d19a238aa6eace4d190e3752617c4411a5b1cd469681770fc202cc33185fd0f123e7c6718c03095e089c56f80fd0d5e2e9c4508141185d34b60bb87e10166198c2fe8789180612bc1138adf01fa1abc5d388a11a5a0e9c0bb87e10166198c2fe8789009e21cc70f8e5306de078c1238b150b420f3a729cb751ca53e7e0ff8c03095e089c56f80fd0d5e2e9c450856b1c51300e027887308d2387a70cce1910e61a0c6778c03064d386670c8ce11f3d386667681fe9c3f387c70c8bf917423e7a70fce39064d381640c8e050ae138a661a8c2d1c51389e71390011c3d389e6758e27064d387e70f8cdf1f3d387e67481fe9bef387c6fb4c09980a058c27c83ff06b23862602cc0518072fe45ff8c030921389e5fc8bff00e13a5674a8e2718122fd48474e959802384c5ac508f974238b271cccf11c71384e709908f020e2a74212508fa11e27bc4d98106a11f000455c84249c27384c84780010e221092847c9ef07de041a709c10703721092602cc03180a423c7094e199806301470c50379e4e0c5a711cf67055e33bc67587cd16fa)) (q (ReplayFast.packedGroup 6 0x4bce5c9906ca5e33834044864722514b4e6408c7b25a648ea87fcc7b18fa440441d90fea5df46c47128d191f9d4bb67569112a5d73f44974cd7325c34b8479b52e79a22344c70a52e599923304971d05b20324b866df8f3499cf155c48c8dfb1fa14b7667692dca59b4b347e75085a10a339c3d387cd0339339e6708ce71c594b7e7568d0f1c2241bc41b86d925754b767c48e5aa5b74b2c92152d99daa49c296bcd19248246cc7568e1522264b56599929ea5a7068462c8a8ea5a33b5416882c5259f49c479e8e36a59b492c965cd191f014b262f88fd6a00b34343f78e2ea14f3c748534fef9e123ad47f74fb19e123ec27abcc431dc23d5a7fdcefd1d6a3fea7a2cf031aca3d1272ccef91cb1419636b8ef518ce41948278998a0f33bf483c50639dfa418a841cdb3191e420a851cf271dba3ba454b8243200a428a7b7cf1d1edd374677e8ed51ba13dfe77a8efd1efd456e03885a514d22d64237915a9bef01c42d28a690f4e01546fb4fc79df23b447e3506f9db641ba963ce991e06115c355506d9e4632c4836504b9e46412a7b6cdad1ed93e5666a817d16563e5289ecda30b1e0e2c89e50f39b6e107c5e490f2a25b310c31c833b22594b166de84470a0a4432961ccd5126a15d47ca52c19b6e24d440b90f2a57f368c49a859d22794af66de8935119e443295dcc43126a285489650d99ce6087486c52b99ce6083486c52b799aa053c7ca52b599aa0d9c7ca52b399aa031c7ca52b199aa1e0c7ca52af9b4605cc89e52ad9b461e8489e52ab9b7a1c9c88652a99886194489652a79886242489652a59886049489652a398861524896506792ce419a7bacefd1dba343475a8ef50f9616ac5138f750631416675a8efd0b8e4162950cd131dee0db294fcd131dee055a94ecdb91e4a0b3a80fcdb9203d4a6e6dc8f2503994a667838d6905b94a5e7838d6903b94a5678d8d7101b14a4e60a8ef305c931de63b8f05022140f6640903ca52331ec78c81f4a51f31ec78c8406a51b3c646b786d098473bdc61189f8a5173bdc61188f0a5133a647818072a50f3a647818492a50b3a647818288a5073a6478186aaa50336e47928aa8a4ff344c77b857ca4fb35a4783870ea4f73c0c6b2861ca4f33c0c6b28ad49f533c847d452779e3635c438d52759e3635c417552739e3635c427a52719d6a3bf44f54fa79dfa3e9a7c8cefd1d6a3e42937cefd1d6a0c62936cefd1d6a18b27b4cef51ed149ae78c8d6f055549a678c8d6f033135d66b78f1910f53c2e6b58f0b1aea235a788cd6b1e1635d41804c7998f23c446128b649d5730842c7866b1d553ace737841f05423aca933cc210c7204fc755526580e2169453487cd22b5498e737893510e23aca930cc21126a1164755525f9cde29e4759525d9cde1b247594fd39dfa428a772cf051ace3b92773cf051ace3b9a654cca919023f4a862cc5d110a06dc862525b98ba2c642ed90c4a4b3317435f86ed2189495e62e89912189495662e8a9b218932e674386bf149e32e2929ce87129e32e2861cc8f0b1e1b1c8615251991e107c14f90c2a49f323c49a886f21854936647818f21853f3e0ff8fcf0e71411e82381fea0a341440ff524b83fe0d641ff524983fe15ac3045247843e280c4f252458616237438f85889c4b0c2c46e88c11c4930be185871f02c53f961b584e9019e22cc7f28c2f02961832617c953185d40961b59025128135ce6b9836aa10f0dac201837c9c9b1194025890b13b13ce6232804b1e72209a7decfbd08c93eee7dd846499a30e9c2dc8cd116aa01aa7cbcf97074d387e70f838f074d38ae71582c1031540e614d90391c99422619388f72112421a7bec3271efa0562921c73902822052920c0390e7148fe27480cf0e0e24c27f3cfe709d1416e82d80cea47b21b40458c03177213b291dc86d1772034a7cfcf9f07ea21b27f4c08b1fd2300a6feca41128237f434b4fb79f6e290291cca4100be028291bc04b0a96209a91ac04b142e276262dc8850d76316a730c8850a9a3982919c885178d48c6442895aa45f2214256522d910a2022915c88517293a0e35984391d0548a635981291cc1489e35987daa44b1acc04652238d660ec2910c6b305b537660be89711bb136460be863d1b2140560be90149ab705f42b98d5aa43f05f438b521d8b1e088c6c8521b8b1e05346ad4ea78b1e235475352198b1e048a90bc58f0de548562c78be8a427163c4e852118b1e1132907c58f009148362c783c0a417163c27b52098b1e13ea903c41f085e3642765c41f012a3b2a902c41f01d63a9a901c41f07b9480620f82bca3ff107c4e651fd883e23ba8fdc41f005147e620f82e0a3ef107c06d51f581ee061c62d51f381ee0cfc73051f181ee2d6a8f7cb190c8a3a0a8f6cb1914e6316a8f5cb190bb147a658c8b78a3cf2c643d451e58c720a9c76551e38c7224cc6ad4d318c72185c69851e18c7207dc75351df8c7207828eec639158142ee22380212175476e22386b91bb144e622383bd2271476622388db1a61301e2238901180d475e22385eea3ab111c11951d3888e07aa8e8c4470215473e2238acca39b111c40051cb888e13aa8e4c7850801471e3c28a5ea38b1e1425451c38f0a23928e0c7850b8546fe35f80131d05427e35f8a5b213d46f635f8a191cc146ee35f8bcea3731afc47551b78d7e) (ReplayFast.packedGroup 6 0x48c481e8c6f1ef216fc9a78c73182e39c474c8c5b1882330c5b3896125924d0c7cb85bf182e48cc64a92291cde4c32919c5bf09a648cc60b90c517261c1476d8a8524e210847fb8c07132e3c1c70a8e6f1d5e39847158417221e251405f90c8a69f4a147428e89248e0f4c0e78a8526924c32999cfcf26663882851c393250a3a147449247039e1f0c5428e1126664c3441b84211d76469c821934aa2b331046398c7118de30d46168f79182e39c48b08f8d1d324a1c5b3817b07262584964908b245e316c9a18f9722b231bc94389612442305c1c9908b23e2169c0bd90a3226d45667e78e2122b23bcc4a288af269e42547cf8d0f1dc231cc60b8e711d32316c6388ead25f231749158cc31d6a1c1476d8a8524e220dc2108ff72352265c6d485f326a2410c77c9039182e2fcc6478c95245239ec94592470f8644d46038db9019a46b29a8d0c5180e4484783910f1e2e0f6c5b890faa69f46c47328e911cc2438c64a8e82a2b3305c89b534da4924d3460b8545145a056c943915907254d368238d19185a38829a5c3d31c8d4cce7568ee1188231c46378e711d3234b470c8eb50e0a3b6c542930d1c221f0c41b9247257a3a248d592851d0e2d9c2d391bf259239b49a18f97212a38ac7cf8af926654d267088ebb268f10848218e46a61b1c1476d8a8524e23fe470a52efa4964bba741d22122063a0c20e930ca5f33bdc3e192f9248d4d1696d8e10a2d3310470f8ccf1996330c6bc8dc31b963eec7f3908722d14d0e72186e120624d046418fbca683334c6678d791af64cfe8048fb6a21f425481c81531fd1428e45785f509a634646398c171ce23a6462d908b198630b47bc91611f1a492c871870521463a1473d8e891d2239849238e25192a0f4c4bd8a85218a38445eb84212086301c89a8f071e4a443a851cd19245e31c46168c171ce22fcc85187051df23b6c54285bf24e210847fb9043132e4a2c92383d31c8e3aec70a50a39c4a39948818e61237e107464a930d889e31da945d1c5238231c46378c3522163914043928aa2b3422c89b4ea39d464562655cca71956426a985ce9122054b6e60384209d1f3a3c5b3932e9d1f3a646968c6f250a4a1c7428e791d263a247478e910a8a12ec2e592db1ef2491c9968c411c3e390c6678ccb198631cc8b08f8d12522f0c6c7930b260e4c0c84a900925924c347c0924524824b8c4bd8d8f199e310470f93032012352c6a38ccb19860e1480b8f351ae63cc477182b51dd2428c7e8933f1b1e333c6208e1f2606402496489ed020a4c2c84a8e432026352c75a84ef208646ac54f82091d5e427488390371c562dec78f835f1fd233441ed81d518aa328487d533f87a6391a99ec9551db62dec9388fc51fee16a44cb911d1a7a40ea99dd1a926714cc66d79330a673351c6718b3d106e4cde9389335a4da0dd475453339a1e4aea998cf6122f14cbe6168c35199e3104964932d1c3e363c8049302a65b3cec8b08f8d265634647e7532ba4963e027b8ccb12325405e1c28b9f02920d148be9043153e08247e38e0f206d4c366c790091a96352475a930923663ab49868f351b7e406479b90171ee23b8475a8d3711fe3e7c60d91a918ba464a7b8d2bb1842343c8c98f9f19621f947e8917d1ee23f4a80bc4ef0fca45f2986cee120b63cc419882b51dd2405476592b51ab24a9a964cccb19864b2296dd15f1e76151425d92da9fff373c6e38fff261a405a994cfbf22ca48ec00590aaa64f49047c053259b9e371c70353239dba3e42990cedd1ed54c7e6938d1f180a414498ed15d178649046138c2ea6372fdc5fe92659742499298bd1611f1a492c6938d1f1e763e046138fcea633374c6e78dc71bae4c646e98dcf1bae32ec65e8cbf1e6a3edc6b98fd0a6334c647988f35198a331c79b9316a63345a46e98dd7103240947e88c8d1f6d4c5e7e88fb69c3f34b470f531597261f0486d53139d4a4ae2980cc1d1cda462a89ed09520723e7c12a8fe8a55f34d46f28d571a96351476c92af200e20a48d191ab1dda44f47219300a27b49a476c8de51afe1f5447f900700123fdc7e9913ca60323fc6d78de51b1e35bc980930319124c1c9898d8f1ade4c049818c8920123b646c58de51a3e4abc8038829235e178c004920d1fee317498a89ed262e1fcc3be930b1cb638fc6768cf11a8e352484a903922ca275c80186e3261202e48ae930ea62f31946a3926d1e3e2e4c7e453159bca17c46618f30a6273f446618f36a62302e48a1530f987238228becd4b1a8e052480052af9db234d468c8d1f1bca355c62e8d6f26024c0c78c8c871b1e352c6a28d8b1afe3ca41e187d50ece46bc8ed88290712228c30292af22fa38dc2e68a1111063a1c4b585ad0a9e243c9878f871fa2404c9838c892012381c6328de518ba3c646b789ed1f3a3cc479a8cc909063e5c86d90ef212a06ec3be8fe9207244445fd867f1d35381e2f88e06a61f20647028f9d1e6e4c367988cc51e6940fe6418f38a2b3456481f852518f14c2e6208e4320263e5a984d1611f1a24a468c8c3524814b766718e9525ba2fdc5fe9264a60f35fc370930599063932981cc871b1635fc97d53019882387a97dcfb725f54bfe0078e55105e472c97ecead1a32385496a92eca5f7320c7dd52f99d124b1c22b817b2382442a97bcd7b1b0e3edc7dd52f5a476)))) (q (q (q (ReplayFast.packedGroup 6 0x4acaa24c3a92539511e9bc8c63288b4ebc9bc5443952e2c0c9ca544192f6260c84e943f9cae38baa1ecdaf1f56090c858543b9f16419aa1cc8e11dea1de4853543791fe38a4a1ad41f05e150ce3fe8f9ca8632b6487b542f8682450aa16cdef224950ae7a2911e9c833b648038e4100123d8483e91430cae090c93654299d6204647ab542791c225541d99060a84b4fb4a11c0b903923d348a1541da83a35caa10c53f2305507e811912d1d86401aa0ec4c30baa4e52a0dc6ad224950669418ab3226d4fee9b686ad27f5505e60d82cd21c550562d4858522494ef69de91129cf34a0c73c9192a827343c47f937b28234824951540f95b243d2a06d2790662502e2f1900aa813130c2ea900aa80f2a5c581900aa80b4f1c88f54039daa401aa00c8ff1a1e36bc9bd82f1118a44b47c58e0f20ce3e5480553ff98c64ff60ad9136a7f7449488f8a490662402a9fcc66112aa434a9fbcc8925d54fd66969368a7e702940d683c3272d4f5e2908ed527ad4bae9b092fb1b1a0fa448c865b25d54f5e3e593d6a7e3492c8d95369a6d240e29f7cdb520154fb66b48d6b01724eca9f5cc611d224a22695cd0d1ad6359c3d78d2aa7d306b48d753e7a7922a929f2cdaf269d4e6e2c890269c7338e482e826322ca4e6c84a53e3a7762f0c8ae8c2f1a3230d492053e1a03a15bc6f353df860645429eec3c304864f6e93d93d99e7a49da9ebc661270f4e1c8084ff19fe244d29eace65183a4d6a7bbcb7b1b5e3dda9e9d1531ee649da9e8ce6726154f3e7498e4f25123cd40128e1ca79b4254365916504c539ae78c8647232239ac71553cba7764ed29e4cf8b22a94f1e7ae8858a78b2dec7bb53c39aba358c6b58d67149a356c46253c1987a30e486890e3182e1a1414353bfa2424ef67079106a77733c49c29050a77345949dbcf9721294ed65e18c2d185d4ece399914ca76317dc2248a2325c5434e6b48d67270e4462629c84921dd43468688c5321a54ebe60c90e2a75b32c47e453ab8e524e929d4cf8b22e54e9e12192caa73f373c6e3939ea74b398c60f9190a747399414353a1985a30d4993539f9ae64e569ca8f36a73b388c79d8cf127314e6e62090b71f2d4e667e78c2726554e5e80c905b272b32ec79a5393978649148d99391984e49029c7cc61145a4a1a9c6cf351e614e2e6b58d671b5e25329c4c15b21a14e1e7f1926e9faf17c432d83e91fad4e168b193839baa1b2a9c0d36724814dfe6338c3526fb33c48b190511a32388c92091b31d2231bc9b28b6725054dee6b58d671b5e259c4a6537999de3d9c67293779c122fdc5fe8c011bed4dd60059300a6e739949ad537194da4db29b7cc3524814db67e68d691ace41541ba9110a6d738ac9b4cc411f2d4d9e631815b21ad4c1637093611afa4c129b2d36125f636346679363a59240229b0cc411c3d4d7e6b68d671de244ba9aeccc31996333c974535b8c42462a9acce7525894d5e95d8be5227d4bee6438d891afa4bea9aacc831f794afe8a38f15a442258293bc2d124d937866928d232349355e7339132a5033b74936535190be318c8c98937219d4d4e5e2910aa1931de489f4d718bc649ea753cd1d1a363a9a956caab24d94bce63292f2a237115c9424dbb9baa41726f5cde91be2453a6facdf51bd6453a900cd591db6260c717800f1caa4b9c76d89831ab238bc0078f6124de364c7a685a924022f948d1908d20c60b4497f907d105e286c2218aab0cae351c6d18dbb1ad633ac6c6911b255a364c6f28ddd1b5a447c1c289551e594ab69568a910cc235c477a8d751d5e011c72c4d71a29e35c48648dcf0b0a4762864d1d31eaa473493e90c8a23733ac76d8f6124de364c8ff8e5523ae446c6e68dcf1b7e47649568a91048619849a9909d07524d4288dcd6b1eaa35a48a68d8d1ada33ac6b38edb1ec249bc6c98e5d240247fc7ed8e5523ae474c7e191cd2396446c9408d932402474c6ab8d531b4634a469391db1bc236b48868ecb07e644e493b806117163cb2940d2d51c2a37149568243250235b46b582430cc23c5288dcf55229a364c8eb91d31f8647348e58edb1b46427488991171c1e446c6948d270752476c80f8ddd1b5a40dc796511b9b2649cc94f911b2502090c6e292be9b773b6c7b0926f1b2616a48ff8e552346474c7e18f55239a472c6ab8d531b4646948298d091a4a36ec6db8db91b8237246de8ecb255a3abc54882430cc235d48648f15213a4a7c88d927307ce453293ecd291a4e476a9a9d1d726a63abc1f9927d22094d4e70a8b3326a334f494e9188a4fb1e3c89c510d9cea36f420f82f9221937166e28dc722e1446e5fd927d22353c5675783f3220a3c5449c914d24e53c565fd927d1e29432688f914f078a4a5494c914ca597441c7d690b0a18b457c86292dd1e7646cc9218afd2595431692490472362346457e8e20a4671ccc85f534f8e664552918cfe9212a34b47cb53339a3e349c851cfcf1c41456696e8c35185a49248238d191c413e961c292e29807300c00586211f49397e72f8c02a69b366c0c18b2d25354d263e181cf150a3b6c98683d326913a3e7139003187a4224747931b1c323e24716908f25ba45847c68d2d269a3de46168c3518de456436b92ef214645847c68e8f25ba3de46168c350dae4bbc7138c3d263638647c4908f1c5a34b49998cd3187a) (ReplayFast.packedGroup 6 0x286c32b915521424502666cfc51ec20dec0078ccd1ca64552a43d4811c72521c7c1947512324f3a7c1d4811c72521c7c193651e1e520469093b71a1e34649dd8e23190e36246b58d6705222d9c7ca8d8d26b93e567c3930511fe38a4178912d1cde3ab461a924123664fac79494051e2e4c2a7c1d4811c723e0c9b28f2916ce3e527c1d365290238e4a4394751a424edc6878c611a324eec7118c871b120a444f68f831f0e4c1447f8c35248239e4178912d1cde3ab49e691b3072e522ca02546f81723d7c8a18db5105e51bc805548b9e2e4c2a73ccd21276e23fc6878d6b1ace38a41358a6d13423174a2f936910922dc47e44f839b1a4d72a3acc89290234849db8d0f18864f8c9b092fb28ea3e0c73c8d8d26b939e67e88e791e523e545b393649f0731846438d8d1b123e0ca408d21276e36349ae8f4a9f2b318463792869cf33c3ca4093b71ad6359c9e48daf26f2293459188c526d23e2c9a75475a8ea3ca49e75475a6ca520469093b726c24bec6c6947527924d747e8547596ce217ca3a8d8d26c24bec8048c6118864f8c9bc8e791fa23e549438ab321a14f3e9b28c6116ce31bc9434f9590be520469093b707d2196c2ab92e31f2a0f5c9b4894521a151d66308c871b1a36247c194811a424edc6c6935d1e953e0e7c193051f0e51d47028d7316ce4f3a7a5d36125f6321c6c48f871fa250049824e799b1a4d729dbcf9f18824edaa43d487290239e471c537da6ba3f42a3acc871b1a36247c38dfd28ea37ea73cd36518c23ca45b38c6f250d3e0e794936125f636347c194071fa238146fd8b671d264a22a43cc89290238e473c9486a90b16ac9c352df93064b7a830c7cb20c14f36a408c4327c64de469093cd1c7130fe4aa91169cf331a46c6936125f64024a408c4327c634846438d691b1235ac73c93791a1630fc7878703146a2294a42936928be3e1c05c9305228620bc5f28f4d1eaa16a48a689d720160cc495d911f1cde3ac47568f170b2a4dac71e8f97212a459413186cb186a4df261fccb1187e24647a54c3fa6ca31a461f89ed2902310c9f18e7926f231a46c6936125f640246908c871b12522c6c6935ca9173e1c98290c7291530fe61a937d1baa1b2a7a5d365282331a45b389ed250e076487750c7851e03fc9b4945f26ff212483654899ff2384273ccc691962306c0e593651d32217c5b390d7156624dc73c5487a6c24beca438fd129124dfc6438d891f0e4c14863941126ca3484a408f4b26d64c1468c8e392776388c1488c35248246cc7488e670256440a7a5ceb115f23d2aa08cead1e9612dc80587af1b5e0c0c8aa837b1e9a260c7244f4b9a1e50447a554579a1e3484a408f170cb2515c9b550c7a902310c9f18e3926f22a9c60d936518ce217c871537fa6c24beca438fd1280252229e6cc411f2e4f349bf5489a6c24beca438fd1190e36247c38d21290238e4a448d0b218e3c3ca1293690ce20954982945f284e30fa863d48926c24beca438fd1190e36247c38d8d2012520471c90c7186e36349b092fb201231f49b24c3798c230d49be8dd50d95431e98290c726c930fe6308c3526fa3754365545f988248c263ecd0b1a323484a4087a3091a3efc9dd8ae718fa239c2958d2129021e8c2468fbf0d6214849b48c3f28bd31f6a2f86cb04c6459484a8f97130631f461b8c7b21fe38bc87292411e2e2f942ab90611e8e4b94a2e8de6a8bf2d9c7568f1d1a1631847198f8d130631bc6618ccb25063a147498e8925c638ec16882431c2241dc41b8fc506823d1c8d192bb06f6517c8a850c7a902348468588e1284a4da46308d192776388c5b388e7218e2384a4550c7986a4df492086cb2366098c7489165250642540ec8ab31f2e31f464090c6987f1b2c13191651bce30ee84a8f9718fa30ec61f8c8125a642bc3108286a9173ab45b38d0b18c2260c6378cc3199638bc941800f1d0a3a4c72a92e3070a444aa44d36125f6521c7e88c871b123e1ca408c4327c638e49bc9489154e0b34982936518864f8c9bc8c1b18c234649dd8e2310be2d9ca458b6718823184a40923118de4a0c74293f8a91730d492091b31d224a0c5599136a913520462193e326f2306c71c948926c94fe65bd93f8a913318442f90e2a90f36349ae54859b1a4d72970cd7307d2196c97054839d5a0e147ab545f9fda517aa40ce43204151fe7608d5aa72b35cc0d680a5272951f676192baa8f70b1471b54799ae61d9c3729394a75f388c8ae93af1f0151de0d680a5201551d64478913201541ae00492091a1a41aaa39cc2f26f151c656c9300a8df3d54a36c9d7229950be85891531ab250baa35cd6b1ace36bc526946985e223148118f8b24f2243c8aa53e19f7e4f848b24f959a1e35ac6b38daf149a23147c591550606402c77484b71f29519e83e913ea8bb388c580865928ba46caa32c6b127d94f266d787af1a563d7c46283412791518e6d694619dd24b0aa2dd139082941ae3d78f4b20d6516aa2fcdad24d151767f690aaa8af3ac457c9457225a15daa2dc4b720155166920915ca8ab1e5c65b8bb128a9515e6b68d671d623bb489554559d3a3e72a19ce9d2865514e83e9180a8a31de42c29143224a513e7a685a8a75f4de463581cb275d50166b58d67280a40329e3cd0d12ce3d2c9e3914ea887510c6b9544d94ee0a1aa25c0471de2)) (q (ReplayFast.packedGroup 6 0x35a46c48d6b276e070c0e5814724f24da400486fd215245348a5873302c237f49824f6fa1c6305c143868521a151a669d903a9cd741248585437a8ea343c6b58d67286d4dee787948127224de4a3a93bb1c4630d49208e43260a4dec6208f81183239aca348231059a4e94a2f91b31dae25547b754699b5e51d46b58d6728d24032a22d46b28e9511e6c6936125f6511c9c893792776388c42f944513da217c6c6936125f6511c9c893791a1e23fc9ae8fd118d650d460d90e2a88b4d747e88c6b288a3e049c49240a86b51d4a4094351cf1511e9b2937b12ce217c9c8937928ea4eec71194591f0249049b38c21183651aa9bdd4751a1e23fca0f82f126f53db69c893791eda4d9442f8c2d1e1e52049db93e326f2051ca238d2126d2520463193b71836502c7799136a88f52049db8c1b2776388c7c093ff24813db6a4093b726c24bec6c681cb26ba3f429c8d3bb22ba4e449f14cc190be52049db93bb26c24bec7118d8d28b24f8c9bc8c1b18c6435c9b38ef3182a2514342893724823e046908e4326ba4da49828cc113da217ca4093b727764d8497d8e231b1a4f8c9bc8c1b18c6435c9b389450bea49047c08d2126ba4da442e8ba91fa241b4a2f4cc1a8163f446588c3918da3302a05d4751ad235ac399914d03922a948118f8b24f23db4a055459a776309ca2c9446a8eb32246168d8d26c24bec804948128ea4edca4393bb178635a46b58c2f1c864d74a089305284e34a49e08d8d26c24bec804936516ce51d4a408e4326ba504498293b71c7231849758c6f250d4f069bc93c11e1e1fcc4d28b231fa2517c9b48daf0dfa1ccc8a68aa51f16198491953c1a6ca217ca408e3918c24f029e4c98320ed4bae79493c925d550469b28b67290238e46309411279e51047878e23290e33c49958f8d26ca2d9ca409475276e38e463093bb17863ca46378cc31996375494186cb1d0a3a4c7448e911c764b8c92283d305a225ec1c294050a7e3cc479a8585029244947f99134a82331bc943541b9f56506a9dbcd2d276d5106711948719e24cac7c6936516ce4eec5e18c2f28ea52049b092fb279e34a49db944126ca217ca408e3918c24f02a20d3791ec634341cb94411fa1514e4bd9138a8eb32249b29475290238e4a298cb112321c0ca085453985a5204a3a8d8d26c24beca4393bb178630bc9ae8fd1284e34a4a298f0f154e1364338937928be4da458f93ed03923d347295453a902521c6c6936125f64024a3a8b6727762f0c6178e3918c2217ca29937918f64eec5e19487185e217ca408e3918c236349b092fb201251d45b394271a52388c678932b1f1a514c9bc88e70a561ebc358852126d2517c61d82630d9631bc6618ccb250e4a0c2ab8e851d123a449718e3b248a090c1e982d112f6260c93784211fee410c4cb90a698f731ec5b38c6f287931fe9dd8bc31c462c0432c92451fda4daa63dcdaf1c46521ca408e3927762f0c6378cc319964a1c9418f290aae3a4497192451306090c7248cc9a14242c29f3d4250e664fb46ac93e6a87b388ca4394811c7231849dd8bc3250e4a0c7948e851d22480492250a79c8e3aec70a54539836438aa13ce23290e4eec9d05475a6ca5204a3a9427114a517c0e58a351e1e390c9828c2d290e52049dd8bc31ad235ac6179379279e34a49b48b1f02c2452c0e48f4d1ca71f2c8a053cfa90e4eec9d08e22a84f51d46c6936125f640247198e4326ba4c147e88c2d284d4e3e3e5945ea84f3e34a408e3918c20c6c5b38f0f290e4eec5e18e231f0230bca139379271e4f3c78794871c463e049dd8bc3185e509c9bc938f1a4e34a4a408e3918c22d9c3bc8e5327762f0c7118d8d1b123a147489245130648048a08b03152e514a729cc6f25054e3ea408e3918c22d9ca4393bb1c4649045168f2f271e4a0c9c98f291d0a3f74900c983240233347299270a84f521ca408e3918c22d9c166945f284e31bc9414cc1850e39c48c95427a7762f0c7118e851d224fe49225475a8ea4d92a20d4411baa1b2aa20d4811c7231a4a4393bb1786388ca208c6f248a50e67489282a8eb51d4a1c8c2d1b1a4d8497d90092902509c6948e3918d227b4a4393cb19824de48638b6719624eec5e18e2328223ca411e812f135e4b8c85392451d2231bc94154399c864c12a20cc6918de330c6659287250604bc74492e31c760e14a2050a78ef20e1476f8983214d3306a40885f1c7231a460d90e2a84f521c9dd93a11c4551d6a3a9364a8772c0c54b8e069ec70e5c6868d8d1b1235ac6b387791ec6450c4178225287649f2a3ad4751b1a4d8497d9009284e390c982935d1fa230b47119487290238e46308b6727762f0c6608c61130631bca1c8f29250d50e66378cc319964a0c7428e931f4a50e2660d2451d2231bc9415427a90238e463094872796217c9bc8c1b21c54f3e9e78d0d11c234a4a40942728be33047cb909522ca098c3658c6f1986332c94392831e523a4c74492e31c7650f41c2897b130633229e7d2451d2231bc9414cc9932e4272660ccc119924f3c6648cc118f631fc4708d29290242b47988f350b0a4f1c323936b15b23a0478b8551224a4b8ca1e86aca79f2c0c54b938c98771e8c2468fbf1876459261fcd691ace30fa7a0cf4124e151d6a4393bb2742388a94ac55525293e0e76d93f89cd735bc7cb8e6a9ca7) (ReplayFast.packedGroup 6 0x34346b58d6720fa48248549143149a516405c8c5d27ea24b47e45425a9024edca3a9477288950d61cb8e4326093dbe7b78e2327764e8282ac3b312aa41542888f4d017245027b7cf6f286a1c0c9b092fb1b1a50949ae8fd0a84b52047b794350ce24fd47b68d0b1e1e5092a1acf6d1a163dbc787947529024d8497d8d8d1c864d749829409286a4dec9eb9474a6f73f4451a93f526f6002483e80b9228550d668f8f0f29024d8497d945f04aa22949fa8fd1286a51d4a048d0b2166002483e93109edf3dbc9b24e1b9c6e415c70d4f85a8ea3b547c29006a21b43dc87d8621228b25dc1434fb99dae342c2a782c525fe44fa720ce472539354e1989294a86b50d40048fab28ea5024685907d22860d048aa8dad2016354c2a78657204616a45ef91ff082a20a46b28cef1afa390476a8fb9228a34d408c80372582455c85d8ecb018244327dcd00b1f4247e4a3a94091aca33bc6728d7d223e50a48928d352582099c6f78ecb25423ee28a2d14f257644ae1338eb122ad3ee689a910c9edf4eec7118f6f2741511e9eb945ea0d33c7478b86591a5a468c7a38cef1ada33ac6b3936b234e33dc6e3926a9edf3dbc7b6906927764d8497d8d8d27124d7461a8fd12482511c9b092fb1b1a4d747e88cb118723db469089ed020a0a447118fb91e524dec004882917be41f47fb8f471f4244ac6859390a25744ac8d954479962342c4f6948118ca511c004907d215238bca2c906d0f96517aa23cc6513da4dec7948b9321dd49ce6b58d67096e36d44a6547b9d9a51ea895d4751b1a4d8497d900926ba3f449d88ed91eda44ac2c39272a25751d46c6936125f64024a40935d1fa24ec476c8d6d1ace517c5808c3d21224e8c77b938305a249dc1628e471e3e44d475e8ebb21ee060c8959446a4e7289c9374fb998ca2e4c8774f859a1651d475a8ed51c6e415c2a7900b228637747c253899f1a38ca7b7d0691eda3dbc7b6906927121ac42908c41187a3ee27b7cd0b284a4e24a3a93d7188230f47dcd48128be4fd49dd8c35248230e4a3a94771a163c741488e231b063b54803800910522f7c20a907d1fee3e847dc91ff2406474c9c891b3160242449d18f6f1dee4e0c805927305a249dc16291351b5a391c121929b1d7a392c961809922893dbea3a85e31daa520461c8d21020a0a448488ef727464e0c1689277226a3c7c0608f6f21f54e8e8488e8b08264e8c88153899f1a38ca9bdd4751daa401a834d37b20d14a5688f9295229d51666b48d6b1e4221249fa80b92299431e6328d2d218d41a671193bb27414da676a9006a6f74d8497d8d8d1c864d74982937b28ea5204721930528124eec61a924118723db46858d21020a0a446c6936125f6402471188e1284a4da4a1a800920fa3eac8a1834122aa454c6d68f1f187a330c83491b327ae090ca2f93e920314dee7e88cb129023db46858d2113da51d463290c726f6002483e8ff7228602e432b936910923f2478f8ed524d94deea3a94091a1649e480385e30a9e3b0c805914306624dea9c1d3831c754dee95d8be4a7d33a5c26090fb220629dc9d15069a86a0024685907d1fee4e42a1ad475281223846859279200e178c2a78ec52016450c6d6833120fa4ac29c8c98320ea195c89f4f6da9024f8ca3a936125f636347b693911e1e4de455387f316464edc9fa94351a52349c0e186fd20d24d747e85435a776388c9d08f6d272252049f19379154e2694a2f87f326c24bec6c6943526ba3f42834d4751b1a35a46c48d6b0e6645340e488a3154a408c7c5927920d24fa29f1cc2d27c54e469c8885f26c94e469c88d1927964de463190e3187230f460b82870d0a4342a36c0a32205381e85c8e0723663a147318b012205381e8039057035a381a7b7c29d19a1304e6369192a7234e449bc936510be318c8718c391826305c143868521a150d6a4093b71a1e51d4a3b818128894db695d8836a5af4b4496b4e6b9daa198473590069983060433090b0a88f2b649b54f6d9eda5204a238d291a324f2c9bc8d2719823c3ca3a936125f636346c48d6b1ace4db4a3a936125f636340e58f6f28694db69db81c326da52049db8f0f1ad6359c004882924123eac854946d20194db693c941d170e130c2ea8fd124fa46041ed879328be403458e936c9edb390c9825447a88e390c9825447a6ca511c6608f6d26f64e449bc8cc126c24bec6c681cb26ba3f42888cd691ace3f34888837520a93db678794371c464eec9d05437a8ea5024a1b537ba88e3304a3a8b8726f5511e660944729024e449bc93b7039651d49b092fb1b1a3dbc7b654479c864c127b7d41d170e3f42660ccc110be4d92660ccc11a324f2c9bc8c39187a318c7b754118baa46ba660ccc128224d949c8937918c651d49dd8e2310be511ca2c94091f024e249204cc19c864c12a08d41129024e449bc93b7183636349b092fb201251d49dd8cc1283a50245c384c30baa3f44703885f27024eba660ccc126c950467219304a8db3c3c6938d2928ea52049b092fb1b1a362429f91af20d251b49b480bf26ba3f42a36cd691ad61bf4a365435a86a3c3c69494810396051c9b4941102c2349c694936125f636349ae8fd1290e502aa08ce432609521e6d78d8d1b12002441490231f5616a48aa914f11b214fc8d7540ba8ea070c93c54359e1e34a4a3a9481190e))) (q (q (ReplayFast.packedGroup 6 0x247fb8fab28ea517c9fd941d0cc2454c50d926ca7f73f440e5905f219e0a1c4a2937527ea4dac5d4847d27f551d642f8c1b059a4dcc82f8286a83b318c787885d219e25149fa541f98c63c3c42e909ea81b5024811940d283d34ae4738a7721aa0b6487853a3a776388c9d193e326f2318c60d936125f63634695941d28ea517c9f1937918c6306c86694812776388c6b48d6b1c864d9442f8c3524823e0c98283d10b96220471c8f811dae51dc80380092152433c779894527664fd2695d35d1fa24d9465881cb10be34aaa3ad3e326f2318c60d936125f636341669475283a4f8c9bc82cd18c6306c86694812776388c6b48d6b1c864d9442f8e072482433c82f8ef3182a25149fa8733229a072445190231e8e44049b28e432902388c2e584bb260a3e04a238d2118724daca388286a20338e48598b8728ee4c144408f809c0f306c1668f8ea13f40749d7c945219d50767219020a7b319845bd9386a19b4eec71190cd1c864082866d3e326f24e8c6318c1b1e1e4d8497d8d8d219a517c9ae936510be4f649b2885f18c63c3c03b93f5128a433a9eccfd1196234aa9d1d1b3274b30d49204d2b987230f46398c6d232639c482f82869adf3fdc93750cd98c6306c787936125f63634a3a8c6318363c3ca4093bb26c24bec7118d8d186a49046448e4320124d9442f8105219e417c7798c15128a2acc2fa93f510ba02f498285cb110238e47c08ed71a4251dc61c9007050e00244148e710c424c048c58fab21523d1c9b58e7f1faa3fb49a88f1b18ba32dc8a88f1f21ee437465189bb0eca43349715475a6ba3f449b28cb116e2217c4f68fc91edb17d48674f6f95b2196487b4f4f996a4ae2a23cd6d1ace046413a8cf6a9033224a4053918b52453a7dcced71a16260c7dc92d11c6e4bfc0048ff727215206a40944728be3d3c7b78f6d28ea3cfe3bc8ed50f963d6c79f9140a88f51d47b79481288e4d9476a89ed16e235bc4528cb11e9e3db47ad800921523194a2c8fc8a88f52047b78c2d26c24bec6c6935d1fa234647b6947527762f0c71194471ede3db43bc8f4f28ea42e4004907d13064502a23d245288e34ac6b784d9274a4d9408282911ede30f461c947516024e249d18f1f1daa4f626b7cf4f1ede51d47b69481276e1de46868f5f228636d483e8ed51add4e967c68d2b1eda51d4a40936125f64e947028fd1283a388c7b78d1919e24cac5a48c1f24964ebc8d98e63213e22c42b28f6d0ef251d40e18d8d26c24bec80484d91602381c8809091082a3c6ca12541da7ae517a9d7cf6f1eda1de47a794752172002483e898322814e966958e231ede34646788f8d26562d2492593a5275e46ca695cf6f1eda36349b092fb1a56390c9ae93051fa23d8ca3a94811eda50746c48f6f1b1a51d47b6936125f640249b28f4f29022e1c9b4841500123eac3bc907d228635648aa830324fa33548588f1f21524fb49fa8105052230f461c8d1927762f0c711825518fe090c6168ccb248a4fa4971541da7ae517a695cf4f1ede51d47b6948126c24bec6438d8d1b124edc69581c30ef234347e88dfd22864c14112941d1ea249e263fcf4f28ea2e1c7b68ed72401387675d8e46a75f3dbc7a794751eda1de485c800920fa260c8a04f4f9ede346469494751eda36349b092fb201252047878f4f275e4edc0e183970fde16ac9fa945f109238749b28b71020a27b462a8f29276249e436288291e8e42d46168c7e9c3b21246328c871b1a36249828f871c0a35cc47389ed0d8a2dc47e48c55195e387479a8cdd19b643c4457919aa75f3d3c7878f6f28ea3db46c6936125f64024a408cb1275e517c2c380ff09324fd463281c31092390c9b2930513da3f248778f1f1e524ec493c8ed900123fdc93753af9e9e4d944f68b7119623c3c6328b931f914e26580910ca84b3bdc89c5445930649ba7a7cf6d29024d8497d8d8d1e9e3db4a40936125f63634a228f0f1ede3464a3a8f6d1b1a4eec5e18e23284a4e249b2935d187230f41488105275e30b49228b01221a3b549d18f1f27b151169db87af26ba3f427a7d45f0a424d747e853d99eb64f649c15425a84a3c3c7b68d8d26c24bec7a780fb26ba3f446618ccb1b1a4d8497d900926ca04147b78c3d187251d485c80091fee3b5c9378f1f04864b8c3b2910ca70332d49894f4f9ede51d47b690b9001241f47fb9390a84b3db46c6935d275f4d8497d8c871b123e1c7e888e126093dbe7b68d8d26c24beca408f6f275e50949b2935d13da34ac7e88f4f2702517a695d481276e3434a3a8d651a5651146d788c5241206b47af8d6f07c651faa12d3af1eda52047b793b71a1a4d8497d9425286a3f447b2936513da2dc49bd80091f093d96a2f87cb1eca3e12a1acd8d26b94ebe9dd8e23274252047b68f6f276e16aca2f87af26c24bec9d78fd116e21fbc9fa88491e1e50d46c6900926ca04144f68c552762515c36290b4a75f36349ae54359eda52047b793b71a1a36349b092fb286a4ebca408f6d1ede4edca1a94371c864c129d7ce4326ca4d7498289ed275e52049db9475170e51129d7cfd11e9e517c9c0d481276e3434a3a8cef19d63b543e58e2f20fa37146b74f4fa8ea33bc6758b7126f6371476a8d6f801252049db8d0d28ea36346c48d6b1ace415c71b8d5f0a9e46048a18d6f1e9d4dee6329481276e) (ReplayFast.packedGroup 6 0x349c7448e93248e4b8c4bd83d31c8e405c8218fa1230a14fc77492b69d733c748478e2d1ce216fc2698705150a52249a4930d1c223c5c13a92471cde10847158e89180e105c7838e61237a48a40d991990792465475090f9104a38c296bcd2718c630147818e8f1a32457c8018c4127664b5c6938c63180a3c0c7478f2919a6333c68c915f1ef2400c6208e1f22ce34b47cb8c3d1c32389c9d98f091dfa3ad476d8eb91a32457c76d8f29199e332c6618f791a4e310470f8c3d188a34b470c8e2718ae3a24749924712f60f4c9a482d11c5a4c6c9968d8b1a96363c9818e472012410c8ee8fa125c62a7c1c29017224646147078db523f5315e68c915f1e523de46968c411f2e30f470c8e2718ae3c5c13a8385078a38ac66894712636423c7168bf3182e105c7369349231a491c01d928a98af34648af8edb1d6a31c46378c391ef2318c6968c411f2e387c61e8c451c32389c62b8edb1d6a333c6658cc318da31cc6388c6f1a5a31047cb8e1f187a311470c8e271ce2305c7638a851c5a4c6c996932f1a92362c6c793030f66464c8048c5d228a381c8918fc71dee34f41d492472132449c6688f25118e1ab414592e324363974764903698af2e84847915b26361a14996932f1a92362c6c7930310be1ecc9ae8c15219e315ca2690251b1e333c804935d12da3b6c6658cc318da31cc6388c6f1c1e39bc75791971c563a84971845b04762e4c7e88daf12ce4e9a812d1231f8e3bdc9a992469d734d1c96e931b211e38b42df84d30e0a2a14708883708423f147a99043239a301c1bd8f072912509473d8e891746491c1e98e47226a40b475c8dbd1e4a367c5969239235a4a5c6d991a90ff2409460b8c6310be462c89b90e3048217d4457919aa04b4b249a08919204a0f5c8aa52d7a4623bf47948c391ef230f46228d2d1c32389c75a8edb16f64b5c4aa94891c5a4c6c9968d491b16363c71a944d1f8a40ec2d49368a5af2dec6318c3d1a32386471393472636423c7168e71182e16fc26987051c2220dc210919f1eba468c603815325ae3b1a9f4d18525ef320c97b4c7fa6824b246368c711cbe1e647368f4b232d4da669e9126a5af295c48e813325ae3c2c526900d1b6a4a3275dcb7b1c223fdc4cb842120863d4c41b8edb07a6391c8168ebd1d7636f489091ad161604cc6d9924ea84b318c9868c1718de39bc7578e071c564b2420b93411cc2172c1c99282a68f3b6c7218ccf1996330c6208e1f188a4cb4a238d471a96363c98193071d123a4c9ae90091232491c9718fd112f60f4c9a38fd2a9132a14a4454479c8631bc996932f260e2d9c2e59282a3f714fc95954719e123ca46678ccb198630e46208e1f187a3114996932f19c636146c79303020a4d7480492e3025e3a847e88daf12ce44048ad85bb28e2058437e873322aa294413791fb1eaa511aa38d03906ba118c87d5447a5324522880cc6d18e239c47369196a89b349c7bd8e55228a16a46da944c982b3c3c1ae83db20723f440b08daf0e66449c7accf5922a9381e7378eaf2316105c71551459a4e265c7bd8e55243616a4771944da24e16148c24ec79db63ad46368c73187230f46228e191c4e5224716931b265a4cbc6a48e35232620dc7fb8c5d132e46a47639112a91316fc38294892139449e8928379224d432e7cb8f1b02c21a2c81c8cd1128a0d7414e90caa8d730b4a048c05200645847c68c451a324444a0493b3261e343460290030ef251ac6a393c8a8d730f46228e191c4e4cb498d93611c594b5e6d38da31b864a3434954218ef234341cb91431e9a16a469394512842447a888d24525ba4bba8afce2122be49247c092dca7933b6c9e45413a5064fbe41d9284a6c321f476d908ca68348d472186e12682320c7264e79a59238146698ccf22ce3f4497b9169204a48e27a5d2351c861b846658cc31d423a9497193411c99503694292c71076015a98dd31b1f11502668c8c2d185d4c3e6168c05200630f48428c451c32389c9968ce3261e38b2842d31b21094ece7cf90951a5a31047cb53bb80a6383c757904d25654e8ea408d8d1ad6359c9d193bb27664d944f694091c864082a04d3e3276e390c9ae93791a1e2a2436b8c63260a38e4a04940d1e960bc473c8f0f1c514eee9d193bb1c464d847219020a6c34f8c9bc93a1276e52049dd936125f6388c6c68d21186a49048d98ead26ca390c9ae89ed27de3ab49db8d0f18c64d8497d88ff28264a8c8888fd12412517c1ed8e78a7df4c142e58e391dae4fbc25b8af920164dac82b800917be3eac8fc8e5525ae52042e58e3907a24d94082885f187230f49db8d0f18c636bca3b946b06060f5c0c0915127ea517c78f89450cb2433c87d8c1728994b5e7e892d729020f449b28105187230f45b8865921ee43ec20b9144a5af4b5ca2f547386ba433a61fcb7b187d4fbe6878d6b1ace4aec95188292412415c9f7826aa76752049dd8e23276652049dd8bc3184e192ca3953b3a48245747c08f838ebe4de2866c91128614c060059300a5af3b5c9dd8e2319ca2dec96b511191fe343c75692a314da255488853fb96f61e6486954759e3a25547568f56a8273ab4a0953a3a9024eec9b092fb1c4636349d194751c864082a3ad35d27c6390c9bc936515121d7c36b864b1836318c42f93051c7249047c08d21187a30e4a048ed5200e)) (q (ReplayFast.packedGroup 6 0x461489691e3255e479280dcd0f096e36d46ad92a6a02f343c6a58d451a9235fc6b2800910522f7c90d92bb235636d4957d2af21e72be48794c158f863052a12ce6d2849411e76b82c50f8638dc822d0451c2951d660b8e1f18c623fc57c8e2b1cda105ca12918b173a438c4d292c926813dde6878ead1dae359475a87051c0e20dc7b08ff7209e4aec5ef8dbd096e415c8c053a584c61b2c8b1915d185e4c248018e3f20a24e9262bcc4718ae3014801908918c64ecc7478c41246234b47cb8f29187a38647138f77188248c47948ce3224e343ca3a8ce3224e3ab45d08c17188248c40cd8d2d1f2e318c8238ba11ce2066c6208e1f0b962e8c63f90171fee435a823d04710aa2e7476d870523ce381c9a38ff725ae265c3e191211cbe39b48de822110aa217c70f8cc3259237fc80d925aa08f2e8460b8ce318c6438c9ff9137208e3bcc55f88af0e0a381c7bc910f0842301c63892f89eef38b498d94151d8e3ddc6208e1f18c64a2c7eb885f288e47727e3c23d1f454ade86081531e154af673a92bc9b7b36dc6de917a998336bc66053a9990639e27bbcd0f28e9511e9818d8f186a390ca23935d260e3a1448c8b231fa23ddc81c547591fe29b4a3a548382a60b24603501b92324d0280bd3412592343c75689972546444c57c8edf1c563d2c8805127a2c23e347108c351f9d315e69693b318ae34b49d98c4718823e5c893901721ad449e6028c631d1e3ca454287051c223fdc3828edb1a5a3864713899722e2343c7568ba1182e2a147088fe1224e38149538af9203638aa893cee11a1e3ad45428e11106e413c7e2837b1fc23ab46208e1f1742305c89392a725da2be478b8e2b1cda105ca1283c921ee327487a4c5798823e5c6238c052006310470f8e19187a389c716931b2112318c747941518ae3b1c7568d0f11fe4aec42c92a925463b8480b8c411c3e4c0c6c78d451b0a362c6a38d491afe3ca46318d2d243631746da8daf23b6520c787835d229e292481c54839d5a343c47f92a3242e3c7470c8c3d1c4e38b498d8f09265e4d744f68fd11db649b478f8f2d1f92520c42489a12071315e7948c631fae217c94591dd1a5a38647138c572752343c7708d451a924adc62b8daf23f545167bc92429d8f45847c6892927414a2e5d18545288d47ee8d48694a3bb30f463190e321a2305c3428c3910ad315e787835d256e4f9481c52b7990e362c4d283db1bfa4c1aa0acc352659435e5428fb18e0a3842703ca851c21405e6968e191c4e20dc7fb91a71d5a343c47f92a2a03739b499ec4172315413e6d48da323514b5e9238f79186a411aa35cc2d28d65024602900322c23e346208c3d188a346470c8e27222230e496b9089217200247fb904f180a4b5c84490b9204616a40049217241a3eac7fb8829038635946698c3918c634b48018c411f2e387c61e8c451c324ecc99e901b26364cb49978d491a8a363c98189ed26ba405c610921b1b5e3aec1ed8fd0a67b42e4004920d082a20a40e18ed71aca390c6678ccb198630e46318c052006310470f8c3d188a386499e931b265a4cbc6a48d471b1635146a58d8f26064c1c42f89ed26ba40244d28ebb2352308482f88571c0e433c8d58ef3128a3a1c37190390e66275c7e8927d1dd23bc497193b11c5628747d8533d9c4e3744716504fa462413c98d932d1dfa2dec71a504f9ba238b29a6cb7b25b136e65d0915aa84b105c8de51279e1e26941ae83db246a40e49f28fd1190e3eda7bdc24522ed51ce4a29472a8e344dc8718ef3157e0f6c37190390e663f42815c3d320553f5e9818c871b1e362c7028f8719124c1c7eb9008a68f3a249634c1587be391a815cd4b1a8e40aa80bc85f1a9635146c28d4719c635fc7848ed71aca30f49369017182a456c82f8f0f06ba0f6c81c93e51fa130567848e07182a46ac7369346982b3c24703918b2356105c9a35017970e1f5479653479c56191c13a8eed223e259c796501b98c634b47cb8e27211e38b460b901b02c240e44a2835d219e1f8c8e391c9207a432a75dcd8f26ba31746d78fd11d762dc47e44ebb9a8e352479088490dc61bf481c4dd199c62a146e852d7987234648af8c631a5a349c6029003188230f46228e1927663c0c7478f2925ae308475d92d7184235646938c63180a3c0c7478f29199e332c6618c6d18e631c46378c391a32457c7bc8d2d200631047cb8e1f187a311470c8e2727663b6c9a38eb926364cb49978d8f2606217c3d9935d2012405c60a8d2d18823e5c70c8f1704ea0e141e28e2b28e2334260acc1520be215c7bd90cf1dee25ec457910b248d3dee42f8c631c0e433c89189451ef640e42d48161224d4d1e76d8d591a9e3ca46318c411c3e30f470c8e27268e4b7498d908f1c5a16fc2698705150a5224708883708423f147a9904323ae301ca128e89248e0f4c89a8e470dc640b46dc8d9f1d7a37b48d6927d269a493c4c392b29d7748c475d904f26364cb477e933ca09f255471394891c593aee620923118e231bc7bc8c631a5a3e5c70f8c3d1c32389c9d98b7b268e4b7498d8e2d0b7e134c3828e110842301c1b4893f221e3aec6688945248e3a248279341259207c401d90d6a67b363c6c58d4712aa29b46938b7b267a38d429f8fc51ec250548c250d78f663912827c5cb16464a0c82790d6a02f363c6a58d8b1a8e) (q (ReplayFast.packedGroup 6 0x4c6c7168927211e399473893b3224e34b46208f970e0a0ab46308e911d32343c6208e1f20ee44fc7618ecf1dba2f9495d92d711fe2be422b8e2b1e2a31c49a08f4b232e4b2292dd089055a449c7138e19187a505498d8e2d124e4ecc687913f001e3d8438292d8992f421464b908924b645847c68c09192e422460b8e65276634b432593ff173a01b48de92211cca3a0c96b8c411f2e51ec4148c571c56105c91885c71d064b4496b525ba4b6334c6658cc318da31cc7138e19187a505498d908f182e318c7388e2d224e343c7708d2d1882387c75a8ed50e0a4b6441b8f61209e2f7c82b8e370be645e462e8db523263f628d0c03b1c8a442c651897521f131e689990f91dee3c1c60351b7a37246dc722910b010e13f44ba8c791d0232e2865cd0d238f0ab476a908ca89f45849d98d0d26fa332c6618c6f09a639947c68c091a5a3e5c70f944f1a1a134c747544fa1123a44a1c8b6712c24b24910903d055a48c495f930b1e2e2bb4580891119a24d0471583970c8e1a2c85e944f223940f63828eb51a1a16ac36990bd17ca003c1128f611eea3dac7d38ebf209e3642911d22312c136460ef8661005636446e08dc925ee3cd48b58f31247e3f9c40c8b671fa204bc942537d89a63e346048c611d1e42228e4c03b09fa3912747c705055a3b5483b518d99a6134c73291611f1a30246208e1f187a34b460b918d182e318c66984d322c23e346048d2d18823e5c70f8c3d1d1e2a2436b908903861c1476a8e3700123d447fb920d24e249b48168cf50b8e45dc918882b23923c7c72186e119963e5c70f85f5128a22bc81c816116760dcc9a08e4d1e6a33449648bb720b60634070919aa393472472186e119a60d741ed903902c2393491a8d7b07e24df28e4d0cf0fc647248e3903ca393387c42f87e32592472486593409d1f305c6318cc318da31cc6378e711ef245847c68c091a5a31047cb8e2727663a3c3828f0509a6311470f81c31daa38dc0048829082a48247fb920d242646847a39271205a33d42e391392462105c9128e2b0d1605843238fdf1e1640345178cf6a31b462c8c691bd2592471c8e485a7173a40f438292ff15121b5c9a0908903863b5471b8009082a3fdc9388cf527b94bfe3828c6318de134c6968f971c3e44dc8718945207250e484481c31daa38dc00484151fee49c467a85c7227248c40b089a526814f762e39139219648c296dd231221e171c96d92d89d1f42247478e9125060e4c2d3908b18b6438c64a801924b1489676a8c1718c6390c3708cd31996330c6368c731cca39c45f9882b244a4f74148870d2592422c97f53dda122440c7458e9727ba491a7eccfd927d1495641e925504d5496e6658cc318da31cc7138e19187a505498d908f192e305c6318e651ce238b48938c4124b62a248f98c711a1e3b846968c411f2e386475a8ed50b8e48c420b8e2b1d622be462b92a525524a9c414947b20ae38dc96285f3213147ce8f9918f23da171c9188c83131e1b6c243925717262dc41ed90f718aa130489d525b9c4e386461e94152636423c7168cc318da31cc6388c1718c6399473891271a1e34b46208f9724b6389c70c8c3d282a4c6c8478e2d18e2449c6878ee11a5a31047cb8eb51daa171c91894751fae105c7158eb118ae4a9495492a7105251ec80390571c6e4b142ea85f3288e3b2a92dd1bd231e2e748f690e318ba3c3c2e3923128ea0f6c92d8c8f192647bc74592d728f600244149209241e477284ccecb2036511a8eecc571dca20f2a23cd5b1b6e368c6ec52ffa68226948714fd7998631b46398c1718c639947388bf31882387c41592251fae0a4455b870d11624b248f6908b25fe4d027ebced51c861b846698ccb198631b46398c631882387c84891031d163a5c96b82c527bb4f74631909b24b22dc41ed90e30fc601b48e292271fad4f765ce90e3134a0f6c9a092351c9a4b8c6bc8d7b27ba4df69be8fb69faf308c0c690faa44b2c04227934121c6217c96452ffa4b21fcc8714bfda25227dc89752558bd23c2a741ce8b0c36451a64bcc1718c639947388e990dae3a446378c7125060e4c2d38961211648bc73091bf21c6325c741506582b628b48324c579a1e3ac457c92ba9e2b3a4478a52bf9d224afc94152f79c2e4bda78ac19f02564a0c78a930aa8d730b4a3591b118ae386471393a5187a49546718e2d17fa311c96e8c05200634b49d98ec71db6260c7708d491a8a3ab480d8d0f25fe38bc9128f611dfa30e471a52259a1e3b84952888322f149566029003276630f470c8e27224e5054687908526364d8471650f3a1e644fa957cd0d072e38ba613cd0d22fa43ce83e8ed71bef002471b4bfd9c122fdc5fe8df6a2fb16ac71752ff9a1e3ab47708d8f1a9635146c58ce31afe20bc5f2800f25fe410c8ed92bb23561f948be90f2a8cf519c00451b1a36a46c4602900322c23e344949309184e310c7e7939325b94c267bb92dd23664c249224f77a2c23e3461a92ee98af30b4a358d2d27664e946028c5720063ddc62392ae9eef30148018c572766311c61e8d2d1c32389ca0a912726363ddc7164cd9992a33641bf87f318ee489492a5471a606351c6a494711ea610547e0528b99ea448a947ccd9251d4be67a986e2a55f4b746c78d4b1a8a362c6a48d7f1dae35947638ead1a1e405c82b901b2306) (ReplayFast.packedGroup 6 0x4cee42f82912316325e871844f22053f9e6a38ce31fee482c8b5cea925b1496e76a925a9e67453c88f8d3d1616301a702ce050be211e47c38f3322d6370c6e58cc51fcd30265db8f9127673f149264fcb8be23f2aa35d46b20063014a0493a4a8d751ac6968e19276630f48b08c411f1a387c7cb8c09192e338c6a48d471b1636146a58d8f25ba4cec9218d192812457c7bc8c3918de31c4721932f22b61ecc5b389ed26a6491c76783d31e8a1de46868ebb21123a44630928525063ca441d9307072e50848a1882f001e3d4c82191d71ec21b8c723900124da1a040c18ded25353d1677c930f18c63d147678d4719c651ec96880091fee482c99a4f45a3f64222921d33b192e4b7479d8c411c3e4c0c6c78d4b1a8a362c6a38d4919c645847c68c091a5a3e5c61e946b1df238649d993a51d8e30e4687915b186a31bc6388c731c864cbc9ae924310be0a444b687b316ce04147bc9353248e3d14767944f21123a446309439033e4a14983839711fe51f43e5942924613d167138ce31c5a3e346048ef91c32382463186851e8a1b5ca2790889e8b343c77093031b1e35146c58d491df234b4a1c90d121123c3c76a9339235236d46d791af1fa21fcc05f9307207223fc2618a491e8a453a8fdc6d7287150a66878f2924b223fc7708ef928523ca46068c11181e08ec79093371fa236bc8fd54299aae44cc7158e6f2852315c80d92a7056e22dc27788591bb24a846fa8e46a3f747ec8aa533793a62b3c87d53539d16104c9a9547191fe51f292dd25b25b14cee6208e1f192e4c0c96e8d8f1b1645847c68c091a5a3e5ca3593b31ce2399499d8d1922be3de46378c7118da330c6658ccf1c864cbc8048b6713da51c43bc8d0d1d7642247488c612506067c9429197260e3ca41cb9421228620bc82193371eea11f49718ea11c554cde9188f171cca4b7499781050f660a446a58d4722663bdc99b8f9724462f7471582b719a14cde92383d31d9e391aa38cb6710be363c9ae8c6f281251ac6a38ce31f1a302477c930f28e21b5c84481c31daa38dc0048ff724164cdaa38cc1718c6387c6a38f8d181234b47cb943921123b540e19471252248c299dcc9725ba3cec8b08f8d18123104a358d2d27664e947638ee11a1e30d46398c6d265e490c99d8bf719724b7479d8c3524863de499781050f6631c46378d0f1a8e31047cb8ef9289e491c7458ed526fa405c9188e8f1c5532e68448e1f1c86067c98388ff072e3a446378c6125ba4cbc5b392851e5239947bc81050f660a446878d471f2e32e4a3e87cb246249648998bdd19a2488c81e8e2a9973387c721930711fe0e5c6388e651ce24b749978c6d232e3a1c77a810512da0a446878ee12606352c6a28d47248e3b3c83187cb246249648998cb91b1e4d746398c6f186a2fcc6a28d49082e32947678f1f16e249dc9988fd0994b43e46528ca1031a1b1411d8c23252648b43604cb99c563ac465c4bf79ce22fdc7138ce31c5a35146a48f8d18123be470c8e0918c6305c36b9193211231748d491c8a6774b749978b6705223cec61a924318da31cc63793b31d8e343c77091611f1a3024696933b21963de46878e651a8e31047cb8ef9289e491c7458ed5202e38ac9be92311222440a865d0891d22432a99dcb671ce22fdc7138ce31c5a35146a48f8d18123be470c8e0918c6305ca1c91932112317476a933aa697352c6a3934a9d77070c6b28d0d0ef2363c9ae8e1f260635146a38d491daa4df47ad9231001241f4906921b228636bc7878fd118ca3aea948cfc100123fdc8ddd27124b70dd4936503d856e50a2911cc7118de3a3aa3ece2f20c651f45f24cb99d964a9292ccf17122250a47154e8f882e00ec8d08c9b1c89472676a9338a1973184941537d8b564df280bcd0f1dc2363c6a28d8b1a923ac457c9017225a406c82b9182a6fb3b543e59062a89f352c6a38ce3058a3b34a3d8bdf23f23e848c6d0011c8e03449504c97a2c23e346048c41187a51ac70c8e272766325c68c8e212656492498d8f79211e38b47388e6509a631bc638918d210a3434a2791611a3238849248e271c3230f47c6932b263638b484293b31a1a4df46658cc318da31cc6388c6f09a6423c7328e711ef2302470f8c0b2196472468684d31d1d47268448e91033e3ad438282ad20ee44fc75f8ecf1dba2f940078225248e413c7b08fa71e3e364491884171056472484d91bf24b232e401d84fd025e39149119284a3930f242d3897f0dd24a148e4803b221639144ba8ca309fa43ec00c8e30a393316c8fa91992392494a865cc0b198631b46398c7118de39947388bf3188a45847c68c092766432c68684d31d1d432e8448e91257e50e40bd83930b4e25848e091c518b646fc9108c9526162bb420e8c23239232e2a27d44f21964224748903d0e0a0ab4846913f1d9e003c9238f611f4e3c7c92d8f1f27663434269913f105e067c7488ccf198631b46388c6f237646fc9488c83007646dc3e391c12456139c63c84c1122232e292dc3c912fe468281ecc411a3238849248e271c3230f48b08f8d26564c6c8478e2d231a421460493b318de34349be90cb21123a446658cc309a6387c81e9230992f45847c68c09187a51ac70c8e272766449ca0a931b211e38b464b8e271c3230f4a0a931b1c5a45847c68c0924b6389c70c8c3d282a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39845fc9003224e3ddc7138e1921163e248f48e2ca4af32c438190ee9b37366c94d51e99a164d82a41ced52905451e7b0800f1f67249c85e52ff9af63d22912cd791e9132ae68591c69cc31e8c2468fbf17f23df4365916320a22f0c8d88e611cca400c6208e1f1c4e38648458f891c5a51ac60e8e7117e63ddc8938cab224e342c8e34caba1123a647488c61141e067c6378c7118e6330c66592c9268232ac9188621237a48a41e485a712fe22c443386e9232a4a1465891a11c614fa64939140a343118c26091a1226643e40c68c2299570ab475a8d0b1dc203fc7178be5001e08948278f6119561c147d34cab944e3642894c1cf1d9e46ea730cc471cca2fe48018c411c4e38648458f891c5a51ac60e8f77224e342c73092310c4246f42d39425238e4222730cbf92006449c6858e651a5a31047cb946b183a39c47308d0b238d39868448e991d2250940bd83930b4e25848f891c11cc23c4c9108f05085a38ac8818f172252115c01d8c71198646fc72284fd24a544a675a8eb11ce23b8496b8c711d9e073c8df91bb1d0e20dc8f98f47013244a2a12cc611d2231bc9414f77985a3ddaa0bc621282e48a403652278336255484e4dbd9daa496c7b094209eef3ddc8b28c0121294cc69988bc29eef311c7138e1921163e248478f7717f2400c6968bf5210a38b4721946b1b7a3f74a354dbd99f6422463191271d5a3b846208f971c3e307475a8edb150a1c14938883708423d847fb919f1eaa265c6de8e9b24620b3491386211d32318c70f8c1d1ce221545ce91e7284a32ac8de8e2b1cf637fc62e8cb518de333c9649169250a40249f48f291de202649585227a7fa4ebc87190cf214a40e42e58ef3196232d498693a922d233fc96487331e224d0442e914ca33300ac8bf50599fee41647c8802b2439520e71b920780122f7c7fb90591f2200ac9034e9b9d32449c7568ee1183a39c47848e9b275e40e4a4187c318e24b5c95e8e8923564bb47438e5f001639b473091989d372e7478990411c553c4e60e800b1cda46f29d7cc63028e4eba67dd1271dae3ab47708c411f2e387c60e8eb5150a1c1498692d124e22dcc67d8cff106e10847b08ff719a24af47aa91d317be265c6de917b216638dc976896b1bb6243c78b9181258235e46d38f1319423d2472f8e9b154e18847d7903928e60a74036922721e9426e74c8c1d1ce232c448c909b0b4e4a1a9fec54527f94b6e6318a2d0a8a4a0a845c2630d96458c82894151786400c9d28c049eef2fe48018f7717ea4ffc8428e271c323e247168c411cca45847c6946b183a422c6af93331e8a41945ce9089237a3b54310942124623d84950508b98c6389c70c93ff1f1238b47328bf9200651ac60e8e7118de31cc636908b259231b46398c7118de449c3828c631a5a31047cb8e1f1cca30747388ed525b63b547708eb51f2e387c60e8b9d1bfe46f462e8cb1196a18840058e79246238ac9508eb1106e3d847fb8dbd22d24614778809924494b6e96d8a8926824bfc8c791bd23da0f2462e8cb1196a39e45c3900700123fdc7d58f9123763c7c9188fb3207221749a752db8e0a318ca0b90e3226e48c40a38ef3115e171c96d92d11dee4b5c745910b228e47a455b508ba1121b5ca1c839321164f7284cc6211cc147ce41b8f611fee413c6de9184a7bb316c730840f21c54bfe76a8c711dc23ad46968f971c321884005842d246238ac2e392a11d624b4441b84211ec23fdc6de92c522d2461477891aaa44b06b49614fd9970e3a0e88f86ad1f564d3a9ffcbf9200650527a5cb871cd537c62df806f09a63b6c9b087051ed6353c2108f53227237c43714f15999245027ffc85f183e3ffa68bc85f1cd2307c3af8c6323163ffe8c889d521c54b068d78d7925813e3e60d82cd1f1d32f67688cbca3933b5c82b4e059b9646dc6df85f11c0a32fc7984fcba09e2f9265ec7c31c294d9e2a29366a01f11e48078e059c0a32f47e5500f998e403c8e44ca59bae371c8db8ca51ffd47465f28f47105e47448978d17225131e67d386611fa148ae76a9056a36f11e440c91c91f0d432e76a8f90a393323470b9008a8d751ac8b2931f21293db663190ed18aa31647b65049a0924552916ce3123d6162a839c6fd20e54126824927aa52736bc28990be99433abc77c82751ff54cc69c29050a8e7318ca39509f98c63c3c2f4909e994b32fc663938c9a5f34bc6208f96a31b472c821918ca07b047c04f93269d1f490457e8f80a02f35146a48ee31b6a46a29bec9111aad40be6a58d471a923d4c821934b200234e48175411a00e415ca084fe79a8e3fdc92d8fe69973440c5769146a7df115c9f792c697ef265c9764d9f8e0a49c2600cc41216e3e5a7c4d31b18023e2289ad043226a0d7c8e69043180e44d46cf9296a52336cc044883ca44742dc6208f969beb347468d931b1c594a86382925aa54f3184a0cc85f16ce506280dced51a4a348c0e1931b1c6e38b400487051fee496aa14cf0f1342427a966d2cd1e754cd62ea92b29c8f09843459138a8b7516c7e0531f988242dc7cb546b84c61b2c8b1946b178624a47c69161200638fc828531784c61b2c8b19317263e400aa10cbdf1c6d3aee0ef91aca8d7311ca354f4598c6305c0ad864b226d4ff66318c1727f951ae616946a9e8334342d587cb1e8242f2921cbdf1c6d) (ReplayFast.packedGroup 6 0x38649ff8f891c5a51ac8918e271c32511c84593ff1f1238b45fc946b183a37246e590652112178ca415123980237246e585e32905300684486d7257d481e76d8dc91b96481c8e45447a88e45946009094a88f511c6918d252246423c7c4938520a22f0ca048c052006505661694149c1f383c70a5123a88e448c8b290951a5231047cb530fa24a011c6ba5045838640a476b9044a58f3bbc9274f33954e172c871522592ce42c299fd225267d448e61691229caf03fc9138e5727d14b3e0e192ce9cbf48947db9234a247511c5fc90032246349469193ff1f1238b49c290511786397c7999309258e318498752c7a70a41445e18bf9200634648af8f332612349469193ff1f1238b42df8b671ef2332c6618c6d18e631bc77a931f28d630747388c45232632c4963938520a22f0c6e89308a58f422498693491d5e491c7158e8927de4b1c880928500ae3a849164e5fa246511c5fc90031a4a348c9ff8f891c5a4e148288bc328d6397ca238bf92246349469193ff1f1238b498f90951882387ca358bf303864b3a5f9d08918c23a4473292c91996330c6368c7318e231bc60e8e7117e6311495f819f268245a47f48621213246f491486c10e1a1f1c1c981b3079246549428cb1234238c272fd3091ba2422498f8c610b7e34648af8f7918de3bd462287051db6381c98693491fee39bc92389971cbe3a242d3869128193cce5b3946b1fba2fe46658cc318da31cc6378d251a464ffc7c48e2d0ad2310470f8c1d1ce2346472193d524621b4c79981c3259d3cce8448e9118c24a0c9429193033e3ca462e8cb1196a1c1497f80ff1e661c143698ccb198631bc2b480ff08fa4fa4417800f044a3d347a98f610b524c847d391251b22350c8164f33a7d220bc5f2800f044a3d348d18f610b524c847d38d911e66370c6ba52ff99a61b8491a92ff1c9a48947db935d00563f447d38521199945a61568705199e332c6618c6d18e631bc60e8e7101fe4fa400782251ec24c847d38f1f0cc236449d48dc31b0e32c48b48fe523ea10b474f90d8a57f31847488e65198631b46398c7118de30747388bf328724afc0bd83930b4e25848f891c1238a316c78991bf244232d49298cb92206308c0a2803b1c89448ea238d251a464ffc7c491231c594cfe644933ea61f374484453ff985a4ffa891cc2d2246511c9c29051178650249878bf920064c7ca3593ff1bfe4c248c7c5bf260238ac757930c9bff2fe46368c6328d630747388c732326217c6208bf527aa4f74918840f21c61b5c80d9088a7bb39948c5512397f2400ca238d231a4a448c6169447270a41445e19409261e2fe48018c411c3e4c7ca358d2327fe3e2496493dd17f231bc631931f188251ac60e8bf51cca37fc5448aa721c621545ce91e7237a50e43109089203648c26ffce6517f24b246658cc318da31cc6378c631882387c60e8e71268237fc7328c6d18e6318c84a8c1d1ce2070c8c78bf52035463e7f48621231e48a48f6806d1daa317465893af275240e442e8b870e6641226ffd0890dae37fa9eed3090b7e4f745fc9003263e51ac3d1848d1ba242242df8d1922be3de46658cc318da31cc6388c6f18c6425460e8d2526925224986924712aa09d47378e891fd2300c8de8eb90b4e4a129eed341154e374484485cb18c63074a3a90e2a24738b49978f889cbf307478991bd1c5618847578e5f2245505e60e9416a8eb2e7478994751c55506ea0d934e9bff50e46ff93dd072537fe60e88551bfe479c8f58cb1250640cc9435447a116311ca23508b980242548b28e271c3230b4847908b1f1132ae60e8caaa6eb32d48c9534798c24d1a6dec2c51b79511e98f9446a2c72edc55d91ac98a732c46328c52a88f511c84a91650f4612347df8bf91efa1b2c8b1905117864dd48d88e271c3230b49ff8f891c5a400c8f49126a88f42548b28c2d27fe2fd48428bf92006449c3d1848d1f7e3df4365916320a22f0c9ba91b11d5a310470f8e271c323e24716946b183a511c3d9885f1c86318c67d90891e1248c416690cf26b639dc73d8c7f98de22bc9868ef70f86442c96b4f0996ce066c7848c631d5a39c476d930d0e0a1f0c70392d71fee4d1c74489970b964bb44aa8c7e99570b34871510f9cf64a0a67dd09522ca34b470c8cfaa6eb42548b28e271c3230b49ff8f891c5a2fe48018c4128d6511c9ea923117ea390c9ba9085224e342c7708e1f221e30b45fc90031c4e38649ff8f891c5a32ac893510fa1123a446308c6f1986332c730ceb50da6249c89f8be5001e08947b087052642413c6c88fa6a6eb42548b293751c56334c7328c1d23163c149ea8c2d17f2400c6208e1f1c4e38649ff8f891c5a449c738885f18c64ebc7309039221e2a2436b908918e631b466591931e6a31746588c931986370497b92ff1e62046423e8ba910323f647e84c93a6ba324c23e8ba90b8e4a847f191169927330c912923526823edc7988fd1035a01dc7354e61983a39c442f8c63226e438c20789371825511ea238c2d1cc1511e600909522ca30b47138e1921163f5e7c4908ea59f0ab43828ed5259d51d6757930ca2773b9c9274e619cc2459498f90949eef3e247165199801e3d347b08fa703be466284cce65183a42627b4c705055a249c68687af1efe3da48a3882f1f4e0b7c829533f990e48d497f933e9cc3)) (q (ReplayFast.packedGroup 6 0x2d9ca238ce919c638b467694111f1a24a45e18c431a423e5c84a9165274a4ddc71f91b11b9a42247488c670dae31bc9414d2d92aa3be45bd8ffaa76b511c6908f97212a459471f9003265e4b72a08d4471c7e45848019165212a42dc7cb53399d8e4b726e6d46b1be2511c70f8e3f1a423e5c84a9165200630f461c88571836373442f905f154e3f9c76a8009267250449da4dcda65e4b72a08cd1f1a42363c6c594109be337c48b2931f212937c6a2392dd1be238fc8018dcd1a3234cc6748ce31c5a33b48b08f8d12522f0ca0493771a5a3e5ca358c1d1ce2387c9818d8f18c64d346938f97183a363c6a58d451b16351c6a48d651dae42e40048829241a4f1442f9301275e38ac81c8eaf20e63a0c8d553c5a65e4b729a6d0891d324d3442f8b6726024ebc7998e2b207231bc6398e4326ba464c9838c5d196209d40b08fd110ba4f14918935b1cf64a14794941aa69b4cbc96e4fff98ce307473484bb1ffd3a0e77891ae9a6745847c68929178630b49224dcda88e38fc80191611f1a24a45e18df119d2338c7168ced1b9a511c71f900322c23e344948bc32362318c6968f9728d630747388e1f26064b746c78ec71a663ab46318f97183a39c470f93031b1e351c6a48ed71d06217c98093af1c5640e49a6923126b60b3473f90cf26a23bcc62e8cb71962332c667935d20123f443998f4b1e623cd42f18c5f20ad3a0e99792dc9a67422474c8d3310be2d9c98093af1e6638ac81c8c6f18e6390c9ae9193260e3174658827502323f4442e93c524624d6c73d92851e523a0a699d32f25b93ffe7ff918aa78b3b6c9e24c5f98be1b8a7a5cee11a96351477881ad01324794959534d9dae4d345bd8ff7132e41026f8cdf122ca425485b8f969be3511c6748ce31c5a38fc676900322c23e344948bc31be250249bb8c631a5a3e5ca238e3f20063994a358c1d1ce2387c98192dd1b1e31cc6368e43265e4d748c9885f26b6462c62e8cb1081e4ebc9188fd121c640e403b8a890dae4c1c7a590889be3511c71f900322c23e344948bc319d2338c7168ced1b9a311c63194471c7e400c696946b183a4b746f892dd1d8e3b8477c8d8f1a9635146c58d491daa3f9c99c800920ae401c8d78ddd1bb646a4699917a9be3422474886d728324cba9dace43260d422e616915e9b9b4ddc61693a4a88f511c6e6908b18823e5a600ce8927dd2fd6580930aa1174e1484a91651c4e38648458d19188a2fd48478f891802400c602905127693006616932c97eb42548b28e271c32511c9ff8f891c5a422c5fa8c01210a37c484a916517f2400c891909522ca2fe46ff90891d22318474c8e651c4e3864a2393ff1f1238b48458bf5180242142b48c411c3e51ac60e8e71188a37246e58e4318de31cc6678cd3267e0ab47f4862126e6426491492c90726465480492bf250a31746588cb51f6e067c79493a91f76397c47083f11e294cfe6398c6f1d22318474c8c1d1ce21b4c3829199227e45046ac80ff0a424cfc5b3919328724a146588cb5033e3ca497f533fa59239dc99f4dffa12a45949ff8bf51802421484591651c4e38649ff8f89259e38b2600cc2d212a45945fc8c012112422c7138e19288e4ffc7c48e2d1bfe16fc998806f09a6318c6208e1f28d630746228dc91b96463c6678cd3259240247db9475275e3ccc81c923513ae2cec89c9175153e484c85492271e223fa45fd82cd10ba429465893a89803422c84a91651c4e38649ff8f891c5a37446ffd331288e42548b28bf920064ffc8458c4528d6448c6ff8c01188242546548bf5203532a67f48ed519514cfe6398c6f25924ea484d933ea2cf36bc0c086611f223f141bd8cc11bd242fa998cfdd28d5448e9c29051178630b4984508ba12a45948458bf9288e30b480191271c4e38649ff8f891c5a2fd48919085238e4224998920723623a447328c4128d630746e48dbf1b96390c8b3908b288e335c7305167a4624d6c2f8909522ca2fe46169003224e389c70c93ff1f1238b48e39089055a249c6858c411c3e459c732909907261d2ca12908d19a6067c7618edd1986333c964923926ae421c99f8f19247e046484b52079a164d8284bd0971c5539865fc9003185a449c7138e1927fe3e2471691c7211231bc6308d0b1dc2310470f8cc31cc13fc6a3d8ecd1fe13aee75a88371f8a46a42888db31d764302751c5071d4539de0cf933ea38f342c8e35123a88e42548b2908b17f2310470f8e271c324ffc7c48e2d28d6307461693311b9236fc6e591231fd20b346318e770be2481c8448c6f0e0a505c8d88e071f8a0dec65585450b96334c8528c5d196e32c465a8f311cf2333c804934106062c0c8a88fb707e23eea655c621183a32ac42a8b9d23ce443c8de54179cca1b5ca0b4e7798c60b347138e1927fe3e247168bf92006307442f87b326b64dcc8678e6f1cee39ec63f91b0a40f481c84a91231fd245947138e19288e422c9ff8f891c5a3104998946b0e0a3b5465491b123923cf47034ca998c618841668e1f183a39948de9229282e2e745c0859b15124ebc65490390dba4b2462e8cb1196a4d0473c885d2095481e7ee946aa24742548b28e271c32511c6e7908b27fe3e247168c2d17f2400c9988dc91b9651ac89191b103363ad43828edb240e381c82c9089106e10844cb8e9aa247511c8458bf91c4e) (ReplayFast.packedGroup 6 0x346469992431f8e42249188c39187a387c9818d8f1a8e390c6449009276a04144f693d510ae339c0cf9307072e330c665935d1e623cd42c28fd3072e32c463488a516e243b479494310d5a41f43bc90eaa863453c89286471e2e50c47154fd39fa236bc5818fd31f8a0dec8334fd3a4da3f4c78f90190982398c81c8b1f11b242848754ce7a88e349c6948c39187a51ac91893d510ae2b9c08282911be2387c6c78d8b1a8e339c3d78d3f1b5e13645808f9321223c7c608926d21ea3f14483837b274a439a69fd3071a7e0dec833918299cf34a47cb909522ca511c71f946b1be2400c7e390892462349c70f8d8f1b0a362c6a38d7f19ce511c70f93031b1e51ac7c98b7126ba3f42673d307072e339c9368d3f0b5206f48c18f2d0b0a0d148a791250c8e3c5c9e88e2aa76b4cbc96e50a1a1424552731c25514ee43ea69fcf4d1a7d339e7b0800f1a7f1de4875cd0d27730e5c8a14c7998de50e280bd4111a523e5c84a9165288e38fca358df120064b7468c8d3324863f1c8448d0d246230e461e8e1f202e2f9442c8c791d8a3b3c76e8e4327720a4457393d510ae43aca2394111a3238fc6948f97212a4594801946b24864b746998df11c3e3f1c8448d0d202e390c5f2819f260e0e5c3bc9142a1d743ac69f930716024c2a875cd0d202e164c5f28d491a8a3b8c6da921b21d60e5c3bc9142a1d732246df93031b1e4c1c87584d91602339c8738f1925614c2e848930b0826398c92393b498f3343480b889710b220dc5f28d451a923b8c6da91792436346461c92dd1a6630f46c28d471afe49b478f8e4327720a4408293d510ae31e46da8ee31a963514774917b1cde3acc3ad92b1056a4c1c0cf8bf498f33cb469f9307033e3e4a69fc7af1a1a14fc54b91431a82453a7c9c4d91602424460890faa7734cbc96e4fc79a1a48c461c8c3d1a523e5c70f8d8f1a8a36146c58d471a9235fc6b28ed51f8e04149ea88571c864ee47c9922b0012408c83e8ff7242e486c2d4926d151636bc02c8f1f1e5a450c3b38b1f1a82453c81c930704aa29dc58090faa7733b5480b93b9105206b480350378ece3bb451b90369f2735946868d271a5246bc93e8be510523e4c71b8a8b1a7e450a7e3d32f25b94ee676a8d851a8e35fc80b88371052225c93690070dca3cb2921d44725ba504468c8e3f1a523e5c84a9165200634cc6f88e1f2606363c6a387cb0ef2490c8448e9118c24ee45b38e43191240247e3819f260e03fc83c914118de330c665935d1dba003c94292e31ec204bc63c4fc798c231bca1c53b9a65e4b72921ced524b63cf47ad5411a8223e344948bc3288e4b749219393236234849dc4e8f941e3a3a727cc691c9e3f1c9445243a88e490c96e94111f1a24a49d053ab96ce3a446308f2f24823e0457e93ab1c9e3e8a921d2431be2511c70f8e3f28d634847cb909522ca400c6ab8d0b1a8e41dc91892dd1e7630e461e93d510ae1ecc6378c7126a6513c8a24d57a112390c6ab87cb25ba3cec61c8c3d1a162d9c3d98d4718c231bc6389439033e4c1c07f947d20c604647678e2b228a4c049a988569aaf48c496e8f3b187230f49ea88571d22342c4f68b670f660a449818d8f1a96351c6718c6118de31c4639935d28724a149a9819f1e5245149838ecf26fe49646078d57226638ac737811925764aa45f2918d0a9e450a607cf29020a25b46078c0d182208ec99b8f211fa24f4c78f90fb0a6a43e29e9cecf27a54dfe14788e120724dfc7e85243a88e387c9818d8f19124b2480454719a1651c283bced50f96496c83b8f610a9e490a701c779038635946938d29228620bc5f282251ea646a47a886e31c0637a46ee91ae9d8f38fc8018ec6a74b3ca48585145a48e30d48a2511b9d12446a6f8cc41288e33a46718e2d1c7e33b4a358df128223e344948bc3274a34a47cb909522ca400ca048c3d26ee30e442b8dcd28d237346f89447274a30f461c885719d2338c7168ced28223e344948bc328124ddc81493a5288e38fc6948f97212a4594801885f265e4b72814d44728d6306c70f905f154e0b349188d471c8640a49835469a112319c77c8d191872306c6948f971c3e4c0c6c78d4728d23ccc9d7905f20723c3c16681cb2462390c9ae93071fa205844aa8efd1db62dec3308fef1c6a20dc7e28ff7234616a44cb911d224a41046ef83b71ae951a696e885f265d40a676b91bb16f63d847fb8bdf132e51a48144dcd9be2511c71f93a51a523e5c84a9165200630f468c8c3910ae51ac6748ce31c5a33b4a088f8d12522f0ca04937718364b746998dcd288e37c49d28d291f2e38fc84a9165200633a46718e2d19da50447c68929178650249bb933925ba34646998c3d1872215c631868520f6457c7bc8c6f18e24cbc3d99353248e3f9c76a86f91bed37368448c670dae373496e885f265d37363429136a76b3de48af5339a5ba217c9974ec79d8e4b729d2d3a5288e38fc99c900322ca425485b8f96a74b50447c68929178637c4a238ce919c638b471f8ced28d634846218f97212a45949d28c3d18724ddc42b93b51b9a2fdc756885f1836387c6a3905f154e0b340e592311a5a321c6c58f871bfa32246c78d47272a42cc0048ff724b534b6696930697ef422460d885f18ce3ccc70f8d4720be0b349188e43260e255476d91bb16f63fdc5fb4dcda76a))) (q (q (ReplayFast.packedGroup 6 0x37d49ee91931e0a20ac20b8c5d1f7a42ac7068eb115f22ffc6878c63151244b491b82f1285220f25ffd33b1d0a3a5c60492e2a4cb2e849328df517fe50447be931f185a38847e78f8d1daa4e0c16882c5256d34867138e191fad325e60b8e65192d36f642f8e3ea56f50848fb8f6122d534a674a8fbf186a34a461a8e95210a318c7df8df117f239c47328c171efa4adc74a90851b7a305c7328c631d2a37d46908eff1d16343c68d8d1d1aca39c46f88eb51daa4a846388c7318da4d0c41b92c9233e3d7482792bd2316464c8cb8f0518ba3a1c92a8d352355348674a8df51a42305c7328e7118c637c49b1916518e631b472193430dc24b2442f918b23263c1464a8fbd1af235ec75d8a89246e3b5475a8d651a3a346c687931b1c5a1c1492d88371ec23fdc8278bdf200e415c2ea91809d77427c6878d6518c644dc4a2901d02a6171c95094830be63aea9b1cbf926c536f66de8e8b1d2a421460b8e651ce2318c6f88e0523163b547828c7118e631b47219193232e1b8462e8c951d0e3ef4015924f24a220dc98152b7a0ba42246168c7318da390c9a19165224e1b849648d1d1bea343c42f918b23261c142e3909f1e0a317464a8fbd1af200ac7d388371f8a467c7ae8511256e2932694cba124ca37d45ff8f7d282236f498fd05d185a449aa08ce8b08262f14917ce050f6631bc638910a98ef31dc9178436a6075084221925a9b7b30b47108fcf1f1a4e0c1688dbca8d7493c3154d479a1e3484766947b001220a4904883d11fe12dc91b91af0fe6412c7e8500fa4a2037a9b1ce271c32400c7c492d71c5a171c9684e059c0a37c288aceb71b66486a9b7d38520a24dba996cc2d186a4cb46458f7d20b9446688c8a752229381670286e12062320c6438c891f7a35e46bd93631f6d3816702900e9c7f4b249a15447a2c2322c8014df1988237c4a238e3f1b1e351ca358e1f2606504498f8d291a323e5c84a916520064cbc5b389ed0ef241e46a390b900123fdc83a5079a112318476d9075130641e421090432056422c744845727de4a149188f291a8e41d47fb89971f8a001c76d898320f23c3c6308c871b1634cc24c8521260e40e46fe91b7109232c44d7812f047a3f249718f1f277948c69188e43260e4d749bf53bd8f324ef260fcc1f1cd24d6a845d2471ef2422a997d4471c7e4c7c6948f97212a4594801932f25b94c7ea23931f212a45946a58ec6a64f0cd415893269a9750446f894471a9635146a38d491dc23ab468592df1db641d44c1906f106e3fdc8d192bb235246ac4cb8de5222612943bb9268a5bf511ca088df11a8e4b7ca354d3381fe41e283bcd0b20ed5046a2392dd1c7e51aca088d291a3231147cb909522ca400c61e8d331872490c9188fc71daa3b3c84490170f662d9c9ea885718f243147bc924718de31c49a95017a65e4b727e3cfc7248648c4a2394111a3238fc6948f97212a45948018c3925ba34cc61e8c451be2387c9818d8f28d6405c3d98b67020a27b49ea88571c863224804913d28723614a238e3f1a8e51ac0cf929921123c7c79e8f5a9b0b4c1c6c290891d2231848628f7918de31c46618ccb26ba4a149a98f3126fe3ca49238f3507a640bc2c285c5092a4c3aa1cd13d2822511c96e8d191c7e34a47cb909522ca400c6999243202e390c61c8c3d28d648c49ea8857020a2d9c1488df11c3e50e4a238e3f200634646938d291b1e362c6a3946b16023e4c78f926d106e10847b091af17be01bc817922b26164222a1cd3071b0a42246308c6f287131e66308c78a61f4c3c8a74f3d9e7a49b26c2c7791a4e34a46c78d851b16351c6a48ce31afe070c7ad800910522f7c20a8ff7241a485c8d791f91cba49b483986e3205e161478f90390606516c7318f2d24fe3c5c48890371c5544f6a238d8f1c3e4c0ca0892dd1a3238fc6948f97212a45948018d3324863f1c80b8e431912402461c8c3d28d648c49ea885713da239c0828b670f660a446f88779188a352c6a28d471dc636fc89e8c0f1dc61de46c78d451b0a362c6748d471a92070c7ad80091052408c7fb920d2422484c85492190b5249c493686e31e223c7c79092991c05303e8448e9118c243140cf8f79260e31bc6388c7319964d7494293531e6a4dfc794924707a6303c2108fc5208616a49a58ef71a7a4df4892914f008e38aa607d26d1e3e303c69484450982334482d835f0d161a04800921f22ed303e7318c0f20724df489981611c5639bc7788a0923ca4e4289ed4471c3e390c71f8d291f2e42548b28c39187a51ac91893d510ae239c0828b67052237c489e8ee30ef2363c6a28d851b1633a46a38d4903863d6c004882920463fdc9069211242642a490c85a924e249b43718f111e3e3c847c98e02a27b42246308c6f28714a6626c8b0112ee43ea701d3070baa380c8d480fb253240e489e8a77166a398c8788f171e36449280bd411288e4b7471f8d291f2e42548b29003265d4a666c28ce302c2452ca2d912501924a62701cdbf1ab236b4701828f1f513f1e9219231288e504468c8e3f1a523e5c84a9165200630e496e8d33187a31146f88e1f2606363ca358fc72112405c9da8ecf1dba3224804932f0f664f5442b8ce7218a3de49238c6f18e24d4a673c291261613046619018a76b405ca088d291f2e42548b294471c7e51ac6f8900325ba) (ReplayFast.packedGroup 6 0x44c2957cd19274648c472190211b1a40246b68d6b1ace23fc1cb92af1bd61f2ca2f8b7124e634649d1839724623edc72190211a324e8c6f587cb28be2dc495783971c4635ac6b38be51eba315c714936b114a3c327dbd1431c8640846f587cb28be2dc49578e231d624dac9b28c35020a49048d98911277a02e49fa5273a54644b490485771c5249cc65888a520163edc71c8c6926ca46dc4f6936b21da33dc097884324a94ef649686c521f546de68c8e231e1b4d9461a8105248243348d94deb9a324e8c1cb88ff2462390c8108d6b1ace38bc4178be5001e089483e8f551eba4aec7b08f510d5a38a49398ec324de32c48058f1f20ae37ac71c8f0d18d24fd451a936513da1f647e452af91fe34649d192311d5a4aec4c18be5255d43ce4c190f2a073381498d503da902388c81e9392a193343486450f3838634343bc90f2a6bf48c457c8eb1225a3edc2bb935f2015386e76a8d1927463b846788e1b28054dc676a93a3038638dc5ef91f900123fdc6b58d6719ca46ec536937105a2195c80685d7006e49fca2d52b79c4633c495b54679c4633c4a0a9481193649141588dbaa0ef3b5468587cb20ee110c32b94671c6d4c1e74992849a672deca3d52319a32342c9d1537598364ebc9fa4f0d9ad235ac5248f0c9ce739cc9ba53d99db64f62a1fcd0b1db6260ca1f92eca7df38bc815cf43218141e676d852127b14cbe71c86d7248938169d18d19290233bc7b38ce51c093e5e6938d8d1b1216a4892911f0b0a14fc8c14e05813e2a247025303a7463464a408cef1ece33942e582b11c0b30bc9bb4f83a7463464a408e2319e2492c995915d1f0646ca75dd3a31a3252047118cf124964cac8ae8ebaa6374e8c68c94811c4649148da8ebb91024de2619cc2d248950467118cf1249650448d952fba902388c6be8e3724f23b5c5c39393207a3d2270fd0511ea236346c48ec12282153c7ac9278a0a333bc67582251c5e4504685877922e53d660d680a51bb13b067c58d651b1a33bc6c48ceb105e2f9483e927d200e49e476081c30bc645c46ec8d0b1b5a3f7c0e991a8a4fb36346778d8919d651dc0d680a524fa4762614ce2f2282342c3bc939c9edf13647b7542d94a23eac72e86ad285a41c2965cee91b5a4b2a615cc2b18520a1aa28c30328a216146ac8f5922494c9e8099326a07b404c81e51f3a16e47ca98ed01326394c268289308a22341448884f499e92387a8d8d05123614dae85b936aa727404c9c953a1a0264e827e8cfd125f546d682891b49a6342dc6985171a16e45c28ecd0b723b1490680992409bb342dc6ec5181a16e46028c2d0b72309460e85b9182a3b742dc8ed51afa16e46ba8b9d0b722e530be8288c2e99a342dc66851a7a16e469a922d0512489402680492fa9ca342dc7284c299c4633c46148c31259930ae7118cf1185630cc96653f198ba29329f9d2fb20124fcc7e894791bf54ade95b93f0a6c7388c8d98cf126dd49566618ccb25c531267ce8c491f014adea408e2319e2027c08f92cca63f4af48d55411a902388c6788afd141e4b3264dce2319e25054a40819f1b7548be71c8e8fa02652047478e22a7032f849c052a7982e3a449534c978ea2493a962c6c508c643ea604cedd1dd63022912cdaf244950ce6579432a8db3a5c544946c9c3b0b1493d546ba8d6441a6a3ceeb1b564b2a847d377211d44ee8ce8836a5733a9465689df02aa4ae28ced19d227551ee76d926ea73739b4005939aa5534f546f3539b9d4228749cd4f4f84023d3a745cab520fd36f62fd8edf220d4fae0cf93eaa3ef0ab43828fa698a728d46294bff9db21f548034fdf9b5a45528fed1fd1ffa3f7c67b50859d2a42129e5d3a326f234649e54c5f9daa317c93d5385a0264c746168c052006449a7dbced5257620a482b52fb88f21b846418e1f25f637c47db8d791f793ede70f92fb1be240c46438fb6a0a32f0c809d013270a414270fcc411c3d4f8e9f18df0994b373c65250139c86404a6c5d013190e362c7c3501399e2404c6f852659b6635e46878d1d233e3d7441e826b0e623c2a694cfbf1d2a34a461a9265186a34a474a908518c63efc6f88bf91ce2399460b8f7d17fe3efc5fc8e95210a305c6318df123ee305c7328e7118c63a546f88df51b7a3a2c6378c7118e631b46618ccb1c864d0c37092c90f664f748c991971e0a317464a8e871f7a00ec72284fd25c63b646044dbd9be23a546de8d0f1bea346c6b28c171ce22fe46318fbf20623ad476a8c7118e631b46698e4326861b8496493dd23263c1462e8c951f7a35e46bd8fb726ba4aa43828ed51a1e305c63182c528f635ec6bc8f0f1a8d51ee8718a8928f64b4491b882917be33d447f92bb1f423872954d2d7200645946f3841721563ac457c8e0d25524a949628ecaa3ef47dc7458c2d18de31c463993431b7a449c9649003052225b43d9810527ba379c64b803b245e39144ba8ca3193e326c87d8561047547de7df8bf9182e39c46318df1206230b46398c6d19a6390c85b9343224e388437092c920063f3c4f693dd232645946f38f8d1daa3c14415841718ba4e0c7de90ab05a20b146bc8d7b1c1a50847db935d24a247dc7b08f1f07e24b647e88ea907b62e4c62a8cdf19c23ca48d38829200d2ffe82e9089185a31cc6368cc31996390c9a191651bce36f489386e12592)) (q (ReplayFast.packedGroup 6 0x314e81c8c0b9c863d228add0551b1a4d747e852afa55e390c81052af83020f5c7878edb1b1a32248049365020a217c7118cf12746349ca0a8c3d290233bc67293e31872390c9fa945f26f24c142e58dbb2172002420a927d255e3c7c12192550eca43ec87b8a7728e6302c8ad52af9f563fdc6d79151143649b2609c303235d415664490551fba304a82ad0551826390c81092af18a64c149f18d8d201252047118d691ad648bc82a8e4318a64c14957902127c6363480494811c462124877937926ca30b442f89ed1f92517c9fd8c131c86314c982902120aa4f8c42490ef26f24d9442f89ed1f92517c53693a320c200249048fcd187e4dc29fdce390dae4fec922812f1db625545bd8c551e3e434a917d3f5134248bc9d1937902c21bf48a59365185a0724854885f13da3f1481186ad20c238e436b92451e7e3db4794812f224a0e1492a4fc9909231945b8947318b23f22877cc6520aa304c7218c53260a4abc1cb93c318ba43ba830ced5038638da877ce4318a64c1460983971a1a40846c6900926ca27b47e490ef16e20fb4a2f92550b2a41829e1cd0d1d6a33bc6758d6b1ace4f0c5268f5f05e21de469850559826390c629930520424f8c6c690091ad233bc6b58d671ece3394787905526be41547878c131c86314c98292af20424f8ca408e231ad235ac91793a326f2058437e83db2296517c45182cb1eba3f6c61f9371185a4cba9afd3f5017e24b49bb945f1a1a1f2c8308e2f1e2e11f42ca8be5001e08949b58f5d1fb63d4480690c1163a3c7ca01935f1c7148be7118d691ad6359c05c8d0d262220bc5f2800f044a3d547ae8f611ea245348a5900d143605841279075245d41567878c131c86314c98292af20424f8c7118d6919de35ac7b38ce50396229451a937728be4fd405c8d0d20aa1f2c8029061105e08947aa8f512296058409e922fa726500c9174c139c86314c98292af20424f8c6c690091c4635a46778ceb1ad63d9c67293b718263c3c0e588a5146a4ddca2f93f5017241543e59141105e003c7aa8f61229a452c50d816124b647649c990131c71304e5c98c12a0274c9480993aa9e7f408478f8b711e7e51ea609ce4320424edc6588c651872314c98293e31b1a402461e8cef19ca4d9442f89ed1f9243bc78f8b7107da517c92a8edd0b2a434c3e593791836417c867915b126e39c46094c299e8630a29fdce23185a49549228edd27f5314e721902118a64c0c71c8e0526363c748748e432042314c9818e391c0a4c6c9d190b910523d1c6c6900926ca27b4082885f1daa30e4a4093e326f20f4461e8cef19ca31ac62c8b9318aa4ec44dd8fed26d64feca2f905f21ee105c8ad4c6b9c864084629936513da52049f1937907a231ac5c98fc8a7f7289c9fd50e996e243a479fcb7b28bd314e9578e432042388c9b2810518a63cfc62993651c8640849c3945f0bda4fc47219021270e517c2f68c53290a3634804936513da31949578f2319de33ac424908118aa3ca42fb93f71f4638e4a0190f322614fc69fa87ef2042517ca4289831a1a27b46328d6b1ace38bc5f28f5d17263f2483693f09e7f40f46169467248a3cfca4080cb1daa34348108b710ef23d6c004907d22861fbc9de93f49e7f517c2d58f3ea2633d448b953879c86314ca4289831db634346c6900926ca108c81085ab270e41848318a271e2e295c9d8925526d63a848988e931c72110c613548593063b6c8108f1f16e25214a2f4c53a6ca27b463292af1c864084a408e23276e32c43818c531c8640849db870319624d944f68c651e3a51644c190e91b89516676a9365255e390c8108e23207a30b461c8f5b248a00247fb90a928b23c7c5b8938f24dd516681093b70e0632c44f6810518ca30f47e4938910925164a2f849927e9314e71c82b1033e246492290ed18a63b6c4c18f1f16e24fd4a2f8499270d37165c98fc8a1d33b549578e4320423c8c6778ceb1e3e2dc4a3d945f1fee434c00483810f3242e48e494031b8a43a2957ce4320423c8c61e8ce51a324e8c95793b718ca32c49f78e1b0e064d9461c810513da43b49fb8e391f7241dc896938928bd386e7219021255e4edc68c93a3260a386c86389ed26c9386e721930527de408495793b71962319468c93a32462386c3e5945f114a4d944f68fc910925164a1193f49c374fbc7219021255e4edc6588c651a324e8c9188d1f1c5e41444178f511eaa386ca2c8e3928de4fbc68c93a32462390c8108d8d2012418478b847d0b2a4d7c9b5546fa8be22947e489ed26c94d7e92a93651d263a84097842322614fbe68c93a32462390c8108d691ace3c7c5b8945f0f964fbc7219021255e34649d18b7128be41dc71c87cb1e3e4edc64d8919225a3b6c9b2938713da126462993f4a7df4c1407f93eea55f34649d192311c8640846b48d671afa4abc7a4935f1a324e8c9188d691ad63c3c381877d28de4fd29afd35f1e3e2dc4a2f85ab0f9640ac8be535fa6ca390c810935f26d635f49578f4913da37ac0828d19274640849f18c3d290233bc6728c9b019630e483b945f21f643dc20b897722b537ae8968d19274640846728fb91c7224645c98c54a25b346471191b3186a49029afcd7d1c864abc7a49231204236348048d6d1ace2be4758935f225a38e42bb891919ee44bc78b8e871dda4d9492a84231d26) (q (ReplayFast.packedGroup 6 0x51248bb52319816388c678941527da260c76d8c531d6a52046c68d8919ca3b8468c92311d5a3ee46dd8c611076446c9c182d120de41d49e486b1106e10847fb8f610a9e0d041f191a32576474c4cb917925da38546d685d11666476c9349275230e12941d691aaa7db4fb495b8e331f1a458460593e71b764f5ca018d6300123fdc854946527ea4d8c7219020a6c730e49f38e391daa4d8c9b293b727aa13640828c3d27120a1c78f8b3514ee49dc93693831df6435295bd2b722c2302c9f3927d207a51dc6dd52b79f1a4adc605527da2c2349c6dd927d082a41829f3d4811c460cd4158819f1ca339448d953ed990e36346c493ed191240249f3943b28862c0c54b898d16ce3e1c9cb90211c72318474991569ca349149c9cd1924814d8e7119363185a346492253e7a7da36348049365020a23849f393f527264edc7118d6d1ace3944356885920fa3eac7a3942f1e3e19841218d6304aa495436290fb1e2e13042a8936b19ee046461953939c46347c6938ca527263a3c8108e389ca339447c688e127ce4fd4a339365276e30f47118e631f8a3d3493b9383285e3e2c721905120421f2ca2f8c4d1dba49b477d8657228648c461c8c2d248a4f541438b3514ee4352626d02128be36348048c4d08c64952728c8e127da4f9c9fa94671b1a4d944738105276e39442468fbf1c463cec6438cf11b1233949259411236638e48108ca51f0e50546b9905d04c6459461887cb18524042618cde727aa30c46158fcf166a29dc3bc8e631e9a477c8a18d5921621a5413790f1060601bc2c2945121764f4c89c84e524fd43c69db82551ca212346c68d89235e3cd40b890f11e36453c8928a091e2e503c85550d58826435293bcecf24ed398e6c68d8906f642c48a98dad0606460aa33cf1f0cc2090c6268d62a7eb519c9fa4c4d9b1a40249b28105276e31347118d191b1a40249db8c3d020a49546168c39248a4f542608e62989b31349ea93b7187a49542608c391cc5313671191b3186a4902618d3b704aa30f4a408c31189a312c6288d2b050d398e73182869a5f32948108d2ea7db314c4709481170e500c00490a927da3d44535841523a620a48d18fab27ae4edc61e8d8d19de33ac95793f528be0954a259363191240246a9929511c22e1ca018829082a474c7a88a6b001242a49f6944b1aa64edc9eb92af28be4fd412a8c8926c62f7c8ff8fab1e3a310c918900b2446496418191531e3e090ca158d8d20124edc78c81191c562b648668e671d02264c1e48e3d0be2470c8dc8ea31e6150ae95d942b2256453a94ad1a71872373c9929295020a239c9ea8d75050e011c59a8a77224a3c6c8788d2b1e4225d48a98f1f1cc5354e6778ceb1b8e36fc6a991a6a8974f5c957945f276e23845c39403001242a49f693f504aa3d445358fab20fa408c76a8e231b1a36246938d190ef2488c8a18d59209642c48c18f1f289638ac6448c2d20124b246ae9244a8972824a25911ea55f390c81053b798a64edc721902098a7314c957915b1b5e387c7708fdd27853a0618d8105187a4c0456c8e8121f230944bb82869ac7517c7219020a6d74daca33ce432041357608290cc9c3f387c8ad8c531aba3464a338d5d1a32358c8ad8daf255e314c6868ef51d6a33bc76d89831c92418c5f282251eba468c8d48f8b05a21de47b1938b05ae4af48aa8ddf251a3abc72c84a52029519ea338f63181535766b1915b255e314c6868cef19d633946ae8edb13063924831882f001e472c8ec8e5505a23ab4a1f92d51c29357670f915b2902388c6ae906b1936501ca004c9b9816326c19a9241236541ae7118cf1282a387c6dd4d5d9c4633c4a0a8e1f27263a3c6dd4d639c3e456c6d792af18a6343475a8e231ac6357468f8d27194a46a48108be51c7238bc74789832725387e8ad8daf18a6343475a8cef19d6359470f915b18a641aca3b94029c3f387c4c191b5255e314c6868d272172456c9578c53044a3d4476050b98ef2450a8dad03d18162e1ca0180091052486c6b191a69c3f35948ad8daf255e314c6868eb51c92387c5f28d6323514abe62987af22b5302e6be8c0a9ecf52046778f6719ca4aba629ce2319e24e8c69394151b1a36246b58d6722b636bc6298967236a3b6c85c93a31a4e456c6d78c5312ce46d496593f912ce349c6c68d8907521a2c1e28e4b014e1dac7e18fab092a419c7358a97235d4fe676d93f91b1a32248048c871b124f2c6338f971f0e4084a2f8c4124a942e66dd90b92096002441491af241214fc7ee900ca5973b6c6c68d89048626341c290b125961a54a1691ae988340848ad896726ca108c5b38e9322ae3104668801f21fa359c323827523fa0a2c88f50fda6d63a8423180e121f9455e7948c6f25093e5e6c6935c9cd71a2c1e29124a36b314c8ad8e2319e24e8ca0a948119de3d9c67291b512ce36bc6938d8d1b123b548308b87209620a45ef8f51204639ac8d791ff14d63e5c29f944b229e518c2aa9156a36b36ec957d2af09762bf48da9376a55f4e8c68c94811c4630bc92286d726f1314e6be8c53255e390c81052afa2b64abc9ec8daf1b1a32248049365020a217c7118cf12746349ca0a8c3d290235ac6b393e31872390ca2f9379260a172c1e88dbb2172002420a92091f5649f4858934f1e3e090c9fa92550eca44345268c2128e5) (ReplayFast.packedGroup 6 0x403e47093e8a107165484152919b660224706900f25213e6e75b8f9a992f36cc7758c96a4132edc73a4f9b90523e6c68acd111a2a46aa909d213241209ac41e87311e154a4e0c09292a3c341548f04d87805639d288ac3f11ce945d669293771c595186777853f1b6a3b8c15a8edd176e5184958883722ea44528f0cd1d1a364782761d0551a4a348c8f051d19d86474270bcdf11c2e361c6bd93549b8337246e08cc319964e32646cc8d198e32fc9744ce39c4a46cc74a5127a0aa4c746028f7d185a4174893503fa07e37c29ccd08527324c746718ced26ee396a851cd231a364e8273ace751be13f3e6638fd1198a37f2710d2cd1d2a38847e78cbb9a4a348c7bb4cc5998a32ec6e18d871e6d3f5e5d092cd1fae3a5485153559bfa4d52945d0551d5a3a9c94592ec9faf34946918fd6a5570e146de50099be2321c8048d7b1b0e39d67c393549c7f38fc6f84db99ee63e9a7d9c6d31f654cee60b933a9fe30b147f84e5790fa395a66cc9a513aa3362846c2ad21193cce6338c1b1e654f961eb93e49803318460054459db65112709ce131b7135866b08e7525554d666b09358a57b34546b092bc9b4f369c6848f109e17369c6848f0a9bfb37f43704f879f0e1b8289aced3226950a66319428a8333184a0c4f1d9e3a3d5a6a3c5fb1a8d4eee75693baa77b2dc49de5471872e51c26deceeb1b7936de6db90b725813b467688c14a62b319498a52a78dae4a9a9d7cc1b275d446e630911aa7bb305c9ee5463911e518a6ddcdbb22c13a5674a8df4a73f374c9cf5393a2ba4e4c6175399a7323cea818d0311be337c482ad0551c4636349ae8fd09c47388c6788d8d1b1233949f693a31a4e50548108f8320723d9c7c68dbb24fa302c6b28ed520c2070c004882917be10547a88ff7241647e453590bb27da4e8c8108f831f1a388c67894151ece36ec830800924163fdc4148d652072302c93e8ce51b5a3f7c9308b610e1245aa85dd1af0606161485d930305a2195c384945b24c249fc272912516c2068c75d5303a7da4e8c8108e2319e250547b38dbb20c200249058ff71daa33948dd916a9d773aa49375021a7da4e8c8108ebb1f1a302c981927d260a358c9f693a318a6349c7118cf1282a408460593031b7641845ef92030012485485490231052070c6b29365020a3b6c68c93b71d6a33bc6c18d691e3e090c7d08dbf1b5a4eec7ef9261097e438438483e31faa34f41b98f6f25364dac7f88ef1263d3e866b482431e3e4c146b193ed2746314c6938e2319e250548108c0b260636ec8308bdf24063e8441491a31e8e10540e19365020a34646c68d8924d646bc181945318a60c0c6b48243260a4fb49d18d271c4633c4a0a902118164c0c6dd906117be47fc9018e55001248548118f5103863b6c6a08b3b21c2412c6a88c5f0a520b448229188a8a742eca298edb276e360c6b68d671a72195c7b7936b1d5e33dc89781b11d7a39026b4d30527da4e8c6298d271c4633c4a0a902118164c0c6dd9061001248548548fab1fee408c4148edb1b1a35a46c48d6b1cc649b48708a1b0cae45447d78dad167646ba982d3ed2746388c67894152042302c9818dbb20c200247fb8d749d7740849f68ebb1c864c126bac6611a6540868108b031aea217c9b25021a76e4fb4721902127c64de460d93a31a4e36346c4937510be4d929bad375283a35d40b0873321262a5c85491809aeb4edc9f68e4320424f8c9bc8c1b27464dd4a0e81610e66424c8548d74a8a7514c0378bdf082a3d449019177217545d6384926c9bc73a4c0ed8e00a4c34e8c68c8c531d6a49848d44d75a7da4e8c6ba8dad1dc61ab476d8d271d6a33bc892914f1bc645d49d18d1918a63ad41bd86951f163f1493391a90be61c241f18f7b1c2145d68aa8a1b0682243c8ba897b048a0fcc708917b257a20da6bac6ad0f9234646938c531b1a36246ba91809fbf314c9f693a31a323aac7d58eb51dc636b47ef87f9243535d62c29125229e09d46ba53ed99124fb44c19079276e314ca408e231b1a35f480490511abe347c6938ca51a5e4c949ce9021212a108c7c6945f22ca098c3658f4920a2347c6938d8d20124c945b38ca520424fb476d93b718a6520471188e124023ca45c3898d1c7249546308e931c024a147d18c4f196e3a749208c489e933d249938e3925a24bec71d800910523fdc834947b1e3e090c92a94551f462d0c7455051a7da260c76d8c531b1a36248288ceb1f1a38ca828c8e1240241445818a971bb146268bb91891a7a1e3c882909ca08b500c0048ff71c22286c5ef9203105233bc96892bd2046070c6b28edb1d6a36346c18d891d5e41147658d3d07523bc494e9189235d33ae7118cf1282a36346778d8919d6302c9b28b6724624fd47ac8f2927da260ca408e2318c24c9c88d877927060f4c1689075279210847f08d4f1ea6414444386e29eb349f46dd8f5922e54fd69b28b672462302c9f689831db6314ca408e2327ea318441d9327206a446c6d6938305a225ec83a8ff71f8a265c9dd8e14a06b4fb4a408e231b1a3624630883b264e446c3bc938307a60b4483a93c9106e10846a791af1ea640d29fad3ed1db6314c90086b127ea3634804936520f2358c7118cf1282a260c6dd940325a200249c18ff71c2251ec77d8f1f0486495452e86c509fa466a8bbcd831bde))))) (q (q (q (ReplayFast.packedGroup 6 0x44da7e0cdc11af23b547e08009105210548118ff724da4b646ca8cf52272161499a91aea84b363c644941517f2400c605912327fe42147bb8c6f284a47ec71f8dc122e2334c9ae8f871996330c6368c7318e23c147328ed50e0a3ad460b8e711aca346426981c318c6464c62e8c951f7a3024971946d1d2e4c648cb8fc11d0e00244148bdf082a3d447fb90c32406391c96c8cf5227216148d78d9b0baa3bc47f8925f1cb547ee8448c6723f550966e08e3f1b1e32249c2917119a64d747c38c6d18e650545fc900318163c149ff9085182e448c7bb8e7118c6464c64a8fbd284a37048b88cd326ba3e1c8428ccb1986317460492e328da4c6476a90bb1c7e37046c78f831daa3c0c6658cc318ba30249718e651ce231b46388e97232e3a84743917119a64d747c3908528da4c646fc848d1f7e0024414905921863d1c78f83f11fa232c46948f9f247a42ac1ed84c102323ac469b8bfd1f6942eea0190570baa3d5aa12d0890dae5092a0ad4471f1a34846c7924b282a45746029002997f38fca23923b18e631b47b84cc79b8237ec6638dc11bf6335465f90bb272d331e9719019198e370c7c35261872e1ebc98c93b11fa13f7e7c1862121bd358693e876508c641fa680cfa71a0243026cfc3f106f63f143828fa69ff32a1476d8ff91b3d51b69478e6528d945ee76d8a851d6a3ab468d8ee1132e45ec89087c31ac142ee6e58f8699fb343c7588cfca55338fc954923a983f307c71f4c8d9b7e35ca979cf6725e536fe6df8f349bfb37047e88c8d1bf933c66e08daf19e245428d2cd8f1a3a346c8d251f99b1e30b461a8e20a00324bc80052639b1e34449318d1d2349418677491089817363c71f941522464f74842527d884638fa7b3c9ed1c7d40e618d8e3e9f07041471f4c8996ce38fa804c7b31c7d48de4b68e3ea51f0a4471f4d7190be38fa689cd111a2644827d9c5ab1f654ace77792b29f6734347d94ced8e0a33b277ccd9724c951e676a94791b82363c77c8dc11daa347c41b8ff7001235c49479171235d3be69918bb7157645c4829547988424c8c5db91711b82321c20a8e7528f2401a8b8ccc31996475a947cff700121b948034d718ece35c2766cff7001220dc7748ecd058a396a682cd8f1dba289c7ba926f1a0a469441b4cd9a59e32ea8c8cebf24dd44de63a8c6310be438c89b9191126e464c66c928ea67b39b460b933c9edb27b442f83db1ed94c0668792a4a7c33c3c91993e09eef363c7bb4fd79b1e4c047eb4d039a06341489f4f11a32624dc89b4d3598de31c47224d7b99c2337c6bd80091a6a3c4476291711df246046d892369b17363c76a90591a6b00248034d37831a43ea8ebcdc31b963d5e79a8f309e734c6479c8d791f0d4b0e7718eeb1d6e35dc76e8c09176e3e4441b84211fee3d848d192c31eae475c41a910722121c140418917233a407c2ca81330b8e413469b8d3522f246ac1f183ad180d3d5e1db8f56999333249f44dc99c7e2d9c6b98dfb1bc63cd270bcfd11c2e3cda6dfcdbf1b923cda6c7cd8f26ba362a9c6d38d201137066e090089c9f393c80453f399124fca92ad25520114b8664492e0a72f4e5c80453b1a7624022a3ccc8928f14e7e644939e9e6f322479b5019a0324022798cf31201135ce6448d72a5c74b8c8044dfb991237ea653cc89194d3b36372927a9c3b3b3470e50219d6a45e2804cc89103240229d1c19b197933f657c92a29eef389c70c93ff1eed3fe67fc8cfca7db02249274ce5a1ae481c7fb8ca09b133b7c0b6910699e3223c48991ae9c1338247164d8d8d36441a9edc2c527b5388e6c98f9a9ba7306c166905e9beb31746d7919318d23f42797ce3f16ce3cba60acda31b5639d29c6c0a5035a4e32773ced3029244226decdbd0f3205b47734d079a0e340c8d44ef98bc649e26dbced524b6110c93d5359936a42c2650ccdf19c245c27fdceef0a7e4b0a847cba11a4a348c8474feb9b620974959924d0a7e3faa823c5ed0bee31529a3ce3f16ce4d1a67ecce119be4bb484e85bf19fa469c41b9270a6db343c47f936c9c0f3b5c7568d1b1a3e3b8475a8705150a381c8238ffb194220dc2108ff726b20e1400491ab200e47246ed8db69ff73be47fd52c1897a42c285bcff7001249ea7f5ca091dcd49469288a50a46f0cc495853d38e664f4a7d2cb610b8e36e4858507da0fa450a956cedd25594d0e76c8d709c870fc48584dad9daa36b41f88f911fee3f14004837b24f6243c8a850559d5a4e12778cef114124b0a8ccd055233134a682a8d28a70b41549c25447a0aa511a996d0552659458e82a91629ed341547b453ffa0aa4ffaa41d0552905416682a9058a62f415498b4dd1a0aa37428d8d055236137c66f88e430dc2332c66193431f4a48da6f0d0551bc13a9e82a8ea69e733ce46f85205a0aa481298cd2371be13df682a8f7ca2ff41548bf5053a0aa414a8d6d0552359487682a921ca2db41548b64fbd9f7a37c28d2d055234940c698c9030a00741548015089a0aa4222653cdf1194e3faa7abcdb525853c460e192789cb74af48d55149855a51c29b6cead26da381a9a2ca852689473e6869360a1d73434269839721d620bc5f28225211a473c7aa8f5d1d7e29346ad8f0b0be61fe40b0913919fe4522676c5c71f4d4ba6577924ea58f36d43a892c6a6ab06046d78303217d) (ReplayFast.packedGroup 6 0x363c8d6521d9b82363c90e5173988e45ca8b6cd8f22d94bd67b392f52849407680e91649bcf379ca1251a7988e469a924cd8f2491492e6c7924aa657363c99552ef9b1e4bba6b9cdc11ae54c567b39314a16b3e0c85a5197a32e38fa7cecf9d1c7d464e8c98e3e9bf737046fd5329a6525092705cd7120bd49f693e8e0aa0db3d9c836528799124a1a942cc8925094a0e64492829c8b4024722507fa4fa41fa885d0092215440e9479102a1f73e0c87d50f99f0643e287bcf8321ed43d67c190f4a1db3d9c87650e39ae2438a86fcf8321bd43767c190dc98ab3d9c62a50db9ece436a91bd237047543466b890d0a19f35c486753eb99124b849f554159ece319424189af21b542266438f389ff3363c6e08da31b5646b2813cc471b8236941819184a2df16fc542916e9a030ab49f44fdb9ec23f6c2e38d009cfb40e473e8e7b204d3c064028c96a55726349554fff9ffe38fa8b2d16528494b866e092e112323f42a12cc891b1e38fc6e094251e023fe48448c47282a3ddc5fc9003268e249c7388e9918c2110c94294131e520ab48458d8f282a50947fc8f7707a63b3c9c28d0b2119422e8458d3b055a3ad44938ee11a1644fc7e593609a774e140378d3b25ae35646108d0d1fea37242108ff71f8a3d848e68c07132e003c8a08d81055a249c007914119aa3bfca44930d1c1e4eec3bb92b49dff4d1c6658c8d2632238477f4d81a30a35e46c0903f11c203fc1478eff252e0f14a444dc99c7e37046308e991ce24b5c6108ff5055a4d1c9908fa721ae37246618ccb22e2403a96bc2ad1d6a249c846913f26c23afc7e554259ff2422462394151eee2fe48019347284a353c6d492d70e124d866448dc118024d1c49382ad26c244fc0078f611f4e330c6658cd326ba403e64691151dfe4c627b8ce3f1d3231a47b852d7988e50545fc900321163fe48448f77268e50946a792d6a68f3a249a3908aa84b3fe4a0a8bf920063ddca12900f263242247e78c131dfe3fe462394151eee3e2c2df8ce49f173e2c7fc94151eee249c72b90d7268a10846ce92f89caf509480793191ff2311ca0a8f771cae3e2c49390d719ca52249a28421078a3d4c8e69139252e00f43714eff991238fc6c78dc122363ca477f8e711d32448c7328eb518e2330c665935d22e2465c7e88e87025e4b8c9908edd106e3fdc84692bd22c620d46aa8d0b2356441c421925c9f1750543828f769c1f3b147074c138e0a32246e08d8f11c2249c88d8f29182620bc1128f531f161b8c816851320a636ac7214c13855a4502807d4151eee1c146438c891f9e422488d8ff9282a3ddc8078dfd1b823fe462394151eee249c8448ccb191a33540128cc7264220dc2108f530dc640b46094c8d9b82475c646500f991238fc6e08e711d3231a488d823d135e04bc8eb92e31dba42346108ff5191b32347c34fcf991237046c7941517f2400c84594251eee42247fc8c6118de4a146618ccb19a64d748b88f8726320ab47e78dc11b1e119c79483df124e403c41782251ea647348ea8c072272391c7c586e3007a16146ce8fa920a64a5c4708c1526b1403e23383df124e450480780ff051e3f4409792e31da644d42108f6a9f9f4e1468592d69bfb37f46e58fcea77337046868cd326ba45c47c393b926314b5e767908ca84b3224623941517f2400c7bb90891ff23184600908b268e31bca0953479b1e3a44891934919c9504e6449412a11350545fc90891b1e3fe4a0a8f77259e471c9c24fcf9b823f447e78f351ae53fe67fc941517f2400c9a38d8f282a3ddca1290d71fee265c96b8a851db637449769384a68f42249a3905521154b5e96b8d8f1ff250545fc90031eee509482a908b268e42246e88e0727094b5e6c794151eee2fe4a1292d725a232246c7942525ae50547bb93ff210a318c7fc8c1717f2400c7389347211631bc9438e3f1b1e370479487c31d321e6479390d71f8a0dec2108837150a1c14639935d22e237c48c99163123231747e891510e660d044879134a5a342246e8947927094b5e6c7941527fe42146318ff917f24b5c6c78dc1188e50547bb942521ae3fdc00488371ec22a1476d8eb51aca37449c28ead200e4b448e48ddb1cb54b5e8448c6f19124a0c9438e93198e4c641f4865b25c541566c794151eee509486b8ff7132e2a149a490551979422e6c7908b1a324b5a7fccd8f1b82311ca0a93ff210a2fe47bb942518c63fe48448d651dae3ad486b8a851ba220dc7fb8f6125a24e1400492bd1d5a472480391ab1bb7376c8b891849ff338fc8428c171ce23a642e58ff518e6464c62e8c891b1e37048b8935d1f0e4c6463790d71ff220dc2108fc51be20dec9838f29025e3f4468f8777222a4544181851323b64acc8d64d2792ce347e7218e74a84b35c471f8d8f284a347c693931723624c74690908527ba30147388c17200645847c68dd7192a3d146318c749baf38fc6b88d8f284a347c693931d180a400c8b08f8d262e348484291b127ba375c643939f1f0e373c6e38fbd1a2e38fc6b88d8f1912347c693931d180a400c8b08f8d262e348484291b127ba3c147138e191f1238b46af8c091dba2edc6d5932320623d847a29421266642243af8e911c9d345e9cb8f451a2e4cca63ad33318ea1d7c7884d178ebe4a3c71f8c631a2e399460b8e711d2e4cec881834318ee)) (q (ReplayFast.packedGroup 6 0x379c6178db72742421475a8f031aca4b3c75790ab267a384c3428d8918c63ad476c8d651fee4a04956844324f620a47cd8ca1243a0f6c8278c21219d362600494029b6b20dc7b0904f235236d48c24f9b9b663e6a757ceed1d5e362472d862a9a27344c5138ff7255a500c4148f0122e246b2689c009280544665138eb51db23594699879916f620dc7fb8fe12232265c0048d1317fe341c68488c518ba368c6d98db51e6e36d46d98da316f6337c1e68abd235a46bc2bd81df1b3a368469984211ea63cac3f2929f21393cde41b8d33144e156c1a6903f190e39d479b8dfb1d3a51545d8900d1e323e72967cf7926de4e846948ce3985a338a662cd731b96331479a5071a20e41c47748eeb235e19cc90e53f39986332c9714ca19f5648747de8da51b4645446fe4d239a463c7c6508d250386348c9f98f1f00123fdc86553f3a4f63b6492a50c18b8e054c2f490c0994332847fb90ca9a47348c8cc928f27e64b3a8b9cda32439436e0049402a7e73ca49f98cb11726319486d52cfa59e45cc7a894029a4733646418d231e524fcc6328b9321b632bc79d4d239fc6348c7de8d792499348e9ae8fd11fc6348c6418fbd24f24d746d98d79190e320c26981c31daa1c1493d8009105210548e38ff7276249c479c8cf51ff6516c2c291daa4f332847fb90cb176e4952691cc651726315486d8c5d195e46646418fbd1af23b5469181c319063ef48cc9279105235e46438c83238e520c97190191bf6411c6f34d2399424e8482c908507b6379a692ccc31e754b3e76a81c324f6471c92a4cd999b24b3c9d0524d9daa362a79dd25519961d9c3728f56a2b345646504c99900a3262823cffb208e3ce28accff721ad471e3828ce119be00244148ff7241a469c8e384d3038640b28cccfbf1ef337e4246501f90523b6470e9343203d4ac62a284bb1c4136de6f08829200d34568d28d071a2a469a811d0231f8a36da664c5211991413629090b09f5b3eb48834c01980236ea777cdab07e220dc7fb8fc51ec2468c8d292e906f64544721902716c23bbc82692b09adf351c76e8eeb1b5649dc93793df036a493a6a3cedd1dd636ac883946b1a8e20d43758d6e99333bac6d987510b2a51aa92bccb10e06246492b8c9921d9420e7759082a58736c49614fe39996334c6618c8ca2c345847c68c35185a38828ddcc2d272530be6168c2ea7673b3c01582d1276646ea75fc7f319454fb670693ec9de320dc7e28f611de23afa64ed0f7193a43d29efc69527be407a960ceeb1aee3f149609001906e3fdc41a91ad1ff23bac927919d28c6020c88350fba1f614d487c4c0198024e0a769c7f51dce3b4c3f28ebd200136567948c889b273a842a8927c9c0326bc7005463906e3f147b094631d7f0dec75f517399be45ca75bceb71ea220a46c98e231a0e45ce67091729c4736547115121996231948c94cffa7424212689cd1322da45cc67f8ead224144665bd8d331fc64462766d04f243947ce6b28ecd23e549267bc92489fd7331c80c85d5263132162ea84c3235d50ce98c8cc72866323479b8c85211144fe493913e9f2336ac7c88fc51ec20dec8a890271dde3faa7d9c8ff2601444e7568edf0f32444a7a0c9271e813d9e6328b931ecd3afe81391509e831c146868f411d7e0ab43828fb31d6a2f948279198a493492479d91589c7f32c48764ee59b2e3b926adceb71b66356a970d2e1263238fc6fe501f934e18ac8839109122e407a960cdab06f64b049265399a73234946918e08a7334e6468e8d1b1c11434634290d0a38f458c8654cd999c2337c76a8cd9238e3dac7f091729f373bac7cd4dbd800e097477585fb1b5636f49264ca397261f0462a52e99c1a4ba26b0c4630eca358465190fa9b170fc46d590cb106e3fdc7e28d8b00120dec93d91511be636b48d74d8b835a02948d74bf997421c147d392d924e2435c5fc8fbf1bf212325fcd1231d9e3b747428bf91bce3df43308c2d20ba4b6c9778f8d24aa446c9ae812f1fa13cbe8428f2f259940268119402a52722d49494e3f847a26bc646511b9b76446c9c152a9a5525092678cc4719e14cf699e8e3e9edb3db471f4fd79fae38fa69ad0091a6935ee6238d7a9b8337046c54f679ece4eb29b3cd7126cd322664493069943311c6504dd39ae2374a6facdf51c7d411e7b39046a237322488d4fb59f6a4592761cd8f1d854ef67c193bca517363c94551e19b1e4782a19d4331c7d38866c78e209bc732246f151279b1e449a739ce731c7d40e681c939aa7034e0471f52579ece495a95cd2b91c7d46666e08d8f233134a66238d8f1a514fce6e093f2a6df363c9b752c59f064b127a7cf4f1c7d4a9e9538e3ea247363c89151639b82363c8b15429a2ca35c4a144c01991230027facff51c7d3da66e08d8f1ed1520e6e08d8f290541666e08d8f20b147ce62391f29e6735c479952db99124b6a9fecd7127f93e3e6b88f8ea8e735c4a3953af9ae24eba84fd1651ae2427a966cd8f25995066a0c8e3ea203440471f53d5a7aa38fa6f0cd8f1bc15156a2a8e3ea6bb37049ae4ea79b1e3a9a79bcdc11e6d48166c79204a317462c71f5313a62638fa855d0ab22c938066448e00a51f48eca125181988e37048c051859b82311c8c25183988e37048c151db9b82311c8ed51af9b82311c8d7517f9b82363c8bf51ad9b82) (ReplayFast.packedGroup 6 0x3bec8fc8f8d270631bc6388c731d1239148858c0d193e48da847cfe31f7933fe6178c1d1836423c67f50019bce321c9798fd11b563bac6bc8d771dba3f74800927724da30049ef8a1b1e7246748a888431f594d9e9cc82cd1ba6306c9b392491ffe3882777ceeb1dba3fdc77788351fa2441c92b85951e713b9e8b88e74a0874a3c76e8eb524ee20dc2108ff7208620d477391ad125e3b4c8304ee79bc23bac6d98ee71a2a3b8c8d74cc19b6637849f693a121564cf48424d9f9b3e3302a0ace751fa250548eb4c0b935e302a9f4cc8327d1418683091aea7d34fcc9f491631e3e3b7499092c11dbe337c67093e9264220dc8d38d8d0f3252226c6d3e9124e337c6709321106e469c960928f1fee20d42108f530e0a3b7475a91631e3e45c47f18fbd1dd644246c6925d258601bc7738ded1cb6353437152c3a58646ba76fcde726ba45c48ac8c9120014b069908f61001e337c6708837234e0ab486453e9a7e6458c78f8e5d26463fdc41a8edd185e4fa49478c6f26ba45c47f18fbd1dd6441c9df8de7258245629dfc79926514fa678f9323106e4fa47808fe31f794fa69f48de6a2b32dc47e853e99e3e3f8c7de8b7128c64d747e854639b6620dc775924f1f8a0dec721876128c5458e8b193f319064fa48ac85bf277e16fc2698edf26ba3f8c7de8eeb1b6651ac6f3870521ae4d145db8c091fee3f147838f05106a0dec8838f171be2437c7b38f7927c250927b3c5ed1fa14efe947935d1fc63ef454290d71fee3f144cb88351b7a4efc7e88de7114a3d9a9f4ce5d185e4fa47f18fbd1dd636cc9548de71dba2edc9918c091fee3c1441a910722123c5c48b8fb5031a43e29f4d28f18de4d748b88fe31f7a3b749948bb72646379c96092f31fa145be11e92e2a2c74fcc72e916326423d840078cdf19c220dc8d38fe1055a1c144938ba1239e52248b793e9251e3c5c3cc8f071e1e3f7c6f3516399064c847b0800f1f8a0dec7fb883519be338441b91a7055a2e847388c2f18da43249478c1d22c631847fa8d0126423d840078fc506f6289c9ae904c9a034d749478f61001e3f141bd8edd1a0232447e88243182a408c8005163a51e3b746028f7d20ba448c669935d22e23f8c8cc91631f7a3bac88385951e7242d47e88dab0a42347a6c6cedd144e3632826cd011fa230548264d019ece3c3c68050b58e063d9a9dccc051efa4174891935d27723f4458090b49cfb30046f84c1f982e51ca712d3d5183e3892605c23d23ad4efe76f8799144e4efaa35cdb31dd63b7c3cc880528d54ca676e8eeb251e2e846028f7d100a416441a91071e2e1a6c2ca90ab26524c64605859120ba39f46309412a55320147808837264532ee9538c2d1c4951ae3a8946a99c7338c9b78c45197630b4728539998724e628ccd19925513ed66fc8fb4a24f46648934d299ef234a26c7d1991b1e4cb2a14cf792851427e7bc909ea2cb3de48b28d71283d42ae7bc90aaa51f46649474f7da3323df297ad19925e940767bc901c9bcf46646f35249987a30e47095247a48e4922994cf7926513e3e60f8f8f1c41397692a8e5d1a4634946418d10a04736948a84d119e3e34448118eb51db236dc6b28d771dd64ab468a8ff926ba3f42811cfe31f7934468cc8f1f1a22408c5b88de69a23466478f8d111a262dc46f352ad906e4ab480f50239db235948118d051a1a3e6c9a14e5d9a4a348c92a91991aca3b646db8eb51cba3bb45138abb0486379c76694029ddb3de48cc8e5d191e3b646db8d651dda466476c93db1cba35947578f791cba323c76c8db71e06359488c8d8921564e049678ed91eea1f2c2a790b724dd3abe6f38eaf1a1a3e6c9a18db524f53abe76c8db7274242147578f4f04020b3474390f69d5f3de461c8c3d185e3b646db93a1210a3ad47818d65259e3abc85592b913be4cf49898e1318b231746598e0b1e1e500c00488291f5634548588ee91c2d3bb6947938121563bb48b994029fd7331c7f5931919aa130c9cb4dc39b86372c9cb4ecd9ef2323c00488291d9a48746ac8cc51a2a3f4477692b9215545ce75a800922e620a287bd0f71e2e441c80480069b133ad4776869b220e20d431591739fee345495691729cbb466472e8eb51db235946c48d0d18422aec5db8ecd200d30866868ed91aca3e6c9a18db524f536266c48bb71fc63ef26c4d199187230f46898de7185e3b646db93a1210a3ad49b78d6527b636246108e131bfa46647bc8de7059a3ad47fb920b24de3aa475790ab15b225dc86e4dfd8012500a72ed28f1cba289c5db82431bfa379a72ecc2f1db236dc9b78d112046500c8cc8c39187a379c947800910522f7c7fb8e5d255a511467192a91c2632846fc8d791dd641c48848f17122e43ec2dd8fb499434bcc6504dfd9f7a4bcc6fe50239a223b6475a8db71aca1f2c811926f106e3fdc004934323063f8c7de51839af23bac8c18db11a2934468cc8c39187a3b649ed928f1d6a30bc6db936f274235948428d111db24f6c6b29023000e500c75a800910523fdc755904f255a34cc90e90711dd61a6c9318e5a9a23379c6108dd31c253b360048ecd105134166868eb51db21f2c9378d051a2247ca6daceb5088617cc6da92809f373ad400488291f363fdc82792ad243930867bc933d27aa307c8558eaf1c4936268cc8f79187230f476c93db1a26))) (q (q (ReplayFast.packedGroup 6 0x4d2478b907e9acb458482e8d651f1e3ca46618ccb26ba4e3498a8fd09acb30bc6028f7d22c2417472e8c6f18e2330c665935d1fc647e47de8f8d1d1a4e0c6b28f291eae4e3498c8fd119463afc2f690a31a1a379a7c7ce5d18de31c47f191f91d1a3ef47c68d652705318e6e98c631f1e4922746ce8d007613f47224d0da51e1d440158db31af23b542d58d0d0f9649bc41b8f5d2346321496393ed251a20f2881ce65220535966b28ed51c3a388c9ed50399b5620dc7b092e9215640e481f8b03152e4612a3dc3f11b562e848908de727aa4c2476d8a8528f63e447e2903f06f613643b29151258a1ccc80e512187e236ac5d0870519da3e9441b903f25d240e48554c6d98da31cc89050ed996231944528b3121d94c566589314a2232e8472e8f27251e4444794926122223ca49478e5d1e4e4d748b88fe31f7a3b5486d8cd90e0a45bc6c58ff71bce3f4496c93b119e633d481f93a10e0a436c7fb92d919e6432c76a8db31aca2e8499e90ab0c8e500c6238eb6a74342149d08dd103861304a2d93bd248949868938d8f26ba45c47f184d31d6a1c147de8db324c24a3c6d9917126ba334c6168ba11b0e1d449d98ced106e4fb492790ab1d0e4402930cde724c24a3c6d98f29267a307c855901d01123834928928f267a42ac0448c1f203a305c6d98f29276240fca14864702c2453c3568859092a48349098ffb1a9e41cc8ed52519fa20fc492893e4a4c342141568d0d1efe49847e890bd2762003c81f8f6121d6365c7d35111a51e39746178c051efa44446398c6d1986332c669935d22e23f8c7de91cf1cba4e347e88ca31eae40fc2f68ce11bcd473e82e91271b1e473c9478ba11ce2305c63191932182379c6b08f6d207e329c7e88b031e69473e84282ad239e3d046868f7f2246379c7e88e970982328c93e8d930bda3a1c85590c9211a40fc044864723a143069478db31b0e1d4467688371f8a3d84963924f0a22461476290c122ce40747e880bf19453d5e2ea84c31ead35864d28d609edb2cc47b651039d2e440a670c70519c2337c95088370842469c7a981c309a640b4a415111a51e2e8472e8c2f180a3df46168c3519a64d748b88fe31f7a44446cf8d651cba3b5486d8705249a500c7fb926d1fa2105475b92d91946070c2698cf50bda24b49f491389b3f45bc6f351119b7641746c78f8d22224a3c3a88d9ea223379c2319111251e36cc99e8ebd21563db434a8fd1222a4fb2888d085239e3434888908d09823b3c83fd07f09fa491a75ed28f183e40747b693e51fa1374661a8c2d2742374472853b39cba3a5c7468e85251e36cc6178c051efa1d448b7905d224e491c984905907a64ecc1738ebd1da1311e0e18c471f81367e7a085c71b0e42146cf8ced1fa23f146518511017e430480e53e9a07e49160b0901ca2df3b5482c90daa20713048814cc98da63322700ce0122dd397672e924527d24fcc6178c051efa458482e8c611e523b7488d8c611e5231bc6618ccb26ba423c943511ba14631bc8fc92851f1a3a4488d8ce305a241d44c18ff71ec23f844cb800f1a0549169f4924527d24a3c90492c127e5482690493f2a48b4fcc5d08c1d1ce231b4639935d188a3f446588c65232531166658cc318893dc66398cc319964d747b88fd1188b223c4898f56a41348245db935d190e45c473a52099e523974636920918c22e847388ce119be4c8c41b91a7185a31bc6399287250a3a446228f8d22364d249229085182e409c8c94c45985a31149959111210a52242e58df0a4132e847388d8f18e6334c9ae9171210a318c60b91932412409e8b8935d251e3ca499188371f8a3d841bd90271fc64a3c6568fbd1e02379c5b88f6ca04f3f44447902719e1423e2e5903f056a0d147ab53e9a7d2423c77393f326ba45d2773d35d211e39749f493f3185e30147be916120ba47e47c68c8722e248246398c6f22e2321c76e928f1a1a31847739043191e3bac600938321123a2401d83971a6a3c9464f9109246e20d4779907c9a07340c973916ca2eb30bc6028f7d1cba458482e91751e3e289c5db82431bce321c73a8fd1114a302c6348e3ea2eb30bc6028f7d1cba458482e91f91f1a45c48ba8eef106e32448d64def9bde453a77dcc691dba49dc940926f27063bec3e58e891a6a379c64f906c9ddf3f746438c61191e3bbc8005175a2e2321c76e926f1cea1f2c6479000a07f4224647903ea11f49549f4908ea14730bc84293a1214645d2847ce5d211e3e1c5db8c8722e24d7473a4f87a6ba33fc6178c051efa458482e8c6118da3e1c6398e729f0f321c8b88f871f7a30bc6028f7d22c241749b391f91f1a321c7758d77185e30147be916120ba318476e8fdd1dde49dc6b78c011fa23ce48838d71288e37e42468fbf2476306c6168c35272630f461c8c63039632fc82f8e711c25441e2ca9085220e4e847618006a6cf379c9b390011f19423e641935d211e2edc64391711ce9423e8478c2f180a3df472e916120ba318476e910b251e36cc7758d771dba325c64c875128d64ecc9ef908927d6338a885cde72216379c775928f1dba39746178cc1167a20dc315927724de441c754816d1cfa42ac7c6933d2731442e924910b251e36cc7758edd106e3fdca318de1249e20d47e893a11e0a441c88490851e2e245c1ed8fb50b7643d2885d27724da) (ReplayFast.packedGroup 6 0x44847de8f29265249528d9d1b3210a3ccc9d7901d059245c4382935d18da40fc88a8c150e66459485f837b0d2a09bc7e2919f1eaa3e9c6d38cf922994efe7b893be9f4b322ca0992851f4a40fa953cd191d3230146458ba1251e4a9c7f1935d18e631bc8b88c871a1e31849b78e711bea3014645935d18de45c4643928f1a1e3a4494294131e5240fc47f8eb119163a64602928f11fe31c45d08e711d2239948cb8e871fc6332c6618d0f1d4a3a847de92e31b6630245db8edd2106518478293231bce3cc47fb89111e6a1ab441a8c9d22123c3c6f74eb1a1563ac462b8cfd254a1a547fe9213180a3ac44218c9125e24872909d255025e349c7e84df5a366421460b91931bea484c6028c8b1d323b845d08c731ce24d7460b8df518c2464c7f187051d6a45c46438d0f1cda4cf48c58de71e0a32542e38d87213e3ef45fc8fdb106e45e492785f31f31484e8558c5719fa2be434a92131e0a02248c58fbd1cf632b494294131fa23ca481f8d279b5e349a953cd191886322c9b792a723664bbc9fe9084a54f322c62192a71e5d3a6674c8c8a9e073c0c645cc8b1efa45847f58de719163df46438dbb190e3fac6f3917126ba320c73a4dbb9b7641746c78f8d186a4d748b88e752522310c6028ba127aa18848919207150a3ec47eb90851fee42ac1668e0d193a3c5c8bd5291980a321c8b8935d1cea363c5d0928f1a1e4a449ae8c8b1efa41746c78705229240fc9478f2316e24ec468c8c051dc2321c8b8935d1cea36cc6878eb51b1e2e849b7915d176e4c8c60488371ec202248d4800f21560f8c99e9085240e0ab49dc91470d8a1fbc80e52919fa244547b49085182e4cf4a3990ab203a2be41eb9290a2c3458482e8d1b1a3a301476a91a5106e48148b691e11d4e324464390211ab64a3c71b925b24da379c979935d1fa245c488a4e379daa00242218e36a043301476a8ea7001217cc71b4d5b980a3b846878d5b2042368c8bf51499a323014947936d2246452469453b197264ec2641cc051906118c76a94791af249347e88c6525ea4bcc5c98d0f1b664ec481f88ff1af6432c77c8d971052484ca0190570baa46026bdcd79106e3fdc6428d7a9907301476a94791906331c6e18fbd1b163f448ac8c6525ea4bcc5c98d0f1b664ec481f8dfb11fe3fdc9098d9721954ec62f693b118a93fae6218c05190e4d748b88e751fd631bc6388e8d186a2e846458f7d248e4d748b8904ea48f36ec82e8d8f1f1a491c6c38ecf2252416441b89972542305497490ab1d42440474b92ef1d5a4e8a950d17126ba332c5d08e711fa24a846028c871b0e39d4793928f1e821d44963908524ca430478c88ff144650ca950cc1d18d9413e648904f254220dc8d6924d1fa24c547948dc0a09f3b8460292a1106e3ad49478d0f209e46b46d991a90be6520a7f5cc871fd63c049ae917127e639d46228cc89e033c046438feb18de4d748b88fe327e6311473a8d1926de45747ee93bf88a23b746c593bf1a8d3fae5d08f01183a39c4636d35d18da3f426fdcdc31bf640fc7f58d7a9e03321c947935d22e24fcc73a88051e0220dc9914d199a323012621cc431809346e68d8c049dc33b846024d1d9a3a30126d4ceb51b52369485f837b1f8a46448f152938cc22aac6dc9292980b320c6028f7f185e39746f193591e5204bc2ab80251b7e475c7e8903f11c231bc6388fe323f23ef47c68e8d1b564e0c7218f7324ee321c88a535998c239746378c889eff2e847388c611d3230bc7bf8c1d1fea39746f18fdd26b23ca40978557004a44846df91d7191a3f4481f8fbd222a3e446d591f71de23b1489d4f7f9cba378c9479359025e00946df91d71fa23dfc6438e74a6b3318472e8c6f191130be72e8de318c230bc9ac8de71f02428c8888f29025e155c0128dbf23ae3f4481f922519fe318c6e98f8d2492321c60f911518de31c48b2901d1d1a4f4c9c152259cba31847c090a3222204bc6f180251b7e3f442ab903f23ae3ca4749928f244a4b6c7c68c87222a31bc638927719754b6e96d8e2125623064a0c4f819cba31847c08e5d26b2379c6b28e25025e43b2712cba11ce2318474c8cff1fea378c7948557004a36fc8eb8c8d1fa240fc7de91151f223b3c76d8e2524963e346378c7119753e066378c8899773a349c14d6597424d6472e8de3251e35946308e5d025e31bc6444d659aca3ca42ab80251b7e475c7e8903f244a435c65d924b1f1a31bc6388cd31d1a445493b93829977379c72e8cbb210a3e048d98afd220548964b38daf106e3f141bd8e43244a45546cc91ac9acb318472e8c6f19114d6672e8de318c23a4c9ac8e5d1bc6318474c8ba11ce2359460e8ff5224235ca9acd0a322223ca40978557004a36fc7e8903f16c2321c6468c6f1f7a4a0c6d593590dae0dec6718fc51ae9444672e8c6f19114486794812f004a36fc6468fd122423ef26b2ce5d1bc64a3c3828d73025e155c0128dbf1fa240fc6d786611f4b3ca47d24d7398c239746378c88999336ac4da8cc8980b320c6024dbf9b7e35ca602ce5d185e30147be8d651cba30bc6028f7d174239c48888c1d224e2e848888c1d1ce24d748b88fe31f7a31b49268fd0a24f41748938c2d26ba3f8c6368fbd1fa251ec794930926ba2e847388c1d18da3f441f891711cba40e467653099bce4f5423193092912)) (q (ReplayFast.packedGroup 4 0x334c8b891bb26ee34cc6f38d0f180a469441b8cd322e234cc6f38d1d1a36322c6028c1b1d5a469434a92051e6640fc7d98c8b18ce4bd4a398fd1203a445460a91652465343e9478d0f2492361c81f89a50b9643426c3cc051d5a3eca699cd871a654a9e64592a7174239c46308f03183a3f7468c8c6d1d32322c7f18ba1183a31cc7398fbd22e24d746378e711fea435c88a8ff71f8a20d47498c8b1db631bc9558f911b2a4fca749d03f28263a4c9f98f711b793806645812f1c01346668c8e9919163c0c7ee8ba1183a31849b7915d1ce231bc639935d22e23f8c6368e7323263ef462e89b50e0a3e9474993bf27e53c0e6218f03180a4a9c7568ba1251e30d4637935d210a322c6028cd318de4a3c63092a703361c1486b936d1b5e3fdc97089971912444c9f950859bce343c84292cd1f1a1c1486b8a8526da3fdc81f8997197a3002687cc051916343c6308ead182e4cf48558af921c640fc13a942926024a8c78e8e551e524a2c7429284a1c7322c4d285cb21c54b869708c8a9b5f30146878daf252619840c08fa71b5220dc2108fc522fe0dec963935523b54a9e68c8e99191631845d08e71254e30747fa8fdd26de46cc68c8e9919163c0c6308ba11ce24a9c60e8ff51fba4dbc8ae8e91233239948c5842d22e231bc6658fe3250a) (q (ReplayFast.packedGroup 3 0x2e847388d0b251e3074636911523ee3d84007913e9d4f3a9c8d291e117ca20dc34a825d10460bc476d8ce31d2230d46378cd326ba45c47108f8d1986322c6028e911a1631847ee9413250a40fc7948cfd072e349c8a18e2f26223f4432b87cb1e1638049408ee51c51330e645917126ba334c6618c6f251e3184a099285207e3ca46588c051a16445447091530682450a658cfd11c0232c477d8f1f176e505276dcc05234a20dc75389970e263b6c83a898305a24bf2953d2a7240a301468e8c431a36322c7168e95186a31bc8dd8e5126ee3a4463386d7250548169ae8d1d180a346c64591a5106e48147168c3518de) (ReplayFast.packedGroup 1 0xc8b180a310c9538ea7254e30146458d0b0e0a0ab46378cd326ba45c473894711ed23f449708c69250a3a148464e71980a45c49ae8cd3055a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x182010000000000000080000000000800800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x182010000000000000080000000000800800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
  exact peel_all [8,34,47,59,103,160,169,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b80,b84,b87,b88]) rfl
