import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 466194883345)) (leaf 101716972740661)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 61027123585067)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 154) (leaf 136905775440055)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 127008828317795) (leaf 643)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 125906229502117)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4374801) (leaf 136904835915945)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 127004935774343)) (leaf 106114751766673)) (.fork (.fork (leaf 99509359501333) (leaf 85218258296859)) (leaf 102814740209691))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 132506252353743)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 44964896879) (leaf 114912724066501)) (leaf 4210991))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 127008962797667)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 633)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 140204578791547)) (leaf 4309361)) (.fork (.fork (leaf 141302345474209) (leaf 134705544192197)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4456857) (leaf 139105067032699)) (leaf 822024830477183337389646970892)) (.fork (leaf 16516663028424859803) (leaf 138004481728683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 97318524526737)) (leaf 58384761)) (.fork (.fork (leaf 40132468775) (leaf 4243741)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 42951385169)) (leaf 58384717)) (.fork (.fork (leaf 55269957) (leaf 464584073995)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 472235418401)) (leaf 58384647)) (.fork (.fork (leaf 4571573) (leaf 46734412161093)) (leaf 4325655))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4473305)) (leaf 4276521)) (.fork (.fork (leaf 70927023825015) (leaf 138003542139035)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53188935)) (leaf 4440461)) (.fork (.fork (leaf 53565813) (leaf 4292973)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53332555735117)) (leaf 53331750412361)) (.fork (.fork (leaf 127007083520135) (leaf 1129071441495734758279226654792)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4342021)) (leaf 99517413531813)) (.fork (.fork (leaf 4587981) (leaf 1010224360840251973481320742936)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 43756789853) (leaf 131403384938543)) (leaf 58383297)) (.fork (leaf 70926621089897) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 14 7 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 139105066262651)) (leaf 48856629288)) (.fork (.fork (leaf 4571585) (leaf 438945358537)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 693292364427837482149534138376)) (leaf 132507192058031)) (.fork (.fork (leaf 140204578660475) (leaf 57629541)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473271)) (leaf 132507057627309)) (.fork (.fork (leaf 4292909) (leaf 123708011454617)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 58384681) (leaf 55974555)) (leaf 4292939)) (.fork (.fork (leaf 29138736029701) (leaf 4587999)) (leaf 4374825))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4440549)) (leaf 16079778123998781467)) (.fork (.fork (leaf 4440533) (leaf 53221707)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4391293)) (leaf 56171187)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 57432909)) (leaf 54172095)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 30239992635415)) (leaf 16516627844052246619)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 88521357615247)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 40266702889)) (leaf 673482905652376172523805573128)) (.fork (leaf 4473335) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 102814874558491)) (leaf 4506001)) (.fork (.fork (leaf 66526426882073) (leaf 4538849)) (leaf 599))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 4407683)) (leaf 55253571)) (.fork (.fork (leaf 57105189) (leaf 130304812884013)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 114909770817673)) (leaf 24740152582149)) (.fork (.fork (leaf 4210971) (leaf 138005018534011)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 133605898084451)) (leaf 51944013910)) (.fork (.fork (leaf 4227405) (leaf 4407779)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 16512123694669062235)) (leaf 635)) (.fork (.fork (leaf 107211712913411) (leaf 1242968575382764907675556167798)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4424193) (leaf 673482904471784551806394269704)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 439213826761) (leaf 54499815)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 460154348287)) (leaf 4456887)) (.fork (.fork (leaf 4530727) (leaf 58039191)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 45099130993)) (leaf 55958169)) (.fork (leaf 53959077) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1193447346517305449837751713954)) (leaf 59928820162629)) (.fork (.fork (leaf 139105067229307) (leaf 55630449)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 4391291) (leaf 4465183)) (leaf 99509627953173)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4440525)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1124119076801887445271303995462)) (leaf 123709622493385)) (.fork (.fork (leaf 123709085573265) (leaf 30239724216359)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 54696447) (leaf 85214097530899)) (leaf 136904298930377)) (.fork (.fork (leaf 4456905) (leaf 106115288703129)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4243757)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 44535523156041) (leaf 42334217674757)) (leaf 15935627749403353115))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 137997233135739)) (leaf 105015105675311)) (.fork (.fork (leaf 45636067449) (leaf 112713163448397)) (leaf 138001260044443)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 128108474425541)) (leaf 66526426767385)) (.fork (.fork (leaf 100617059377319) (leaf 53025075)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 65427989127267)) (leaf 4342043)) (.fork (leaf 1188499817268455153417153937504) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 89619526868995)) (leaf 95111849844781)) (.fork (.fork (leaf 4407791) (leaf 87421577420827)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 123708011454623)) (leaf 70926889607285)) (.fork (.fork (leaf 53330676293663) (leaf 88520417976457)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4505987)) (leaf 4210967)) (.fork (.fork (leaf 53330676293661) (leaf 1247920940039705221737177874552)) (leaf 4522389))) (.fork (.fork (.fork (leaf 435992208065) (leaf 51132727140421)) (leaf 130304007577645)) (.fork (.fork (leaf 4489693) (leaf 56924943)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 57252663)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 132503030849709) (leaf 461630923525)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4374811)) (leaf 61026049810447)) (.fork (.fork (leaf 25840603750407) (leaf 56515293)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 70926084087873)) (leaf 54494462076)) (.fork (.fork (leaf 57662313) (leaf 141302345474265)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 67627415068771)) (leaf 70927023743073)) (.fork (leaf 458543538941) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 70925010083873)) (leaf 55073325)) (.fork (.fork (leaf 4506083) (leaf 97318390276241)) (leaf 4456953))) (.fork (.fork (.fork (leaf 601) (leaf 1005271996146404661023355322390)) (leaf 114909770817677)) (.fork (.fork (leaf 61029808365639) (leaf 4465183)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 29140078338053)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 47834058006599) (leaf 4407755)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 51809779796) (leaf 441898509007)) (leaf 46843117578)) (.fork (.fork (leaf 123709085556881) (leaf 1030033818471898054197563752480)) (leaf 72022508003331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 69825364353055)) (leaf 101716973658265)) (.fork (.fork (leaf 53332690051161) (leaf 141303419347177)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42280214599)) (leaf 123710025179297)) (.fork (.fork (leaf 58022805) (leaf 99517815234611)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53328528793617)) (leaf 5014110)) (.fork (.fork (leaf 647) (leaf 86322064891931)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4374809) (leaf 911196409186092210183895384112)) (leaf 114912858317001)) (.fork (leaf 53332287348809) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 792339658304644129070137147424)) (leaf 4276533)) (.fork (.fork (leaf 15940131898786537499) (leaf 141303956299993)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 102814740275227)) (leaf 139103322218701)) (.fork (.fork (leaf 35737416622125) (leaf 4473285)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4211027)) (leaf 4571527)) (.fork (.fork (leaf 461496689413) (leaf 48934106112023)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4473337)) (leaf 4210999)) (.fork (.fork (leaf 123709622509721) (leaf 841863304062557166928214392852)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 5014111)) (leaf 437603017411)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 70927023808609)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4292893) (leaf 123709085573325)) (leaf 439079592649)) (.fork (.fork (leaf 57613155) (leaf 127005338427527)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 96216999387271)) (leaf 53778831)) (.fork (.fork (leaf 99515801968661) (leaf 118211393151111)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4489633)) (leaf 53942691)) (.fork (leaf 473577759523) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243813)) (leaf 4210975)) (.fork (.fork (leaf 122) (leaf 53286355050)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 475188568873)) (leaf 57645927)) (.fork (.fork (leaf 54909465) (leaf 4456841)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 96210421866511)) (leaf 106114751783085)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4571575)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4563499) (leaf 48934106603545)) (leaf 4456961)) (.fork (.fork (leaf 4432411) (leaf 101715631349911)) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 58384657)) (leaf 48934106505241)) (.fork (.fork (leaf 141302345490653) (leaf 4555237)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4309289)) (leaf 57088803)) (.fork (.fork (leaf 56187573) (leaf 110512261243017)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 65428391780451)) (leaf 132507192074449)) (.fork (.fork (leaf 4489679) (leaf 5021876)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 688339999733990172990103502854)) (leaf 141304224555201)) (.fork (leaf 4538777) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4276531)) (leaf 4555177)) (.fork (.fork (leaf 109411004637315) (leaf 4211019)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1138976170883411369896697168012)) (leaf 140204578857083)) (.fork (.fork (leaf 53332689936415) (leaf 47380054034)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 38521659407)) (leaf 138004481663099)) (.fork (.fork (leaf 92918464454791) (leaf 990414902064898750246649167888)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 708149458509379421723259224078)) (leaf 58384685)) (.fork (.fork (leaf 95117218521101) (leaf 4292895)) (leaf 4522461))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4334095)) (leaf 141302345244833)) (.fork (.fork (leaf 88521357598865) (leaf 53332287299657)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4489647)) (leaf 107211175518211)) (.fork (.fork (leaf 53823291506) (leaf 132507057823917)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 48933972287513)) (leaf 4227353)) (.fork (.fork (leaf 136905641205941) (leaf 4366867)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1163730740281207899548793618518)) (leaf 66526426882133)) (.fork (leaf 132506789388457) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4456873)) (leaf 133605897822307)) (.fork (.fork (leaf 49796268086) (leaf 4489713)) (leaf 55056939))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 66527500738633)) (leaf 46732801122309)) (.fork (.fork (leaf 70926889607261) (leaf 4588033)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1183547452611514839356069363806)) (leaf 4309265)) (.fork (.fork (leaf 4243837) (leaf 99509359386645)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4374829) (leaf 43891023967)) (leaf 120407194820635)) (.fork (.fork (leaf 129207986053219) (leaf 53975463)) (leaf 137997098901611))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 24740957921293)) (leaf 136905372803273)) (.fork (.fork (leaf 55614063) (leaf 130306155323469)) (leaf 671))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4358503)) (leaf 4260193)) (.fork (.fork (leaf 136905775308983) (leaf 4276569)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4407687)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 457201197817) (leaf 141304358904033)) (leaf 5218911))) (.fork (.fork (.fork (leaf 476933612333) (leaf 52642485)) (leaf 1188499817268446144018875940960)) (.fork (leaf 58399683) (leaf 4522487))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4342033)) (leaf 4325725)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4227369)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 460020114175) (leaf 16476112489837125755)) (leaf 53332690001951)) (.fork (.fork (leaf 131403384741935) (leaf 1158785629363652716749034913876)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 132506252353681)) (leaf 615)) (.fork (.fork (leaf 4473321) (leaf 4587987)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4407727) (leaf 451026428647)) (leaf 131407277777123)) (.fork (.fork (leaf 4506031) (leaf 55089711)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 56335047)) (leaf 123710025162959)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58219437)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1188499817268455151218130681952)) (leaf 35737953542169)) (.fork (.fork (leaf 69827109511271) (leaf 123709085573321)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 679)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 140203907735727) (leaf 4211031)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 1143928535577249675704961974350)) (leaf 653)) (.fork (leaf 4211023) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 451160662759)) (leaf 30238247673863)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66524279136309)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 122610110881991)) (leaf 52229017165851)) (.fork (.fork (leaf 58384725) (leaf 138005287166179)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 54628696190)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 72022507954179) (leaf 69826975031351)) (leaf 54680061))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506789388489)) (leaf 4325661)) (.fork (.fork (leaf 120406926319643) (leaf 657)) (leaf 114909770817679))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 886434585716887172541300916262)) (leaf 85214231748619)) (.fork (.fork (leaf 4424097) (leaf 767577834835439091427274276902)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 4538837) (leaf 95118829920301)) (leaf 67627146567723)) (.fork (.fork (leaf 113809185431687) (leaf 4292941)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 134702322327605)) (leaf 35737416605737)) (.fork (.fork (leaf 96214716899367) (leaf 4260209)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4587983) (leaf 85222151577731)) (leaf 138004616012003)) (.fork (leaf 931005867408065628105368862776) (leaf 131405532487823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 62129856700463)) (leaf 55530505150469)) (.fork (.fork (leaf 57056031) (leaf 127008827564131)) (leaf 4571537))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 68725987057749)) (leaf 57731273482279)) (.fork (.fork (leaf 112707257344069) (leaf 137997098901595)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1134023806189564056888371396682)) (leaf 4309317)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 58384737)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 1109252612881106658073752371264)) (leaf 121510330736837)) (.fork (.fork (leaf 437334549187) (leaf 4489665)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4587991)) (leaf 52883652708)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 445120127705)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 138004750229731)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 31339638497305) (leaf 1105924)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 62129722662957)) (leaf 4407703)) (.fork (.fork (leaf 575) (leaf 53331750412305)) (leaf 55827081))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 136904835670185)) (leaf 136905372803301)) (.fork (leaf 655) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 64328208916533)) (leaf 4497955)) (.fork (.fork (leaf 55220799) (leaf 119311307448473)) (leaf 58384743))) (.fork (.fork (.fork (leaf 52828443) (leaf 43433863553039)) (leaf 132505178546321)) (.fork (.fork (leaf 134706081079523) (leaf 4506057)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 66528440148023)) (leaf 54532587)) (.fork (.fork (leaf 453979579121) (leaf 56875785)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 4588005) (leaf 39058595863)) (leaf 4588001)) (.fork (.fork (leaf 130303739076653) (leaf 4243805)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1178595087880760525202285363292)) (leaf 665)) (.fork (.fork (leaf 31339772813353) (leaf 4292891)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 92919001391241)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 96214716899371) (leaf 89619258433539)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 112706183602245)) (leaf 53331750395977)) (.fork (.fork (leaf 53795217) (leaf 812149115899509319876720754696)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 57072417)) (leaf 62128917192777)) (.fork (leaf 70927023611969) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 54548973)) (leaf 91818818592899)) (.fork (.fork (leaf 136901614280873) (leaf 72019286745091)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 54139323) (leaf 29139004497941)) (leaf 52822711)) (.fork (.fork (leaf 68727060930605) (leaf 135805726941411)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58384719)) (leaf 35736342732817)) (.fork (.fork (leaf 106115691372719) (leaf 65427854876743)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4309357) (leaf 58384753)) (leaf 436126442177)) (.fork (.fork (leaf 18143888236565) (leaf 4473257)) (leaf 16512158879041675419))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 62127843418185)) (leaf 68727329169461)) (.fork (.fork (leaf 120407060602907) (leaf 15971647750865510403)) (leaf 4227357))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 53331750363153)) (leaf 4530727)) (.fork (.fork (leaf 53332555767837) (leaf 53332287348761)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1143923699357457876775989264462)) (leaf 4506061)) (.fork (.fork (leaf 48051224604) (leaf 119311441272983)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 76424849481731)) (leaf 134705544077493)) (.fork (leaf 861672762837928402911926845516) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4456897)) (leaf 83022322917507)) (.fork (.fork (leaf 58384741) (leaf 4522453)) (leaf 4596271))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4571553)) (leaf 138005018599603)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 66524279119897)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 476665144109)) (leaf 57449295)) (.fork (.fork (leaf 7194383321030331514884) (leaf 44535522664463)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4227393) (leaf 478275953455)) (leaf 53332555767885)) (.fork (.fork (leaf 136904298930329) (leaf 136904835899561)) (leaf 56711925))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136905775554793)) (leaf 105015105871919)) (.fork (.fork (leaf 35738356211743) (leaf 43435608825863)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4522401) (leaf 54712833)) (leaf 4522397)) (.fork (.fork (leaf 119309428072601) (leaf 4538845)) (leaf 15935667331822084195)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 124808731320451)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 113811198697607) (leaf 4440501)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 56367819) (leaf 4358523)) (leaf 851768033450251791294591041608)) (.fork (leaf 138004481728715) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1267728283084220669928156954752)) (leaf 130)) (.fork (.fork (leaf 138003407790235) (leaf 61029808201775)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4506095) (leaf 66524816023605)) (leaf 98)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 29139004465157)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 51132995575837)) (leaf 72019286728707)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 133606435217507)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 42145980485) (leaf 78624276406403)) (leaf 114912724066449)) (.fork (.fork (leaf 52212482138) (leaf 109410601984131)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 53328528777233)) (leaf 56628003266567)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 16084304263614980227)) (leaf 4473301))) (.fork (.fork (.fork (leaf 53598585) (leaf 648721082183211673325238550535)) (leaf 58006419)) (.fork (.fork (leaf 66527500738601) (leaf 62129856897071)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 131404458745903)) (leaf 58186665)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 106115557138605)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4407775) (leaf 66526963769429)) (leaf 4399639)) (.fork (leaf 16079734143533146123) (leaf 88520954929289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4522489)) (leaf 46734143692805)) (.fork (.fork (leaf 4391269) (leaf 1138976170440675999679115264076)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 118210990497927)) (leaf 464718308107)) (.fork (.fork (leaf 95115071037453) (leaf 53332555702301)) (leaf 54431396159491)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 43354087511)) (leaf 56531679)) (.fork (.fork (leaf 134704738771141) (leaf 577)) (leaf 4301323))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 101717107974297)) (leaf 4440557)) (.fork (.fork (leaf 4325697) (leaf 980510172086854270676569718796)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 55417431)) (leaf 48933703852101)) (.fork (.fork (leaf 66527500754985) (leaf 53328528744465)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 48930482233367)) (leaf 138001394393243)) (.fork (.fork (leaf 44535523123217) (leaf 4571567)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 123709890863261)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4473239) (leaf 53332287234073)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 109411541508227)) (leaf 140200686117039)) (.fork (leaf 100617059360903) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 463107498759)) (leaf 101716973494325)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 79724190736521)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 4342045)) (leaf 134702322458677)) (.fork (.fork (leaf 4374789) (leaf 141304224768237)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 54893079)) (leaf 4522421)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 97318389293101)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 57285435) (leaf 990405230067978467210733617168)) (leaf 47833655336967)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4456849)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1010224359954776731096469012504)) (leaf 35737953558581)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 127005338443943)) (leaf 4456945))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 124801482776643)) (leaf 639)) (.fork (.fork (leaf 123709890896077) (leaf 732911281978543932467369508872)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 138001528610971)) (leaf 645)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4268551)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 35738356146207)) (leaf 101717107974313)) (.fork (leaf 131405532717255) (leaf 131406606491851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4424081)) (leaf 56908557)) (.fork (.fork (leaf 95111044505613) (leaf 43431850270727)) (leaf 56892171))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 96210421899279)) (leaf 4497955)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 69827109511223)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66527500509225)) (leaf 80823433846787)) (.fork (.fork (leaf 58384665) (leaf 131405666967751)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4260137) (leaf 16084238292916330507)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 16228415060087103611) (leaf 871577492225609516479219892256)) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4260119)) (leaf 70926889525345)) (.fork (.fork (leaf 4588021) (leaf 625)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 72019286777859)) (leaf 123710025179351)) (.fork (.fork (leaf 69823216672815) (leaf 66528305913909)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 116008879808643)) (leaf 141304358772929)) (.fork (.fork (leaf 58203051) (leaf 35736342732825)) (leaf 4506089))) (.fork (.fork (.fork (leaf 54352341) (leaf 4588003)) (leaf 16228362279233740827)) (.fork (leaf 132505178595533) (leaf 1188499817268455153417690808416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1129071441200555326253214793800)) (leaf 4555201)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 14844950634499)) (leaf 4555235))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 132504104607917)) (leaf 124808194449539)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 132506252353737)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 17044242358287)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4358513) (leaf 1049843277800703140339202981928)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 466060649233)) (leaf 4358525)) (.fork (.fork (leaf 110511187435657) (leaf 47832447000599)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 26941055115281)) (leaf 66527500755017)) (.fork (.fork (leaf 67626206978075) (leaf 673482905652448238364382052364)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 470893077275) (leaf 16223858129850556443)) (leaf 4587989)) (.fork (.fork (leaf 641) (leaf 4260113)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 119311039013063)) (leaf 136905372803303)) (.fork (.fork (leaf 68725718556701) (leaf 443777786579)) (leaf 4522391))) (.fork (.fork (.fork (leaf 57793401) (leaf 57730333745221)) (leaf 85214231765019)) (.fork (leaf 136901614297269) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 1138976170883411369896294056012)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 4538769) (leaf 1267728283084220674327277469824)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 455858856691)) (leaf 54876693)) (.fork (.fork (leaf 50601672770) (leaf 18144022454287)) (leaf 140204578398331)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4538829)) (leaf 4424161)) (.fork (.fork (leaf 4473317) (leaf 112706183602251)) (leaf 4309293))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 1238016210762704572061983604852)) (leaf 4260161)) (.fork (.fork (leaf 58384693) (leaf 473711993635)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 767577834835439091427274178582)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 42682916941) (leaf 62126769446957)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4440541)) (leaf 443509318355)) (.fork (.fork (leaf 4235779) (leaf 119311441666201)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 911196409186092210184164016176)) (leaf 4407759)) (.fork (.fork (leaf 4571529) (leaf 128107668906183)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4489711)) (leaf 931005867666333555936184696888)) (.fork (leaf 122609976533143) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4456929)) (leaf 138003407855771)) (.fork (.fork (leaf 136905372803241) (leaf 58384671)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 56695539)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4407767) (leaf 62129454243913)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1247918824308831417896466317432)) (leaf 434515632827)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 125908377215173)) (leaf 4391281))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1049828770395719859609753681960)) (leaf 110512261111943)) (.fork (.fork (leaf 76425118900227) (leaf 4555257)) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 54319569)) (leaf 121509793341517)) (.fork (.fork (leaf 130307497500845) (leaf 4342041)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 931005867666333557035696324664)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 132503030833297) (leaf 7129)) (leaf 16223910910703919227)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 54155709)) (leaf 29140078370853)) (.fork (.fork (leaf 64328477483107) (leaf 66528037642313)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 57990033)) (leaf 56628003282983)) (.fork (leaf 99517816021045) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 55530236715013)) (leaf 4538827)) (.fork (.fork (leaf 4571561) (leaf 118209782145159)) (leaf 4489675))) (.fork (.fork (.fork (leaf 4407763) (leaf 4571565)) (leaf 68725718556749)) (.fork (.fork (leaf 137997233119323) (leaf 53762445)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4260121)) (leaf 4243763)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 649)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 70927023743041)) (leaf 99509896388659)) (.fork (.fork (leaf 4374813) (leaf 458677773053)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 138004481400955)) (leaf 4432411)) (.fork (.fork (leaf 442301211343) (leaf 454113813233)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 4506029) (leaf 132506252353741)) (leaf 4309253)) (.fork (.fork (leaf 138001260109979) (leaf 437468783299)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 50467438656)) (leaf 122606352326811)) (.fork (.fork (leaf 44535388905489) (leaf 4505991)) (leaf 4243821))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 124807791796355)) (leaf 123709622509769)) (.fork (leaf 53331750035473) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 136904298930389)) (leaf 140204713140347)) (.fork (.fork (leaf 112706183635021) (leaf 1218209169838954549289179250796)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4276485) (leaf 4555249)) (leaf 4440531)) (.fork (.fork (leaf 53008689) (leaf 125909316690019)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 99513654517813)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 53205321) (leaf 55040553)) (leaf 4506085))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4506059)) (leaf 72022507970563)) (.fork (.fork (leaf 631) (leaf 112705378295877)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 141303419363537)) (leaf 473846227747)) (.fork (.fork (leaf 57465681) (leaf 4424089)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4506097) (leaf 141303956250849)) (leaf 4555181)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 87421711769627)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 26941189365801)) (leaf 62129453998121)) (.fork (.fork (leaf 106113677861009) (leaf 46173003905)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 70926621089889)) (leaf 96214716899343)) (.fork (leaf 119307280507029) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 58384765)) (leaf 123709085196433)) (.fork (.fork (leaf 55531042021381) (leaf 123705863954585)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53689057392)) (leaf 54430456635395)) (.fork (.fork (leaf 117111747322053) (leaf 99509896421429)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 440556167885)) (leaf 80814775779332)) (.fork (.fork (leaf 51407077454) (leaf 4563499)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 95118293082253)) (leaf 45631544647683)) (.fork (.fork (leaf 4358441) (leaf 30239724199943)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4555189)) (leaf 44531361898509)) (.fork (.fork (leaf 17043571204103) (leaf 822053844696854088489839919116)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 455724622579) (leaf 56629748359175)) (leaf 45501833335)) (.fork (.fork (leaf 124805644050563) (leaf 141303419248833)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 432904823479)) (leaf 124801482793059)) (.fork (.fork (leaf 4522423) (leaf 62125695688749)) (leaf 54335955))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 35736342749209)) (leaf 445254361817)) (.fork (leaf 96218744217647) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 734096635537178628)) (leaf 593)) (.fork (.fork (leaf 70926889525313) (leaf 123709085556937)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 673) (leaf 4489709)) (leaf 40669405231)) (.fork (.fork (leaf 66526426865689) (leaf 70927023824991)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 137997233119339)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 68727732084829)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 51133264076869)) (leaf 629)) (.fork (.fork (leaf 141303956250817) (leaf 140204577906811)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 124801751228515)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 16480603444543774819) (leaf 96211495673871)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 54368727)) (leaf 114912455172233)) (.fork (.fork (leaf 4588017) (leaf 931005867666333557036501762104)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 34638307647519)) (leaf 4505993)) (.fork (.fork (leaf 464852542219) (leaf 693292363247137775041065943048)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 48453926946) (leaf 62127843434573)) (leaf 111610833232003)) (.fork (leaf 1030033819615609698666218127392) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 95110776053773)) (leaf 4424129)) (.fork (.fork (leaf 47832447049751) (leaf 970595771292620742025836265480)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 945862961526514563876414799934)) (leaf 4587977)) (.fork (.fork (leaf 44) (leaf 123705863938201)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 55810695)) (leaf 69826572574767)) (.fork (.fork (leaf 130303739125805) (leaf 827006209981051255601953849414)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4358521) (leaf 84122774184073)) (leaf 16480616639220310139)) (.fork (.fork (leaf 464449839883) (leaf 33538661785629)) (leaf 54729219))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 51272843340)) (leaf 4506055)) (.fork (.fork (leaf 96210421899303) (leaf 92919001325703)) (leaf 56138415))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1158785629216065251710269030484)) (leaf 57730333810761)) (.fork (.fork (leaf 443643552467) (leaf 1228113899115955198962762645616)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 69825498701903)) (leaf 68726792233005)) (.fork (.fork (leaf 4276505) (leaf 132507192107217)) (leaf 56351433))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 55237185)) (leaf 4473241)) (.fork (leaf 62127843385361) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 817101480593356630685620125706)) (leaf 4473315)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 46574649350)) (leaf 4391261))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 123709622395033)) (leaf 134705812644067)) (.fork (.fork (leaf 4571549) (leaf 58384705)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 47782756376)) (leaf 55401045)) (.fork (.fork (leaf 62125695672361) (leaf 72018481422339)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 881482221023039860632889884708)) (leaf 4309351)) (.fork (.fork (leaf 68727597867061) (leaf 4276581)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 901291679798411096616602468428)) (leaf 455456154355)) (.fork (.fork (leaf 123709622493337) (leaf 53331750395921)) (leaf 53582199))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4522393)) (leaf 62129454227497)) (.fork (.fork (leaf 128106594902153) (leaf 1188490447982663666200514658400)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1208304440340565946931072008296)) (leaf 457066963705)) (.fork (.fork (leaf 99509896388629) (leaf 124806046703747)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4440523) (leaf 56154801)) (leaf 88520954929301)) (.fork (leaf 112711552868493) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 470624609051)) (leaf 4424105)) (.fork (.fork (leaf 134702591025205) (leaf 107212249784323)) (leaf 250))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1084492905179650891422031331382)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 99516339658901) (leaf 120406926254107)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 827006209981051255601953849358)) (leaf 114912858284177)) (.fork (.fork (leaf 42334217707533) (leaf 1109271653573455062323789299776)) (leaf 4268551))) (.fork (.fork (.fork (leaf 55450203) (leaf 762606125262424593148619816980)) (leaf 114908697059469)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 585)) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 84122371432583)) (leaf 35738356211759)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 128107668906181)) (leaf 4440493))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53385567)) (leaf 70926621139049)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 51129505521691)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 467671458581)) (leaf 135805189939383)) (.fork (.fork (leaf 55528894341157) (leaf 1208304440598833875863278780520)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4243717)) (leaf 4407799)) (.fork (leaf 85214097530891) (leaf 57730333745223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 732911281978507899821858521096)) (leaf 4342047)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4358445)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4292929)) (leaf 35736342749201)) (.fork (.fork (leaf 15940171481205268579) (leaf 118207768879239)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 226)) (leaf 114912724033613)) (.fork (.fork (leaf 70927023349823) (leaf 4243781)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 26)) (leaf 53330676293649)) (.fork (.fork (leaf 69826572574823) (leaf 58384767)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1242968575345848894931856703606)) (leaf 4342093)) (.fork (.fork (leaf 56548065) (leaf 48933166964805)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4456951)) (leaf 123705863954577)) (.fork (.fork (leaf 4522497) (leaf 70926889590881)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 62127843434569)) (leaf 66528440279095)) (.fork (.fork (leaf 54430859288579) (leaf 43433863536647)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424185) (leaf 4489645)) (leaf 861672762837928402911926845468)) (.fork (leaf 583) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c6db4dd58ece373e1308dd392be0a9c5648dd11ba62f0c5e48dce9ba7374c193886112be0eb41538b25013a32ac2cc4dd3823a14f44ea8da7178228bc6518ca50b322c9439883ad10c137465e28bcb1b9f2db46d38a2f1b9b235c4ea4dcb86b2119c2824dc9978e2f3441b81f69b8f33846748dc29b8b13e44e786150a363384674818900f61b5c47d8b95006e1bd46e1c71117e20bf26e0cbc7179a2db46d38a2f00ea275446b8dbf897616626dec2a900ed337e5628cde9b771cac66fc87909b136e66dc8bf117f20bf466f8b249b731c4466e8ce505fa2fcc5924db79b16364c6dac4e9190622326d9c4e91b1222326d8c3651aa6362c5028c8509d136be1b28d5318aa28126d6caf11b5729d46d4cb7b07a9369e3e486869b4b198430f4da39666187a6d0c61f108e08126cfc61f094a08126cec61f010a08126cdc61f156208126ccc61f0e3608126cbc61f062208126cac61f118208126c9c61f0a4a08126c8c61f020a08126c7c61f138208126c6c61f0c4208126c5c61f041208126c4c61f084e08126c3c61f0a0622fa6c2c61f01ba22fa6c1c61f161a22fa6c0c61f0ed622fa6bfc27b0e3135f624887189af701b438c4d7996ca1c626bbc8bf0f82187a6bac8bf0786187a6b9c8bf12da187a6b8c8bf0b9a187a6b7c051117d35b659e88be9ad716d445f4d69958222fa6b3c723117d359618e88be9ac7232445f4d618a5e22fa6afc111117d357640488be9ab722fc20a85229ab322fc4d885229aaf22fc30985229aab22fc0fd85229aa722fc55185229aa322fc38a85229a9f22fc18085229a9b22fc07985229a9722fc59385229a9322fc3c585229a8f22fc1ca85229a8b22fc4a085229a87187c11181009a83187c21d81009a7f187c00b81009a7b187c5d081009a7722fc46184229a7322fc29584229a6f22fc08584229a6b22fc4e384229a672b8c38c4d3182021d2430f4d2f82020d1c30f4d2d820223cc30f4d2b8202154c30f4d2986f61c62693c92b0e3134962c087189a4705b438c4d2194321c6268fc6770e31347613487189a37208438c4d19890a1c6268bc0650e31345623487189a271c64021830e9a231c64598830e9a1f1c641ce830e9a1b1c644a6830e9a171c642d4830e9a131c640c9830e9a0f1c6434c830e9a0b1c64147830e9a07108c06188be9a03108c57788be99ff108c3a988be99fb108c1ab88be99f7131c0804cf995a2040267bc735020133d608080eb137d33ce0808b1f137d33c60808781137d33be080838d137d33b60808939137d33ae0808595137d33a6080817d137d339e0808a29137d33960808683137d338e080827d137d33860808831137d337e080806f137d33760808b67137d336e08088cb0845336608081130845335e08089cd084533563f7871899a70fbc38c4cd1932e1c62667c4230bee0402666c42303ca0402665c4230de60402664c11b0845331e4e98422998b18d42114cc3844a108a660c43d084532fe00c8422997b2e8c2114cbb8ffe108a65cc403084532de4d18422996b108c0bb80009967108c50f80009963108c33d8000995f108c1388000995b108c41480009957108c24580009953108c0338000994f108c5ae8000994b108c3db80009947108c1dd80009943011c1024c9f966e081264ec3a10409326e044820499332adc1024c97862a081264ac5290409324e1028bb70c3d324610288110c3d323e20d8204991b081430b861e99170814183861e9913081445b861e990f0814596861e990b08143ca861e990708144a4861e9903133c1874c7f815e0c3a63ec741061d31ee19e830e98f323b41874c778a4615341024c758a4604c41024c738a4627a41024c718a46191c1024c6f957a148a636c3190a4531ae462852298d314b42914c67821a148a632c9c90a45318e314852298c307d42914c5f8e1e148a62ec2fb0a45316e2918a2d117d31662918685117d315e2918973117d315629181c7117d314e29186d3117d31462918877117d313e29184d7117d3136102816f137d312e102826b137d312629187130001311e29182ff0001311629185170001310e5c7830e988306e41874c3f94b60c3a61ec6c3061d30ee157830e987321ac1874c37899a0c3a61acad7061d30ce39e830e98630ce41874c2f91ce0c3a616c30f010e1c62615c30f15661c62614c71d061d309e18783130e31309618786230e31308e187820b0e31308618784290e31307e187880f0e31307627d830e983718144df4c1983da26fa60bc709137d305645589be982714344df4c1181ce26fa607cb1b137d30363bb89be98172d7c4df4c098f7226fa603c3bd137d30164df80ad0201300e4df8ad90201300639f89be97ff26fc097810097fb26fc322810097f726fc226810097f326fc012810097ef26fc5c0810097eb26fc1ef810097e726fc4c4810097e326fc2f5810097df26fc2cb800097db26fc0bf800097d726fc515800097d30c3c1d2871897cf06841874be594920c3a5f1c6ad061d2f8614f830e97bf21541874bdd89620c3a5edc01d00012f66000856508452f5e00089fd08452f56000865d08452f4e000804108452f46000879908452f3e000894b08452f3600085a708452f2e0008a3d08452f26000869708452f1e000828d08452f1600084a308452f0e000808308452f060008aaf0845) (ReplayFast.packedGroup 6 0x3d460928a9c9e9f21ec07b868d16e13d3646f860a9b1b099c0b58d8d0a093d2e223840e9e7302445b08f3910a13d266b984409e8f2fc410e8aa701ee33a4346871116e2375443d855a9e8b3b342a04f4396da28ba7a0cd531b66281279fc9ef13213cf6301820698d32dcc634868e9e773aa42fd8e3d0d1d3ce648483889e6f107450a4f358afa059a799c0611a2607f2782ccd31e093cc673482009e5f36446cc84e9111a3b5436f4f2d90ae06140a64ee39e422f1478e866f19da33c47714f2b9922129a794c9d9184a0caa666ce6b1a9a352c2078803070a2c64498865f1cb2332c6668d1499cb14c440682149bbf373c6ef87f1164a33943884f278c3632ec1854f2597ba3a7c1e78f23838a303c15d4f219e3a19bc6e28163139e185428d818900f61b5c1a78db914a22db46768cf11ba23b8a78fcee116493c764e786150a36062403d86d7069e0fc458388970fe2371a78dcca30b313c66337889705f93c5e2fc8dd51b9e371a78aca6d0ab617e46ea8dcf1b8d3c4e47c82a50dba334c73583e50f263c041004eed9dda2ef2780c4251e0207f2788ceff14293c3e61e8e9f097a0aea786c0d1088e107a785c42b030a28c26dfce8b137537465e78dbf1ba13c26724832911d212626dcc3f10f5211e43378b07112e1fc46dc4f078dba26ea782c79303f93c0e6548caf1bb13c0654b821a9dff10745de4ef79a36334c69c8d35154a3bdc5094efd92122c2277dc44709b53be654b842a9def2c244848bb29deb180c3164ef38f262492778c90904a13bbe3bc8eed883a003a775c4310afa0022774cbbd083a2eb26f0ccb3195e2c945e78bf91ba216646f084bb1b7229443f88ee70f5137965f88bf30e222c943f88de49dcf2c1c3374ee5827a0fc46e788970bf21fc4337855b0e2207dc5fc8ca71dc72c946ec8ee1968e0a9a6d8cca7195a37626d9cdb31b6222fc13b85229b6336c430f858f040936c62918743040936ce6d98db10a460cfc1024db18c3e24d41024db3917e1a042914ded8d7a37b26c6cd8d0ff2158c6448db306b2119c6d883650dbe364c76e4d8d940a354c6c68d951dc23b544468c831dbd3b863fc856305961b7c1ac84671b613b7e27483651b520d642334edd9daa223276dc2cb06b2119c28284830cea2c445028b9b1b1a3b662b186df09d13b5e12a80cd132227bc43a8b691642182c35e8df70a8a102c28984930d9e15443f2888f02ae315c18d4ed596f61f5a6d4cda903a936ae6d580c49bab26646ea4dcf81b2373a6e9ca111ba53b4e05d8ae69da31d341a44ecf91ea155a766c13713e13b2e32a82409d9311740194ec7971a1faa762c3ed13293b0e2fa81e09d832a1c3784ebf85b2224a75ec4f301a93aee58087629d730dac4904eb78ae6056a75ac47100ad3ace5a087a29d630e9c4ac4eaf8b6e068a756ca4b0d5d3aae25a80989d5304644e84ea78c620882752c43700253a8e5cf87fa9d430ffc4ce4e9f95261c0a74ec2ed11493a6e2fe8cde9d331bec66f4e9785ca337a74ac7c90d453a4e3e484aa9d23337c05b87189a6734cc66f4e8f8ca2337a746c23d19bd3a2e22c8cde9d1300bc66f4e879712337a742c7e719bd3a0e1f58cde9d03264c66f4e7f8be6337a73ec1dd19bd39ee1918cde9cf3337c4668dba9cef337c2998dba9ceb337c08a8dba9ce7337c10f8dba9ce3337c2198dba9cdf337c0088dba9cdb337c1fd8dba9cd7337c44087189cd3337c27087189ccf1f240494e658e4a337a731c31f19bd39863e48b929cbf1f245074e5d8f9219b272dc7c908ed39663e4858b0845395e40e8dba9cab11f46dd4e5380be36ea728cb4b1b75393e3d68dba9c9b0ebc6dd4e4b9b7600d41874c43988636ea724cdbb0fda0c3a723cb031b7539163b28dba9c870db46dd4e41924636ea71fc5751b7538f60ae8dba9c7728346dd4e398cd636ea71bc25d1b7538d62398dba9c67337c3fe8dba9c63337c2008dba9c5f267c6dd4e2d9b76180466f4e2b9b762a5466f4e299b760bbc66f4e279b76229c66f4e2599be14246dd4e239b76038c66f4e219b762c5c66f4e1f9b761dc466f4e1d9b760e0466f4e1b9b76161c66f4e199b762d6466f4e179b760b7c1874e159b7622641874c1d983a36ea709cdbb05f2337a708c5151b75383e0778dba9c1b2c8c6dd4e0b8f0a36ea704c3911b75381e49e8dba9c0b1f241174e0396021d8c07d4e018ec217c43278875057227bc0cc8991143a13bc0464dff9b8a058a6fcc91b18ae0c6a6d9cda916f60b2c3eb81d5190a32246d94de799be257422c89b30e8e003c6fec41d0b9d36b66d6865b06c936f64748dbb188630fc6de4de187e232cc6578ca91bbe225c592866f179e37443d48de10b3137ee6aa8dfb0f06182c6fb8d590cea14146fe8dad1ab2352c6f383a30a260d94205865b05d205ac0d98df89bfb0d6423383649bf731545024df98e6e37aa6fbcd4b0d7a37b26fac2d9112634dc69d89e49be735346f8c869024a37aa6f7c6bd1a9a37b646f8deb989e11b26f4cbc7179a2f445e988369bcf36a45bd8c8b190e0b2c0ea87d71b6537965838de38cde2d1a6f0ca510975377e6e783f101b2225c3f8866f0e222d1c6738ddd854e37626edca930e060c0a6eccac91bb22f045e18a2f0b32027429e4dd99b4e275408e88d7013a28bc5e485989baf36a45bd82cb03aa)) (q (ReplayFast.packedGroup 6 0x124a6efc11d0a7a27545178bc11b4d3b6e76d8ded9b2a3b726f5ccb51a9a37a46f5831b0816055c44787e50aa21b3c24987830a26182c1d18ded18aa367a6e3c865092936e64e786150a36062403d8dc502c632b4536813d1b7229446e88ce1139e185428d818900f6329c6568dd9054e32c45928b470cde2c1c6e38a6d1bbe0bf281ac255148e3b8c6e281f702c632d47d4831b2067199c14e503198b23aa470a8b7303162bcc4ef88051c0a38b44d74f599eb21b5a817ceb316c232f433f4c699d523074634502d9d5230741298e45050d40ae7358721012140a66e787f111f60d3c01b88970cde2d1c1538dd9194e07da7cfcc8b190e366476e8f9ea04f31ec2258120a04b34cc75689ac9bc732a477181f69be732d46f48df306362a74237838f0ec21f142f880b50c9d3ea67d4901e9bcb33cc6778ceb19c60fc46dc8de514a20bf46e888971bc62c92811c07f1c4e25ea810ce9f02b223644b8501f843a2a9c07b8ce10d1a0bf45b8887b1bbd40762be84309bbf373c2fc813d0ab636e40fb8a51194e32b46588dd11dca30146ef501b97be1ccc4b850199dda26ea80bc95d1b7d405628f8e731551402e7568e492015404e43e8540a023244438f814ea01f002417881671d9a35f417a80a9169d40367668d7d05ea2b545a7500b93ae38fc34450099cd226ec7768dda9e973d2c26d4eef9ff63bbc6ed50079d46053a802ce9f186619a40e24fa58b4a3e92801ca47118d400616587549fff076c4c08aaa9ffb34cc386818113593fee69a8d3704e93fe61c28bb11ab9372e75089189bf7072c5754f6f9d5a34cc4d684650c1d37e620e89b89baf0e8c6eb827f03860d1401686ed141237e44478dfb1edd36566c48d931b2a13a46e583649fef2f1c5e18cca9feb12547f9c86507253cde79b89b89fe30c5c7f38b611f0625ba785ca911d5a34cc5ab8f0b1f913fbe7568d330ba602a417a860f169e3fb679a80089eab156c6ea87109e5b3cb473d4d9b80521c845b04fbd83b63ef26cfcd9f140a366c33a8f550a093de628d8f7908213fae5338fe9888e03427aacd971ea93f9e7328a1d0e8d3d567aa8c83111a0d9476a8fe588ce0b2c1ac4f9998e231d47d28f990b813f8e72a8bb89f3f36446ce8da11f3d36d62b184e30dbe260c6da4fa39d6a09e26bbcd991aee3e8a7f0c87502693f7e1ad8005191d3f764ee860a9fb7247c10a4f2f9e5e158a6bbc359111a3b541654fc59b223f147d14d739ae635dc35f4fd99a6a34dc4154fbf8e160f2c7df4fd79afa245a788c07d1e213ce63908f389bd735346c68dea9fab3af45dc4fd39736037a7e8c60304213efe69a8d371a723edc7df855c9f833b347e04f119a2e39a4385864b1e2201827e7cdf70c153f063cf8fc09eeb3dd418d4fcd9d9e21fa7e5c6cf11e20a5a7becf7d14093f265ab8a910ba93c2e785870c9b5303242748da90ea93f1e03c846516dd3f162748da906b13ce674b87e11e713f0e42b8e7a9f831b847944fbf9df61da27b1c6cf0aa21f9416a808d019a2e1c427899113de29a47b181990cc60c5c28580db1f6d3ef61b080689f7737bc3054fb99306138a6dbc5e105960d643fc84670ac60d9427186df130636da7dbc57b1a2605926d6cdad0dfd375e6eb82f69b1b363439b4f119e220c2a7cbcf9713f53ed65888b9b06c937864ee8ded10d2351c7ce4f5b9a9635546ac846d140a0d940928b9b10d22c4440f4f5384aa1aac29884191166250c24e85d71ea63d6c1a788530cde199c18d8f031dc237827d0cfa116c13ece18d8fb18cce214a7d1cd9d1b423e8a7d7c41d0cc53eb64b78fab8afa000a7d4ccad194e37641538cb1043a2a9c07b8ce90d1a37945b8887b02793e9e76387e9193e08fa7d2cc7118ee30a27d1c365140a119c7be4fa18a1e3cf45554f9f89d20d9450286df103e158c5cd8b109eeb124c7ba4f9d903e28127cdc99109dd3e6651f8ae508fd3e5e4468f959306220a7c9c0e91f2306142124f8f871e193c3e280b49f1b34ac6988d149f17399474d80b3073e3e2659f8cdb9d76336a7a9c9cf0c2a146c7a94f418a6e1b5412d4f81883a1de279cce6b1e71332e75a882e9e2b2aec78a4e619996398276dcedb06ca362c7c08f409b5f3b6c1b28daf1b163e0633a8f8109d13e1e45089169f0b0d3c3f84f559b363d541b24f159cd63a6c4c68f389ecf1f947b34f1d939e185428d818900f63c746e98f15115d3e0e1788b1c9f031b7c28285630ff13dfe40f88689efb141433a4dc7939e185428d818900f62fc4536813d1bbe1fc46e34f159b7e3c542084dbf9cd236fa7bdc44706753de60c4807b14d936ee7558dba9eef3afc0a44cdf96422da26ddc4b710b636ec0b98cde9baf2ea41988d8d836636341748dad807e36b46eb83589ee314c420c88b3128612740e58aeb172a3dc27b1c0cd13223d8c4f74f758d9e055c2a88f738fca223a7b8c4f90dea00dc6e34f6f8fca124c7b6c6cf0aa13dae79b87789ed337b44d5804c9ecf0b540464dab88ce36ac0644f65952e249a7b1c6cf14d215440cc87e51ebe0b5418b808c9ec3180c3e14f5f966a39e43cd4f5d9166250a7adcb070a6210644598943093a175c1a783f10fe2225c6e34f598a36062403d4f57888e06d27aacd8f1b3e13a46e5ca051b52372c33a4f53831201ec78a4cdb99b634ec6a08d850419) (ReplayFast.packedGroup 6 0x42267668638a10f3b4c50d50859da6208a841cec70fd142067638030a0ff3a7c15d507d9d661b2283dcecd11b541e662c89aea0ef3a7c535507597aa258a602cc05134941ce74f85d0a0e33a7c368506f9d3e0712836cc93121d41ae75b86f8a0d33adc54750679d6e0b8a832ceb7113d418e638886ea0c339ac048505f9d6620aa82ececd00c1416e74f81fc97ff39245ff4ee59a663b9282ccd3f1d8a225278ecead1e393cae61c8c68a09f310c82750419d5241027ecceb31fb13fee7598ffa9ffb3ab47fe4fc1877e3f026dfcea91b7d36f67568dbc9ebf3af47af50159da24052826cea32099399e66b8e669c0b38547024e4b9c963caa811ced1204537867518de09e533b347944f2598823c926bbcc2f0bf640b280bcd21202d3f166bb8fc49b5f36bc82c81010782187a82cd059040a134430f5059937e11440804daf9b5e41644df80270201416610288710c3d36be08087bd0c3d3b566998e871dc9365676683b29bdf30747218b729bbb066453489eea05315f436c4f9f9542130a5ffcead00ee0afc34450399d9223ba677ce6519dd3d1e755891e9e4334a43c98cd31bb53dc675585709b8334a474f84c5066a1c5a783ce691d520a947834fdb8a6220346978fdaa07b35f45094bd1883a2242651c9f31862402a7d4c5b113de20cc43a4f1b823e04a40a74f439cb2111c4984bc99d6e04fa7c6ce6b05c2189c4838f8c9bbf1cc4193853d1bbe2f245e18f429bbf3c6c6ef4dfb9166250c24e8dfa9e2f3c5c10e8aa701ee1a345b8887b027a0fc427c8fa89e2f07dc10e8aa701ee1a345b8887b0ab63c5a5ebc40b0a253b8e77180bf0ea2072c24e89431166106429886ab1bd607da7d8c7c51baf02d46fbc64f1b8b17c45e6c7611b9b37342578bcd00aa214c6e28fa982c63ea2771c977107a1e3c1828bb50642067c7718df7191a375a771cdf718aa367a5e6c1f71b9a12bc10e8aa701ee1a345b8887b0ab63c5a6e6c05510a611bc6e64dc99b92214c3338cb3179a0c6a6e4cdc9194a3b8a6e4ccb103ed37366e68dc9178e2db47714dcd9bc60c6a657ccaf1f623732657ccaf17ae0c6a6e6cdcd19463b8a6e6ccad03ed369e6e68da697a72f4c5e6cbc7179a2f4424b4bd7978e2f3403a4bd997b22f5c81e4ee197b23b845eb8bc318a52f665e78bd91649314e5b68dd89bc732d46f14bd997b2314c0808a630845314e62989bf13160402629c00114fa108a5eccbd918a60004373842298a726fc1f1810097b304040df8422a03f30bc7548c1d151238dc3474df1940a0d945cd8b11103e1fe4282867519ea33a46708df1153a24ec5b4887513de264406682550d5614c420c88b3128612740e5901f17b232d46f18dd110a619bc62983a317ee2ff40fb82fd0e222bac6e0501f92762da443a89ef1322033467a8cf119da407c12a86ab1b8a3dc442986671b920c6a80fc16317a60c6c3338df310a635743158a970e0e396480f84af03ee11bc3b085f10c9e02d43e2838f07462fdc5fe8f20a03f329c0fb8f47203d370601b889697a72f445e990391b8137265e88bd31b9137ce6d08d9d19ea31546f98ce919c232d46f4831b1a9a32c46568bf717fa2ffc7cf82fd0e222c946f89029153a1b5c49d807b16d2062443a851b13de18544c889cf019a3ec26f9cfa9140a0e8c2578df3103e2c445cd83649bab3b441844dd19e060a9c6598caf0f522d1c5288dd11649370e7648ade9dcb3ab43864ef39a7234d47794cef9d7a34ec69a81751d32253a80cc8f90dba3aa47348e9f203226ca6dccca7195a37641538cb1164a2d1c67f8dc51b7215e42088dbf115d3b6e6948e9f001e285438b833500c132366468c8b190e3b6a82aceab1499373e6e782fc9e433c8482a8ce105f9379675182b6a093316470a8e2720913c76724813918620a12632ced10bb631943e84f5399522db45e3831b0cce214c7518ca703ee3d4c78e8a4f082133ce09e83f109f2058c6798de5194e07dc6798cef19d6338c2ad8ee51baa370a6f2cde51bb940de12387109fe73fcc2604deb996a37a418d8deb02ae321c645888f206e37bc6ca8c55111a3b546d75037a06e1f9281dccff19fa08ec746861aa06b32d46f4831b195a329c6ec8cb10cce40d442988c71b8a34940b1903b0f0d415e7688e2d1c4a2dda82acbc5139e185428d818900f61b5c6748ced19e21c448148b24a0a7334c6be8d290f2607f41d990519eca086a76bcc871dad413e60182729daf33d46bb8ed7074535de6428c831aed404e59d9012a09b21cc7388ae09bef315c6fb504b968e1ada815ca37205621444848721071240ba824c9af1c4a084c70285e30665411e57988491851411634985a09f1f1684349893e9eb73aac3585039a0722942629c0550cce314c3b0831b0be23d6c54e8f8e9b2b37bc62a8d94a08721d44f75041983a0a1a6d5cdab06c940fe3e4825e9e7f033443a8f3e9f3b3adc69b8d3906a137862b68e250eb9405e75490169de735f47794c5380aa1d842f8864f016a1f141c78a9d18b2314c6f0860b16422da443a89ef13220334333831b1aaa3e746f84fd791423f5a81ec9cf0c2a146c0c4807b0dae2fd45fd8ce119d20bf48148710a077016c2de81a91ba240e623c8b249bef1af42a2840b01da09fc0e18345005a1bb4504891b111e0c6c3f28df7206f154430586cf0f06))) (q (q (ReplayFast.packedGroup 6 0x3ac437252219d5a34cc307521f9d5a34cc54f521d9d5a34cc0f94f499d963d2290dcec51a7e13d290cce691d5226ea798cea91e61485e7348ea915553c9e7548e691e4d48567548e690615484e7548e690c353c166948e9f1e0948467618d3d0545350e69e8ec310b93ad669c8eb51a8622b25f7cd391d6a350c1794e0380ea166451787a91d6d39865f4890908c23982733ce130d52399a81dcea91a4640ea624cc4917de380a74aceaf1a6a3a52749ceaf1a6a3a4a7fbcc75189a3fda831cc2d10ca06f4831520f985a1a7c3639062a41b30b45309062a0c331640c28a4520c1482e62c857d0d4e4182904cc59083a0a6c830520798b224244289060a40b31640ce90609ebb10447ae849d0bad3e160fb8f850e213d567aa81f69bf737ec0fb520383ee0d3c1f8520183ee156c2fc51ff842a273c4da51fd85fa22bc37a85789ba70bf445788971ba547ee17e86f502c53f4e1b28fd3122d3f967f28364a3f30d941fc8378a06711b402688df13553636236804d1b1a20027a6cf4d08d93d467a8846c9baf0e8c2d88dd7164201c25ebc3a30a8a2f5a66fccdf07453ec67d8838f074537de6fb82b903313f8614b8fe11b893c5e18d88c720663c5a7b9c31b1ee6055a8fbc711027a1fc281bc0370e213b8e77190369f2b13a4064888d1f2a0de28fac4e901921b7c4824f979f2e13a27dcc0c9111a3ee44825001a00203228f9c8330b6147c6427808d1b9a2e1c27751ef909e2e1c0664bcd979a0fa44274f9b811a3e6c6e64dad940a245c6d686749eff3dfc50251ed940a018c05251eb809a151440051e9809a27744d54c2990ca1a6c6144e0590ca151c70251e790ca12b28f2c8650981478e43289449c5f1a4c21c8e2ea3c31a4c0938e04a3bf1a4c5aa51dd8d261efa8edc693011d476634982ce9abb06143158d5c9f8706147e14d15830a159c68a51d7830a1dba8eac1851775474e0c286eea3a315f410c8d5ca39f15f40a38d1497ab15f45638bd49cb315f44548e58a39b15f409151cb8afa1b2a8e4c57d134d471e2be844ea38b15f402451c38afa0ed28e0c57d09ed46fe2be84fca37b10742178d5c9cf7107404a8e7aa37710743978bd4a37310740728e58a36f10741e851b5883a0ad28d9c41d134146c620e8b38a35f107416951ad81e206546144c0181e225a4600504f81e20e1c82751ab81e21e428d4c0f103b1469e0788280991f2b944e18c8ea34b2b944aa90aea3472b9451f8c289c972b942d58e4aa3432b94155519f95ca063a8cecae50f11466e5728396a333189c1508e7aa32f189c4838d14a32b189c25c8bd4a327189c48151918c4e0b6a8c7c627150946363138b52a317111c46a8bd4a313111c2ef5187888e08a28c2c44703c5460e2238106a303111c54c517f888e1f728bec44709d930163ad8405180945ee3ad82b1180145e63ad8af4a2ef1d6c1fa51758eb628928b9c75b095145c63ad88b8a2df1d6c2dc516d8eb619028b5c69f002a38ba8b4c69f052a392a8b3c69f1442413a8b2c69f13be38128b1c69f1739458634f8abea2bf22bc16e8370a2bb22bc27c8578a2b722bc5838dd29bbf2c943c384790351412e59287872096377a8acc909001a35728abc909158639ea8aac9090cbe34528a9c9090eea39628a8c90912b5453e4848526a29b24240f7514b92121e72836cbbf20d945264a88e4aa28f205c72551458212323a8a1c61d215d45061cd8e2ea27f0a44614513d8b4a30a289dcba5180944e600d8c04a26f10fc602513594763012899c179209d44c62c6904ea25f24cc827512d8cfa413a895c695209d44a652e8c00a24f17246005075894241d2892c8e11c09448e0408e04a243272c6ae511f8e4e39ea88ec4b31cf5446e4ff8d14a233026c5ea51178e0e396288acb5110d1444e1168a9ca2232644066510f8a621062886c9cf0c29442e09e83f0a21313e40b14f959f2a05140f54da78b7a369a75bca511b4f12ec6d34edb9d9a3b6a818cebd1e5a065a777ceb31ddd412682490309e233aa47884def9d5237ba799c6911a523a7c766870b017a3cca7e4cec71f91366e7598d9a9def3a7c77b4f399d6631646bf8f38a0233a8c808501b9d3e406a791ce9f1e45409e76690269f8f3b1c7e34fe79d463f9a7dfceb71f7d3f8e75e8fe2a20f3b345a751059d9a1eba881cecd09014406769826ca1ff3b1c03c50fd9d8e0f2287dceb706a143e675b855ca1ef3adc47e50f59d6e27d2879cea315ed43c675287f6a1df3a7c55250ed9d3e1c5a875ce9f136543a66168a26a1cf3b243a250e59d920d02871cec10b85438674f8970a1bf3a9401e4ebf9d7e008286ecea31221436e76885da9d233a4411550d99da222ea86bcebd129d435675e8196a1a73af41cf50d19d8e1f2a867cec712e9433675184d4a1973a8c05950c99d8e1752863cec716dd431675f89e4a1873afc22450c19d7e04aa85fcebf046942f6759848ca1773acc5b050b99d6609d285bceb300d142d67518746a1673acc33f4bd597aa14ea858ced116ed42be62d884c9d573aac0d250ad9da203f2855cea5173142a675283f6a14f3b0438250a59d8e2e2a851cea3029d4286751835ea13f3b1c11f509d9d8e194a84dcec708b5426676883cca12f3acc05850959d66134a849ceb315b9424675982b2a11f38cc4cd508d9d6e1402845cecd0241) (ReplayFast.packedGroup 6 0x3c0c6548ce79bbe2f145e58bcf1b4d2f267c191c11a6e34d46548ffb1cbf42cc1b78e5ea14f37dc932cdaf19bd4916619815920ed40ce35e8de71a9640ca920cc3b09ce42226f3cdaf1f6145fe3089122a4e331546aa8d4b24e135ee6278f4c9b4743cc8ec893e9b4b0b24909524b9afe022c90551b39c164372688ce8d242533764228c33227a242c83751b5a57245745878e909abf2e5c755526f986a49ba66bc45f244d342e6898d0b1d1625746ed800f1bfa335c6858e8b12ba344c6ed800f1dfe48546af8ef50b3a46d45d99151203240241648cdd10162784539863d19fe344469c91b32496357c6d28da31af643241c1892f1b85492e9258a590c9645fc74f8d431cca01146f3517f9b32461477d917f19d249028d9cd991a723bec69b8d3b1a6a342c7458eff242a357c8d98f811bfa46248c28f7b22fe45f49228ce924ca37946c8924b0476350469d8d390476192c85352459df643e48c491851ef645fc8be904d217233a46af921b248a2f246a0823b1b2243a2688cd0b1d163bfc90a8d5f0b3a46cc6fe9151230a3dec77d917f22fa34446878d7122a63fe46678ce71b0a36046c18d8b1b26361c73d924b1cca296411d864b1a864904853904d248a2f2490d83db21f12f265e492232181429e73283e7214e3afc48690f924353afe5e492231d7d490686490fd077248e492090f89e6f42b479b8d94a5d73474385905ca5d31c2c8834ded930e08dc6f652e7854a293c8ae904aa5cb3e6c8218cf519bd4b8e6d08d9d25464b52970d1ff1a5a34bc7e692df8f423d1a96ecce119d24b6e7c28dcea5b318cc51b831721723d7c6e6c91319b537166e2864f10ea0ae409a8199052e278c2c188cf0ca538067008dcc9f5b345c36e8e8b149e48647d68de4a5af38f491452d59f6a3dfa969d0431fc205447cd52d19d82432a84dc72921354b3e6388c77208d4b3675a8fb6a59738fc85152c9a316107a963c6691d6d4b1687092c3910a4b0671e9228a57f079c91452bd97f243848798bdd03e23ada72eccff194e2c1440a921924260dbc72e52bb9dfe446a95cd2031e314ade63e913ca56b3c3481d52b398662cbc42292b1a1c229dc91652af99d23384956c53f097a4a92955cf6d222247bc95592811bb94aae7b6911123de002c6ee52a983ce41d2953cce919c22fcc5fc92a5a06e3c62951cd991b2236d2946d20325194a8668b929f9d1a3c9a94ecce92537338494ccf5524022fc46e74fcda21a3d649018ce919c24a366e9928d22b543666cc8d2f1a5a3a3c3b990b706c233244898cc721963d1c73c8fcd21b14a5e6748ce117a637ec94ad109172a40dc5f891faa5272f145e58b6d1c054a46944904b178a2db2947d10d1eb2480c6748ce11dce3c64946cbf11f094a266788dd919da37fc9448bc51bbd4a266788dd919da2f646ff8da71796377a945cd9d1b3236446d0928b1b3a36646d08c83190a3b747bf8fe51f0d4a2e9458ed91dba322476f9288a51744546ce8fd2a5133e1c7bf4fb199ea3ec2943cb630f3e41ea942cce9206d392e3808e4aa50744347738f79221633846748f1917e247da940cbe51c22448a93fc8a317ce130a93ed0431fc22f341248f9aa4f702f487752798896451a93bc5dd211136d62f08db4a4d7329c770926b178a2f2c70152759a9a1af4819cc4f206549ce62a8d571a9a49c2655cdaf1f6149c67bf927099bb003c6fe880b22fa398c66e8de524ca32aa938cc4f1ea13aee6c28ebaa18b244c862526f96c6404a936ce9b011618cc86a4cab9cc642d266ccdd124d645626c4cf871fca362476f4cd799ae33646f24ca5a00236a46c4cd891db949ae658926aa097412c65287870f5206a2652cca519563762935cf1f1b6149a67429218a4cf379485a926595fa4912931c1af184e295a930c73909fe408a92fce851a2e0b2415e925da4323ba4812525b99a61f3c6ed4f8b9d7a3a8c7c54ff19d6628747f84fa19d6639a47d04de79a423a8c6f3500b8d723a7c61e900b1fea25c2804cd211d524022815cd7f18b240aa788cecd1e213c2e6938ec71e153c5662c8d791e293c4e74f8ea91e253ade03a8599145e2c9423c8eb69b4f01d42cc8a2f0f0e016c6d350799c923ab422f8688a0273b3463e90129fdf3b3468e8fee9f7b16ec7598fbc9e1f2f7c7874e179c2e1a4c5d790789c33386434988250f653a466018627065e3a4292cce170d3e201483c52579c321a7c24387b2a11f360448487f5211d43a66b889090b2643a292ace17042641e2929ce17040641e2928cd810496423a927cd810076423a926cd71126e43a2925cd710efe43a2924cc030a863a426f8cc551b4237c2806c9471a3a4032780cd211d523a346698e691d3e1e9c2d189ed1e020c2a7ffce691d5216ec7ff4f3b983a30dc79d524799b23a841b34dcb99b2372a922ccd91d4205527e6cd831f99490e6c18ecf03a149067588d3705a148fe7588d37111148f660e8ea9107d48ee60e8ea916e53c2661f8ead1e1148e67628d3f01ad31166228eaf021d332e6268cca9f4731347d1523798963b0c2ff523598963b0c1fe52339d8634f43594beb9d422fac4e252319c923ab441c522f9c923ab403b522d9c923ab424c522b983a3aa45b95229983a3aa434752279c923ab414252259c923ab43444d419b063b3c5384ebb9d76350431252239a6e)) (q (ReplayFast.packedGroup 6 0x34e469a8fb71f7e0b843b480db0c7a3f448c78efb1ef646148c48f8124423e7485c83b720b21f8c85f8f471a814cfe6f392711ab234dc69c8d3d1a7e4c0475f8f870ed21c2c77d90faa67b31547e2519185c2464406d5335a6522e5499a8ce123f54cd66e88cb519c24ae478c93351f9e4cf499a8fcf22224c34821533d84aa33d46d786ab19be410c674910f1ab2379c9388fb51b0a4ca49938eb9206e4bf499dcd991b224a8c5978845187a379c9389331179a05644f98c2521c248945f48e3d1eba39a468b93371afa3e1c4c39339846e37b299bcd2b1a6234e469a8a131a2a226a99acc551f89397e50b90f7039a0b148c8d1911f02397c85c53339a7234d47db8bcca663211461e8be102b24382997ce2522453afe69c8d351d7d4cb64228be102b24382995cd591bce49c47da8d85187a4c7442292a29b3f46745fb8e071c7e459c9178bff192e323a988cd591bce49c47da93210c9627b49888e41261132366468d9f19bd4ca662a8cb51b5e37ec88786ab19ea3f1412a8fcf20e344446eaccdf20854c9e6708dd1264e09543558dd5196a443c6fd92851b0a35646f392711f6a4a8c4228c3319d2338483f907117be05649525285972a44248fd8bf125094c9e8889043261a31547e28fcea64b192c99053238e1643e2652c5e90896279c65253219a6e34d491190bca63f20b4845531d97be41fa6eacc551f8a375298dcc7d1e894c6606d90a71f5e3d7a741cc551f8940563809314a5db1bf42bf93049d7f3edc8f752f99ba232d4901930f04ca45726eacce11f9e37547e78d591bce49c47da8ce11d82378c6e88cb51d8e4be469e8ec319d236bc9878cdf2086444412a86ab221e37ec6968d911b324a9c9518aad1836400c69282e7260a2b4c05392e518463c6481b8ebf1ab2379c9388fb524624a8a75fcf5d1d0a1e9c75f8d371a6a00244018f8322a242e42d192109d7f488476990810e523b748008ebf13da488a6ead0330dfa07a42bf9313262d39562838e55228d4c5e9878f591b5e35646f392711f6a378c6e88cb519ea36446cc92a319be2cbc821911104aa1aac801910f1bf64c1471f92fd262e38fc66f9043222209543558d591bce49c47da8ec11a7634d426488e5088a429c6eb8f5f029a4754618922f1da630c45ff90791dba33946ea9000a62f4b9498b8f59186238fc66f9043222209543558ec11a7634d49178bff1da63b7476c802320021154976838901d23bc48ea8f5f202a429c4c28dd720f20d546725317a62230fc7c352fd9b32364497e53119ab2379c93893111f694c4e2bf930f1b5e07a437e84171ab2379c9388fb51d82378c6e88cb51a7a3b0c1608cdf2086444412a86ab2006443c6fd93051c7e36446cc92a3165e4c4c97288e5214e18cc5e68ca3206e3c6498ace0717ce44aa989d313221e4c5498b910f1ab2379c9388fb51d063b746418bff03ae30dc6d48e8d1eb93a0e8878f591ab2379c9388fb51db2008c8008e831d1a33947ae8c3720f14c5e618922ea62b35646f392711f6a4c546ac8de724e23ed43d38ffb0a1e3cf490a89ed0c9630c49178bff1dba3f94800812d1f0d4c567ae8c37245e2ffc76e8fe51db208dc0118f8720021154976838901d245447b291d51b2a42b46be8e991a854c4e6ac8de724e23ed46158d29262348bc5ff8edd1fca3b6411b8f869f2734ec69a80091006473c7788e751cee435a918ce43032230bc6344fdb9ba232d488882550d56443c6fd92a71c8634dc69a8bcd185e4bfc2d18ec92166143c8c792291fb6079c9184fdb985e390c696922921e6407c7538ea119ca39f47ed52319c120a0a611c191196a444412a86ab221e37ec6598ca917e22fd4703903722564bec8848c2317d22f8c5e68eb70b4648c4692910f1eb2390c71c8f5d19ca1e9c1648ffb1f2649a2918d2f7257e3d7297bcd250f4e3fec2878ef51e7a416c31e926898372cbc9788c1b206e3c6497b922d2462308c76fce2522554be697c82552222410c7e78daf19ea337a980cd971b1e4bf69838fe4a5f31aac6ac8de724e23ed47e78ce119ea36bc97c816905ce36446cc92a31a4a32d48878dfb172a3b1c7608dd11a7634d40c892fd240640dc5f891fd1a5a04a456990a725ca3d7c501856b029a3e0c7e891d725da3b2497f8f5d1d0a3afc3259300a5f332d4355910f1bf635646f392711f6a33846f18dd1200633a46c88d9925462cbc97892f91ab2379c9388fb525e22cbc61252f9a06e4be478c5307a60e3b7a987cdd11dce32d4985530d9b5e33d466f530b9f0a2fc495c53099b524004983cc831db94c165ca91fd22ba4c0e5f89036a603421c91052ff985e37ba97eccdf20863b046e88d3b1a7234d48ae8f1902522b4c70390a725ca3d7c50191bf25f62f342d18fb6a5f72f9c589912aa5f34bdc618922ca5ef4bc45978c31027248bc76e8e271c4a4bd676c92f381c244ac6139146984b30c44f9922c98374bc45568b2f21021ca460d8edd245a48c476c8c251c4e451a978c64307ba37b676e8ed89b6f31546aa90331efa36dc5978d59187e37b49174dd59d060d5474c8dd4a5df34e469a8d7d12494bb669b8d35217a15dc8594ebf9a6e34d43d389ed217943060ac9070a4473e4c90a4d8793da3e826c5cd7d1e21360e66f8f3f9e7e09526f6cded1fc9360669c8d351afa251c4924d859966) (ReplayFast.packedGroup 6 0x379c9388dd118aa35646cb8a6f2622363c6c293291bce49c46e88d591f6a4a8c6708f19266240da988d30d19c23c6481b8fb51f8a4a8c819884505162a449828de1182a30cc87050fb8f06124c69b8d3920863f2c66f8d3f21ee1f3487d4d979b1e36145f093291bce49c46e88d591f6a4a8c4228ce11e3240dc9228d84a61b378c801825522224c348214d8fa6522e5467091fa9beb31547e28fcea3233f2c2b08f669793390c85152bd9c0e4bea79fcfd124413ba668c83b7047648847748da49847192c911d2231fb14c4e722922aa62f3824993cbe522fd4a160f88de09d0737845ee8fdb83e20a0a99acde3266a2fdc7ed8e83250a33ac99392851d064cd460186fd03d215fc9899316a64f35646f392711f6a4a147418fdb266a300c5f98bf7264e3b049948de31ba2315498792a318464a14888930d2085308e12a8cf52006337c7e282e7208640cc9828a6501a6308c9724ceb99d605a479f528598aa3f147e74e83a66a4c9c7418ce91ab2379c9388fb5254621145fa8bf117e64ca462a8cb31e0640dc8848ddf17be3f1481980d32256383461982830cd2438299fc78309263db475c8c552222410c66f8c8d206629bc57687d3267e3f2a741ce831ab2379c9388fb51fb64cd46018bf117e62fdc9938eb91d824ca46f18dd1196634ec69a8f03250a40dc88492a31bbe2f7c95e9111261a410a95ec25519ea400c66f8a9120864c14703912b1d864af49728bc92322280c9998f5f114637da95ecc3325794a1667589291e7f337c79f90029d0731547e28fce9fb74cd46018bf7264e3b049948de724e237446ac8fb51fb63a0c9428df5206629940ef92e51b1e0954355910f1862346c6cb92a3165e33a46c88d99245e38c471e8e3f1eba4c144ae93109b2f4cd46018ce9261d363e99a8bf71d064c9c9428df52066299497281df0f06124c7b68fdb1ab2379c9388fb518063ae476093291ba234dc69d8d391a6a44448218cdf19d634f46c78d971b6a2cbc75f8e25186248ba75fd2fb1d7e3d8c06d81291f024c140b090b89beb31547e252859d063f6c756933518061bf42bf9313262d3a0e7418fcea5db4ca49768dd09fb735646f392711f6a4cd46018bf3264e32cc7818fdb250a377c6fa933517ee4cf46ac8de724e23ed47ed9327256633d466f8c0304aa1aac942932525ca2fcc7818cb31bbe443c75c8ec1196a33dc99a8bf7267a35646f392711f6a3f6c99392b319ea337c6019285264a4b945f98f031966377c7568eb91d82073c0a08fe119f24c3c97e8f87231a2f240a190de99ef4b0c9018cf7261d37d681981df01a63b7c95152c3a0862f345ef8d371a6a4a8c422819119f64ccc06d91911f024b0c85c4cfb9d8618cc8958e0f1bed4b0e61e8b4521c24b0c7ae4cf799be410c5e68ec11ba233dc67d8a1722ba2f248c880ab266637d43198dd7130a37da8c6d2a3032221145fb8cf519be05047f08eb904aa1aac6988d2d187a443c69b8d391a6a34743858e5f21f20734162918d1f021afc85c8ea7168a4b047ae4e5f97be3a748704cf99a6e34e469a8ca919f633e472f5325a66a2fcc9938cb31e06377c61e92bd25454a169949284a5ef3d9488352b38f06124c6ac8de724e23ed45f88bf317ee3b049948cb31e0644448218cdf19d634f469f8d8f1b2e4c0481b8db52212377c996903303be034c76f532d97be30f459788451eda3ae49968bdf22223ae46f39271039e05047c38fcb0e163e7477d849b21fe3b4c959532d9d7e3bf441d90ff1da64ac27edcc551f894af65ef884517ea2fcc6598ca908a643843348eb71c1a448a99ecc551f8a3f3a76fcb2f187a2f7c76f922ea32334dc69a8ca923214cd66d7932719c24ca45ca91fb266a374465a92b91eb24cf495e8fdb19c24ca45ca91fb266a4af47e781e926593f6e8198a651f9e35646f392711f6a4a8c0c8828b1e323ae47608de325ca3f6c95e8fcf26193f6e821911104aa1aac801910f02d20b9c81b91fd17f64bf47ed904322220954355910f1ab2379c9388fb525461b6c7c392f71a4a3a143d39324a5ef48c47ae4fdb979a3f6c66992f71eb94af662a8fc4a67b4cf47e78dd119c235646f392711f6a4a8c5978ead26522e54993932d2066077c95e932703be4ca45ca8ce123f64cd46e88f1904ca309481b52bda3fa38fc618922ea65b4ca45ca8ce123f64cd437e857f26264c5a73bcefd10754cf662a8fc4a66b374465a9327266a361467092b91e323ae47608de724e2378c6ac8fb526524a8c422933d1f9e39dc99e8fcf22224c348214e7784aa33d46d786ab2006337c8218e77221e3f3c6ac8de724e23ed495193291b0a4c9c75c8ec1039e0b1c53792e5206624a45488465206e2f240048d2d25fa3e1c69392211d0a3d7461c932c9cef2f3473b8d191b0a30cc8218bcd221e35646f392711f6a4a8c0c8828b108a4ca49938eb91d8237446598d3b1a6a32a44948a9108ca40dc9828bfb02b234b497e90e117d24af475c8de724e2153c1e792ff1f0e3d746be8e69266d4af69728bc90012280c9108e711ce638c486b92bd1c1637da73bd03312fa2bb43e992e51fc233a497e90371f0e42fc5e48143215542fe6be8d991b2234bc6748d2d1a3230cc69d8d391a6a42fc8108be9266e284c73a8e7701b646fc7d787a521ae48ca85fce870e16346469b8d4f1a76)))) (q (q (q (ReplayFast.packedGroup 6 0x36048df9248993f327c65091349cef39dc86452c39d0a3b92976d01f1ef14bd66198df582b2438299ec64b125e4c828dacdd1196a4ae4901915d1cc6335446991b505c24bba99acde724e2356499a933d1bea300c97a8fb525460a2c976930d2586381c8518df517ee4bd46f18d591bce49c47da8fbf25fa3e1c62a8fc5267a4bb498681e9206633ac6c1933525460a2c60192c31c0e2f247ae8e851cd24bec61a8d25137a389c97c8cf51e5e337c2479043179a334c87d8df5267a300c97a92ed261a4b0c7038d591bce49c47da92a318aa3f140f4903325f62fdc67a8cdf20862f347df92fd1f0e33ac71392f91e5e2ab499a8eb90f9e42944679264a1f74cdc616908b20f6177476490fb25c933ae2f4844b1e5d4bb66f392711ab237d47da92a305164cd49768e0725954bb67df8de724e235646fa92fd1f0e30fc7da92a3165e31547e28c03267a4bb4819918d1b7a48b471381391e5e4be60708c7b228d378e97a8fbf1bea300c5fb933d266a378c98792f90afe33ac7038e3f1aaa36246cb893f23b24b2a6d6c8e91f0d355662a8d55206636dc6d652f598aa3f147e74fbf9bea2fdc99e93351bce49c46ac8fbf25ea381c7da92a305164acc79f8d591bce49c47da92a3051637d497a8e07266a38fc8034f3fa61a3cfc85f8e4721453cfe79f904319ea337a959d3351bea4bd47038d591bce49c47da92a3051631547df8fc5267a4bec81981e925964c3297acdf51f7e300c99e8de724e231546ac92ed25864c347da8fc5254640cc597918d186248bc9168e271c4a04e46c88d991dba4bd27edccf524c93efe62a8fc51f9d4b0e9948dd102d20b9c9824df5a67a4cd49948b951bce49c46e88c55196a35646fa8ce125723c647da8fc525460a2c55689bd08424b0c8198fbf261a34940b482e71b5e40dc8fe8fdb1b063d747348e85256633d466f90431b22366497e8f8719ee33e497287a7264a2f3461a8cd30b464cdc9118c2d1d9227b483d848f1dba3b648008e471c9a436a992ccf70db64c9267cc5dd214a305c6f04cf78bd2112c6f65325a14a420c394876d1bd94ace99a8dd1196a338495c8d591bce49c47da92a305164ca478c933d1bea3efc9868169206e2e5417391fd1fb636bc6c18f5d17f62fe461192e5250a4ccc1418e092146391c85f8cf51baa3cfa85fc0a9036e0edc9844d83a21e1aac67a8d829fb72fec5fc8bc91bc238247ed4c238a3a34947428c229e7f34b46928bcd19a61e4c6be903d266e0b847378f3ea6672fec5fc828b250a4c5c1414fbf98aa37446708fc5258640cc78c8ce91ab2379c9388fb525462cbc9949037231a30926c4cde724e235641ee88e90c863622611c7a718454b0e6e88ce11ab2379c9388fb525462cbc99e92ed1bea07a498693291e3215fc6519036a6770d746145265a4ca3f8287dc7a72445464e0c1919d0e96429484187290eda3f7a6facc551f8a3f3a991cd371a7202f49914d97986238fc917503d99a634e469a879320794cf6674933d18062fc45fb8d971bea4cd49948de724e237446ac9037221236145ef8c331f6a4a8c422828b263a3ae48c98d9726524cf45f89037221236146198d591bce49c47da92a3108a4c7462a8df51f8a2f7c5fb90fb152240cc57687d319ea337c8218fe125fa2f347c3933b21c143ee6cb9329267a2fc481b91091b0a30cc6ac8de724e23ed49518845263a3ae462a8df51f8a300c5fb930d21f6365c994933d17e240dc8848d85186632d46e88ee71f0a35646f392711f6a4a8c422931d1d722f7c5fb8df50d9a4b0c5fb904319ea337a961d111179a095467a86ab19be443c67d92c325fa4b941e7835321c23e1c7f08e9d1f7d43ee854903302862bb48df902921f636446cc933325e23b0c76f5193a60a381c851912b259638c4761930d1a32464c8218cf519bd464e99982e11fa2464c69690ab9ede42aa99dcbdf17ea2fcc74e86691f7e0a0c761932b9c1a44aa99ecce91b1e361461993352652379c9388dd11ab2338478c903702b23ed4951933d1ba233846ac8de724e23ed4951884518aa37d47e293291e3240dc6d7932b1b2e363c6c28c331a7234d4548903326763ae44be8aed0fa633d49728cdf20863f846cc92fd179a3e1c6be870b217e2d6c8108be914261da477d918520b23e7299ece8326094cee6ac8de724e23ed4951884518664302741cbfb17f221141458e8321c14cae674932b1bea4c346c793291ba232d467092b91e3236bc81b8d851ab2379c9388fb51d7237d467a8cdf2086444412a86ab221e4bf499d518d9b223664978532d9afa4ba275fcb5b20b14cae6748d8f1b0a30cc9948de724e237446ac8ce11e3240dc7da92a3108a43026cbcce91b2d3d8e70788a32255365e6cb8be718062fd45f88bf31bea4ca46f392711ba231546ac9037221236147da8fc5254621147b18d9717e232d46e88ee71f0a35646f392711f6a4a8c1459329206e44246c28c031bea4cd49958ebf17ee0b1c9728c551f8a29bc81981cf1ab2379c9388fb525461b34996918d25fa3e1a75fd3051c0e4b2a7b1d30d1ec629bc8198a91260a381c98a89a922460a0c6198ebe9ec735646f392711f6a4a8c4228c3326393afe334901aa65b2fdc3c184931ab244448218cdf1a7a34fc980932c9b2f33a46cb53118b063f526cbcdf51b1e36145f093352652) (ReplayFast.packedGroup 6 0x33ec9a28227058e4c549ac915d1d0e36064978f0aa68b35f467c8d27266a34e469a93451f6d3a4667c9335268d335667c8d27266a33544698e9105c236027d7d3031b0a35646f392711f6a3ebc9518eb9108a4d546ea93291b1e2fc481b91091b0a050467a8c3319f234649aa93351a6e34e4932870b1a5a487c00490291cbe43e26c7cd8f1b0a33849aa8dd517c24ca46e88f1925ea40da7d7d3551baa379c9388d59039e4bf47c34c4d841e025c89c5303a65244249818d8e9897312c62682aca64b4ca45f88faf264933e667c936b1ab2379c9388fb526aa4c3461892a3231a2cbc917922d1c4e389409c92f31e5d33e66748cf89dbf0ddc6ca4cf9a6d62fc46ac8de724e23ed49aa930d18623384724932918aa4c3c81b91091f8a4a8c8198b2f19f236145ef8edf26aa401c6ea930d26d635646f392711f6a338498792a3108a4ca45f89037221233e498e8eb91a7234d45fb8d8517be33ec7db8efd1076226c7b28769230a4bf499a8ed326ee39dc87e8f870a9634746be900d25d248e276fd22f245a3b7c7118139029644f464d8f2e99f335646f392711f6a4a8c597935526d62fdc6c190071baa4c3461893351ba2334c1cc8cf91ab24d5497e8de724e23ed48038dd5261a4cd4769937725ee3e1a67ccd97245e48b48ae8cf902721aac76b8f2ea6d735646f392711f6a31547e292a325fa2cbc9b5903319d24cc29b5cce926d63ae46e88ce1196a4ae49518b2f108a4ca45ca91fb1e324d548038dd5261a30c499a8de724e236bc81b93691b0627cc6128f87244a3b4c68e8d7d1c7a4bdc7ae8d851cd24bd45f49336a6df34f469f90fc9bab33d46ea536b9ba2338465a92b926522e548fd8f1919d24a8c5978845200e4d5498693352652379c9388daf206e4da46c18c251f0e3b4c9b592f726de3612803d0071ab2379c93892a31f69413e5f38c31245e48b47138e250272413c8968fdf19024522779ccd326aa34ec69a9265064a42048528ec30b063b0498c8ef2a00f2cbc8038d591bce49c47da9355261a30c472592fb1c4a46349174e4b9ab2379c9388fb5200e2cbc6749330a0a341446ca53319ba2338478c9355261a4ca481b918d1849401e8038d591bce49c49518fb4a00f4d54803930d187e31f45978d591bce49c47da933126ee48bc9168e4b02723cba998cb2f19c2374478c8ce926d34d549869329206e4ddc6125007a00e3ae46ac8de724e23ed462a93691f8a4bf48198f87266233a486f8f4126aa2fdc6748d83261a30c45978ce1266a4ca46e88e2b1e5e04e49ab8bff245a3d747188e3f1da64d9c98250df9ab2379c9388fb526aa4cc45f8930d1862211499490372212437c9ac935517ee360c5978ce1261a4ca46e88e2b1a3a3cbc9ab8bff1eba38c471f933d26094da66708ce9261d4cc675c8ce126522e546e88f1923f64cc46c28ce926aa4c346188b2f19c24cd49948dd11b5e40dc6c189f31946309491293051da638c471e8f5d1e824d9e4ae8d291a164d9c9b49218a66333a49948ce11ba23c649aa930d266240da803cd591bce49c47da90072545392e3808be71c4e3894725912ea6f338fc9125007a00e35646f392711f6a33a44de8b2f26aa4c3461f8c7d19c239249948dd126ee3094916922f211640dc7118a011e322f9c89e5377846e261c7975007a00e35646f3927125463ed29bac8a31c1e459a803cce9200d4d8669b8d3526c14dce7769218a00f35646f392711f6a31547e292fd2066401c7c353718a9648e298ecd85187a4c7267ccf591c6238d471e8cf919c94dbe9aa930d187a43029b6ce8b2679401e7a09355261a30c4670930f1b5e360c6e89329165e064442293351a3a4dac81b91091e324c9471588b51e5e04e49ab8bff245a3d747188e411c7e3b4c98290071a164d9c90a823b1b2236a267dcd3d19be33ea9b5cd1d26aa4c346188b2f03222114670933526522e546e88bf113e6328c61291fb244a47f47698e3d1eba43046c288b5200e342c9b3901726d3278431e910720a243b29b3cd1d1e7a3bfc1bb800f1db637048834dd5979a36bc6ea51698eda45a26aacd5526b14d962d192229ddf1e9c7775363846e261c7ef5361925e42e29afd1d921414d7614480f924ca4d649adc82d202544d67248845165e41dc53b890b22694d666d792e4a67b2d1499e5357986e38f45ff535598aa3f147e753539cde3452983c2bd20493f967f2873b0d824c1a9a8cc2f26254d3e4678edca69b0c94840534b919e42929a4d1fb1b093d2e87c8f4b1dc94d1e68c8d391a6a35f4509934585c2226c7e88f65243e238c88351919eda46448884bc99a6e34d468e8d7d17914d0e80e90eaa5ef34746be8793207a3bdc44d833525ed4d06617923a9a83247483b4fafa06e4422705c76d19022dfc72691469cef34e469a8e771f6d437e6c282c726493d8e5f38f62a64b3614619931c9c572f9c6188c43165e1c04640912b1c56389489e814b24494c7698e8d8499f33d744ae82c92011401e618895d1eba38f479fd2c1018e4892959ce5118fa141c3ed91469fc72a847f14db7937a06447a282cd247936264978d5587563bba87dcd29264602f40e68ef521dd378e6f18fe4979311546ca8f6b21653a467e88e911ce23b927dfcc7902a63d126f1c4cb0b8a4c1a650d22514ee438289ad2251c4644f2924ccd511a6)) (q (ReplayFast.packedGroup 6 0x47f27ecccf91a4a4cd47fd8ddb21da3b046898335214a3b4c8835331a06e3c645f98bf516264bec98a8e251c1a4c141418e87266200244018f831fb233e474393551b5e360c98793351a76420c76993671eba30bc0f392289fb34d6461183ab1eba3f647649340a663349469690249cbf2fc49aa8aad19f24dac6928d591bce49c47da933526522e546e8900d1da642fc7058f2f0e52429472f8ec1014e4d648fe8e87075640947fd85490a1e3bd48764e839ab24d5467092fd1ba24ca497489bd155a22f49b58de724e23ed474187930f9e168c7c38fdb26b233ac9988f19206e0c9485290810eda2a6c797806b20d23ca2741cd5926aa338498792fd1b5e360c6e8932925d226f40c8936b1bce49c47da8cf9266a32a47418c7d19d64bda741cf870d2214747ed93591d06200c5d691af1bfa34ec84f90371e322fcc5fa8b1325f64c547098e251c1a4c141418e8708c643f47ae895d24be499a741d35526d614749ac8ce125d22ab467c8d251ab2379c9388fb5266a4ca46e88e8317e22ab467c936b1a4a35646f392711f6a4d5499a9329172a3744348851d1fb64d64192933323fa3b547699265217d3a0e81b8f1916264c549828e831da941a63ef9068a66333ac63e8aad16264bec8408e2d119e49e479750fd985e1994820509f955a22f46ac8de724e23ed4192909f0eda3cbc352933ea0931d7c8244d3b9d8e3b0431f8cf522a23bc469d8d35214e3d7c6c89210a1cf390c61d84e724554c1e73e9306a5ef30d45b1908aa6672b4c99952e99e8231549aa8ce1261e3f148198d5925fa36bc6c18dd1265226f467c936b1a4a379c9388e231f0e31f461a935d19264ba40048f8320524bdc67c936b1a4a4c3c9aa8daf1b06356497e8de724e23e1c7da89bd19264ba440193351fa216746cc8d91081e46145d68dfd22a23bc40049029186a064469b8d3921ce350c86490fd125e0ee41c1935924724c2457d80bd21f23b2c7a252f7a60a3f247a28ec9202648c49ac92f71eb93b5e7219228a6e343249b890fca5ef1e9c7ec4fc99a6e34e4765882d1fb602f487c50e799f23a1c9b58d591bce49c47da9355266a09bc6778e65216a439c984895d26b24c947ae4c93986a3b4c5b1908aa5d333e499a8d2d243d4d7661a8cf526b9388e9aa930f1b5e360c0c8936b1ab2379c9388fb519f24cd49948dd1116a2d5c806800910062eb42078fd1205237f46fc91850b3a4c8c7118cf916ae4dac45a8dd1265206446ac8de724e23ed499a8f6325d24c1498a90151d863cbc86490fd19264dc2711cf19206e4dbc6c88d991c464cd445a8cf916ae36646c8915125d23af46a18fc921fa0ee491c4e23a60a48c47ae8c231d0a4d649998ec111ca1324853930904763a6485652e99de233e45ab88b5261e3d649aa8daf1b064cd474393671eba4ba4888825519ea1aac8538d9904de399486690cf2472407c0298ce4a5d31e0c2498d3b1a6a410c6ee8cdf04de34f47af500d9a4a34b490f533f819e21640bd908ca64b3914445922aa6d733a46ac8de724e23ed4951884519f24dac9929355260636145378d1918662bb47ed8dd50fa63ae476393351bce49c46ac8d371a7234d40c88ce11b5e360c99f825525fa1aac7c38d7d0e1634b48068de3261d40368128009237e40a450990f917d23a74870530399d24c0a992cce926494dde05390a2a63b2b4c85150079c1a1844979ce05226133ee20790249f8f1c2c7ed4d3f8532375a992cd591bce49c47da93291ba24c0c6c28c3319c24c945ef92a31e32211486090369f5f17a42258fde9d073b4c85f8739210539de0c6864b1b29499639c90a4a64b4c0c6c293291ba24a8c4229325248a4a9266aca232119397e39c8a7921494dae6748c5526d63f14819536b9ab2379c9388fb525464dac9aa93031b0a397c75c8cf91bce49c46ac8d391a6a21140c88cd524ca33549818d851cbe379c9388d59039e4bf47c352659a3233846d7930f25fa3e1c1e7935924ca1ec473b930f1b5e30cc0c88eb919f24ca46e88bdf08ae3c6481b8e8321ce1a2c7d78d3d1a7e3f1a73bce7719f63edc8df8cf51f5d39de9948dd11e324bd481b5265a6aa3ae46708daf19f2346414593352652374469c8d3524ca39dc9328ce11ba24ca44228f1925ea40da7d7c00926aa360c67c933519be410c6969111204a09543558de2a1cf34dc6a78d351a963e0c8e590b31ff60dbc8734de39eb23a1473e8f5d203e3392932ceb919c24c3c6d78dd1265233e468c8c33266a34dc69a8bdf08ae3c6481b92651d063b24859850f1fa234b490f4cd5a6d6397c67c8b5719a94dae72f8c5526d64d549818d851baa073c67c8de724e235646f18faea6d73f148194de39bc62d5c7c34e5f99d235646f392711f6a4a8c9818d8518664ca46e88845264a338478c90c1206d363e7f68d949cef33ec7db8e7705c23b044978fd1260a3b947038e312145499642292f502b22fec5fc8cf91a324d546c181911d724cd469b8d3517ba0a0c7418d2d243e00247c190b31ff60dbc7ae934583ce48f2741cbf126522e546e88ec1125e3a0c8fe4cd59d724d549818d8519f24ca46e88c5519aa35f44228eb9260636149a28eb9260636140a08cf526aa33e4693933524ca34b490f80091e6a1c2c88353459d2230cc0ac8be921c1335681b8fc5206633546d78f1917be) (ReplayFast.packedGroup 6 0x4dac75293291bce49c46e88ee7196a35646be89471cc6251c9b58ea52652379c9388dd11ab22ff45f8853f1b0646d49868d3316ae349c6708fb5260a4a8c76a88450012103c7e891850b3a34c46cc93351f2636249ac4e63a06e3e148ae8fb5254606447318daf1e32360c5f98bf5180e12f49868d3316ae349c76a8009081e3f4479a91850b3a36548838ec91a6236446cc933519f235646f392711f6a4a8c4228be1058e41bc8bf828314163f1a67cd35926da1154989cf5d26264c22731d36b1d4a398a99ac9471afa3cd48838c391eba1c2c734937108f6473a924cc551f8a3f3a731ce632491439e9b593291ba2439c9818d850e6618dc81b8ce11e313a4645e8a4320ea0b3484650e7a65237448738e91260636145f093351bce49c46e88ee718aa32d46ac8cf926b24cc47488cf926b24c0c6c28c33266a4dac9948dd118aa34747e28f93206e312c65a8dd11dce30cc68e8f931f0a35646f392711f6a4a8c0c8936b1d4a34dc69a936d125e35549868e8716ae3b940048f8321663b2422a8daf1b0636446cc92ff1eb9312e819886319c23c62998d2fd1f6a3f147c392a3039e21149988c331e454cc67c2933117c2073c6ac8de724e23ed4951852118fa312c6c189bd18664dac7528d371a6a24bc6aa930d1a32324c76a80091f064d848598b451d9236da6aad36b26524abc6e84f939ab2379c9388fb52546064462a8fc526d63a9469b8d3517fa236429f8ce11b0640cc986930f26da2d5c4978f5d1daa00247c190b31b223664764845525ff4c4c9844cf9a60636146198be11bce49c46ac82c719f23a449818d85058e30cc5f0933526d63a949948de724e2374462a8d591a6e34e468e8fb51f8a4a8c4228d89206e41bc74e891d1fb61c2c87c81cd1fa24bfc9b58dd1097a338478c52ffa61a3b545ab8ce12066218c78c4e9198aa3f147e74d8997c20b1c79153539f9648c648e906e9def192c5a29222a66b4cd462a8fc51f9d4cd69818d8517c23ae46f3927118aa356499a935925fa3ed47e292a31dee35646f392711f6a4a8c4228c331d7201f47ed891d20dd3bde7c393311ab2379c9388fb5254621146198eb916ea3f6c48e906ea1cf33849825331a66240ca99acc3317c23ae46f392711ab233e46198be11d724dac9948de724e2374462a8d59266a30cc5f08eb91bce49c46ac8f23108a4a8c7da5335a06e3f147da92a3108a41bc48e8fdb108240cc4318ce11e3133e697e8fb51f0e4a8c63e8b3b108a26f47a285e720dd33ae48a92ef98fe494a7e4caa1207b320428384c29c470df48954db79b6e3d72974c24f24794dae674936aa6ab257490a536ba6d635646f392711f6a4d549948dd125d2388c6708daf261e360c95192fd032226f481e8f87186a3f249ac92ef1eba33ac9aa8dd519a633e4692933521cd33ae6759304a1cf3a1c1d590e6a07b4d546ea8cd319f234946999335207a35f444d91bf1dee48c41eb935299d7390c6344e239c464d549748dd526d635646f392711f6a3ae43c987cf0b463f6c9ac92a325fa26f47c3882d167633ac7944e23a6d64d549748dd519a633e46928d591bce49c47da93352652374462a8e2319c236bc9878d831f8a4a8c97e9033032226f46c493551baa33e45ab8e909b133e1c7e493591b124c149778f5d00964bfa977d3551baa334c67c8d25266a3a143d390e79bb640749184fc9a6aa36bc6c1930f19f24ca46e88b3b1f9248c47428e871eba439c9825231801233e469293351a5a40927e4cc3526aa37546698cf91a4a4cd469c8d35203a46fc81490ef14263f2405e8c2d1fb623fc7a24e2398aa0e647e29032a5d34dac6ac8de724e23ed467c93552652374462a92e919c236bc9878d831f8a4a8c97e8e2320661b6c26e8f8726b2308c7ae923126aa4ba462a8fc51c4640cc32c8fdb1ab24bf46f392710db63e1c75c8cf926d6349499a8e8725de40a499152ef801234b48125231a4624c12711cd591bce49c47da8ce1261e4a8c0c8935525fa36bc6c192e91d7233e49b58d25266a4ca46e88e231f0e21f44fb93591fb6403c98292ef26aa4ba46ac92fd1bce49c47118f8713ee3f6c43e93591d7233e49b58d25266a1e9c7c98009203a35527c9ccf926d6349474293351a5a4092977cf5d1c8630ec634500f875624bc7fd850f1dea355605e90ec9c4735646f392711f6a33849518f411c453a0e7d791a121154ba66ac8de724e23ed49518d591bce49c47da92e925fa3a0c7c3933199d631f44de8c3516c6422a741ce8319c24ba47638aad19f24dac6928d591bce49c47da8d33266a32a49988cd31afa35540048803201e40748df8f3523823bc48a88f2125de3b0c6988d91239e48cc7348f931d823e9c8418f2f1da6382c6ca93090f7633bc72d4d55a6d64cc46698e8319c24ba45568cf91a4a35646f392711f6a4d5499a93291ba23554998936b19a63a0c9748aad19f2349499a90fb1cbe4dac7698cf51de5397e696921e9aab40dc78c8b13262a4c1476a8ed3217e420c76087391aa94cc6741935519c236bc6c1930f1ba24ca49748aad03224dac67c933526623a0c9aa8ce1261e36bc6c18dd126524ba4556936b19f22e545f88e5f0012407479a8f8320524c8c7ed83251fb24d549b58e8325d2338472f800920524c8c7ed88031a76427a7ecd35918463d747ec92310756))) (q (q (ReplayFast.packedGroup 6 0x34647438d3322121f1c41a8b6b2336327c6fb8e6525263de480f91ff0f420f4c76a82d709e23fa48c791c3239a103c533817110da2e447b79221197a337c0dd81751bae421c8358fe10586450a65ed0cb197a32dc35f924b0e16182484391d11d3239ac8ab524b9fc2486c8358dd72186137c8e88f491d36028c9255335a1c23c8c7928ea5182230341a990251fc200245d682c31f56470c5e8924523fe362480f8a891c6e064451a818b254645bc64f8eab1bee386c73292cf266a47b465d91431fa54cd668c8d2d1d0e40945d68dfd0012470c7d583531fc20b0c5ee8d31216a37946628f530d7e407c639818b04de327c6fb4d899ef21b747a952458f423b52639c97d06a60f3c8f48fe10e164a2a835d17722ea05641a98299012e42348358c731f454a4e7328bd9252634647438d331cd21b74873881522ae3a6c62d8cd8993f38447f7534799c247ea7a5cc3322122f4c7d98f17221a3d6447d8f4b1a5a33846978d9d1b5e373c7d892e51e9e4d1c67f926b24e637cc9578f19254640dc597815913e630949b7922525fa3b4c8ff8e311c7a3de45a28d171b7e107c79e8fe906ee3d1c73b8ea11f0e327c67c534799c2373c7a7910d1eb22f646198e9f1b9232bc94792dd25264ca429f89f318a637649a38bdd034e3de47458d170dba439c20f8f3d1fd2143c970936f0726371c9228eb91b1224bc6cd93349b13345c36e90e71f5625bc77f89f91e7a143c40a91511dfa453474581a71b2233846d090a91fce48cc6c44cf9846e3cba6c4d3350e4200a47db905f02a23ad299acd170dba439c40a8d9d1b42316c66c4dad9b5a49d273bcd7d1ced3c360a882c323153d2e5e98fb3221a3d6447d8bd91e2e30cc67a8dc9195e44247a58bd31e2e3ecc5b68bdd194e44347ac8c33253a4b747a781590a7e43847ce88351ef246747458d170dba4dbc7a98f0d25c13d2e6ec8daf26523ec466f8d311a5633846ce928f255e3c6467e92731be640dc9518159108a2cbc87090c1184a4bf45f48eb906a60f3c7698fe11f0e35f468e932d22aa19ca731cd17149e1b746df50e7949e36fa5e4c41322454c4e5a29268a6db399413790b49fdf104c8b251438e161afa924c91d24914d26870907f1d3a2a0c1e786bf1fc21c2c7c34f9d98664d1c53b80c721c24b5c8228072a58f19a4870506397be2fcc619884520c64b1c870536f9c6a41e2831ce0d1c2a2f7c6218c33108a44ac89190e120fe325c2098807121625f41e79235227a418c21a4ed587a63d1a649c8451a0633f46a88cff194e35347598d191d0e34cc8868bd91ef2484c7e38c931d6e401475c8353079e3f849968f8699273acc9008c9322ae384476a4c939d664804891915708263b527e3cb570f62370a76acdf70c6609bc74c90c9128e370a9a3cbdd1c7a30cc912839323c6371c96252019c26399489184131bed4346867837321a1442e1b0918aa11f423c8ab4dcf9b9e442c9008f1924d53e4e91290b39032489a604c85f1a363a2c80c4d85a03e47fa6f3cd1b1c6238f47838f78a6534a4c78f504ba526412a884cbcd208633d46d78cdea36b46d46709108a36b46d49b58ea52652379c9388dd118aa35646c28c551f8a3f3a6c2d3031baa36146708daf261e4c146c18fc525fa30246ac8de724e23ed495192fd18aa3f146c18dd526d63a9429f88d9261a40cc68c8e8721664dac29f930d1a3231547e288d9206635646f392711f6a4a8c4228c331baa3a946be894716ae3e4c9a38ed526b22fa40048f231e6a0d4c7e39106a1673e1c859936b0a7e4c3468c88d9206630346078bfb17f226f44228c331baa3a9459d83cf1e4a3c8c1418c2719263d1476a8ecb105a0b340048fd11fb641d4814859d12f216cc9b793491f39302681b8f191812218c25e9033261a346474391431d0e34646ac8de724e23ed49518191186637549b58ea51a7234d46be894716ae3fbc76a8009237e3cd47db8d95220e14e4764870b1fb624749b68d591bce49c47da92a3108a49229b6d359125e4db45e49312a2873e1c8598d191ab2379c9388fb5254626f44228c331baa4dac7528d371a722cec1e7906f1d3a179c48e88851e8a3ca47ed8c7b1da625e47978ed5193a00247e89143205216740cd90f726de4d22924c35320dd42ce9ac8a372166143c7e88d2d204942ce4978d591bce49c47da92a3032230cc69b8d3526c242cc5a28ec91eba17ec91e534988ea375a8dad1b519c244269b593291ba244249b59329172a2fc431b9348a21340dc8848f190e6636128dad36b2652374462a93031b0a46d492493031b0a2f84873936b2652379c9388dd11dce32d46ac8e631e96439c92493031b0a398c5f08de724e2356497e8fb51f0e4a8c62081cf108a3c8a7a5d0371f0a457497e8f8718fa073c6708daf1e32360c5f98bf5180e12f49868e871e964d6451b8d591bce49c47da92a3137a2114620906f1a324cd4769908b18c6422299ace9d125e3a1c6ac8de724e23ed495189bd03224dac7528d371a6a3b9400491c31f063fec8598b451d923d747a28d2d1a6248f47658ea70d7d46d68da936b18aa23647e29032a36b40dc7e2903310c6338478c528180164a027a5cd591bce49c47da92a3137a21140e78c4118fa2f849b58ea51a6e34e459d906f22fe3d148448e9d05063b2c7698a0b1fb634644bc8f4a9cc7) (ReplayFast.packedGroup 6 0x3de47458d170dba293c6c48815083e3e4477e8f571fd24b8422f936f03060e4c2cd916f1b8e3814967916721c241fc7578ec31d3a2a0c442890b1d723edc35f8fe1208e0fcc64d91191d422cfc6dd8dd7151a3f7a99acf171d0e346499a8d191d0e32bc6e48bf5251e4ca46298e0d1c2a3d3c6ec910d1b3a36646c88d2f1b4234c46968bf71f62444c67a8cdf17be2fcc6218c3318e6211441a8b6b234e466c8b292cf1fde02e475791ed1bee39949498f79203e4c948ff87a107a6491416b84f11fd2470c778840f14ce05c48128f6f24423a947798ed322ce25f40708ec31fb236646c88ec1037605d48528dd7022e3e527ecd0cb21aa32dc74d8e990d7e3364288908698e734647438e0d1c2a3d3c8868d2f1a5a2fdc7d88bdf188630cc6398009175a3eac6fe8bd11b1249148ff901f0322062c9678fef1bee399472f8ea510c63bcc9b6826f1fb131ce68c8e871e9e44346978d311a5a2fdc7d88bdf186640947b78ea521c241fc74e8a83110a242c75c897d079e31cc7f091e9251635f46db8e5b0316407c91e91ff1d92491487d92eaa66b4b940d39335034e34647438e0d1c2a3d3c8868d2f1a5a2fdc7d88bdf188630cc7528863204a00245d68fab1f0637f45e88d89248a47fc80f8191031645949678eaf1de628dc4979068a66b4cd4422883516d6466c8b292cf22ce3abc974920f146e24bc5488f6f00122eb47c18dfd20d1483e5fb8fb106fa3bca974d161221a31146fb8c5f18c24a4c82392e91ef14cd66578dc917ea0954355910f252e3ecc94793291bb2069c68c8e8718a6383470a8f4f221a34bc6968bf71f622f7c6218c3321c241fc74e8a8312163ae47f092d3268247fc99a80091f563e0c6c4901f0322062c8b292cf22ce411c7578c9b18c2483c85c87d3125e3bca99aceb91a323a1c6578dc917ea0954355910f252e3ecc947932918a6383470a8dd9221a36746cc8d911b4234c46968bf71f622f7c6218c33204a3dbc9109335203e06440c59165259e459c8238c9b18c2483c3e98ef2a66b069c7bc8d891b6e1b7440a841f1e7a18243858f0d162a4564843802b1e713d2e6749109268e2f4c7a58fb3221a3d6447d93351ab631549358daf1a5a33846cc8df3254e373c78c92a31f8a3d3c81b92fd239205640c888451e9e33d46538daf19be32ac9398cfd1aa233fc6808d4d221a2f6468c8e871a6630cc6e48eb324964cc46258159108a33d46538daf19be32ac6818cfd1aa233fc8868bd91a323a1c6998c331b92492c75b93310012200c5d68fab17a246dc7b88f4701963a846eb92430b664aa47bc8db92426263c421915698973adc0048fd123fe2e5c0038fab2396167480f90751ef2290c2d992131fc2375c6258ea511b249d47e38979077211d486751c9a5ca05640c8884519ea329c6d78cab24d6340c6a88cff17b234647438dc9239200245d6840f1fa23eac79a8bd1236e46142ce93132506407c8ff8f711e8e032c7508dd724861dcc75d8191108a49cc68c8c3317ba3c8c81092f51d7249d475287b1219e48e49968d551f0d3aee75b804f25514726939926b19fa33fc6808ca717b23a1c6998c33204a3dbc9108ea524ea4bd486087d317d22f747c38eb71afa42fc88d8eff26264a0c72292bea66b2f4c7d9910d1eb23d2c96e8ce11b5e4a7499a92e5195e37247d98bd9251e4ca46298bdd1bb233d466f8fb11e9e36746cc8d911a5e36846988d2d221a44248e491ff1d7623dc0d38bdd1c2a444c6ce8d991b4234b468c8e8718663a9446c8c0d204a00245d68fab1bfa36247f3901f151238dc6fb8191146a062c8cd8e1122de20d48b28eab1b763c8c10b8e1b1d724b3c8f692e30dee13fc8fc91e91ea23ee44978f389d774bd475d88350dba466c9764ebb9e9e44246578cf519be37245ec932918a6376497291c923fe069c5ee8159221a34647438d3325ea20d45b58dc72336407c7bc8f531cd24a4c40a841f1e7a3bfc7d58df7229a3bf48a791510a1e2c545d68e111d7640947b7922122ca3abc7bd8cc7005617bc85e9157005227b49274f7ba30a3dec47b92e5034e33d466f8caf1e1a3f8475a921b20d643146268dd6a3b7318464d837d0fa631148ed920ca69334649398cff1a0241fc9a4897d1eae49d42078f6e9cef39dc7c352b1897a2cbc4228bdf17ea30cc83192b0a0d3413466390b8a6831e841e99245213f474c88c4fd999724332779d2e323d1397e5ef8c3321c241fc485897d1cb543ee79a82d69cb7383470a8c4322c6459c7f7904719df326c91a4db79ef2362436e841f1eae1afa97fc7d315da3e1c6c58fe09aab17ec025923c989730cc97a90c117d20f3c7ebcfd7239d4cc68128f6f1d4a49d44be90c0a49749cc68c8c3317ba3c9479190211f0e3ae41a992751fc23dbc5ab80091e6a4cb28a1cf490d7d47260d38bdd1a323a1c3d083d3248a0b5c2788fe9237e3e0c8e49151081e299c0b890251ede488475292f516d632f475a906b2196384c732916524663abc7db818d210e2f5466190bd0dd21f848e84bd5997a47348e186bf17aa0d847a4506b9c0228743b98e112466421c8b2818d1d5e3eda65ec15105862f5299accaf1b923ecc5ec928f2652314c5ee8e151b5e3ec48898dd919ea337c0ac8f4f1b3a36646c88d2f1b4234c4696910d1a323a1c619933517ba337c7a7910d17b2)) (q (ReplayFast.packedGroup 6 0x43d43048ff89a7f4b9487291ff1cee3c5c6188e351a7e43948ff90eb1d4a3e3a875c8f910be334c68d8d9d1a56368469890eb10162ecc0078fe91bfa419c73791551afe316c7fc5067985e2f8c7068e151a5e34b45fb8fb1188649148ff901f0322062c8228fef259e24fc6fb936f26da0aa47794d3f9b123de46db8815083e3bfc73486dd18123b2c00791551d4a416c6168d7f20f23ae43e78ff903060e4c2cd8fe11ade45d48bb8c29259e462c7d1890b167e34fc833513799d2457c7a58cf51b9232bc884934717a63ecc5ec910d1eb223ec89b8ca71a0233f46ad926b195649cc6ec8daf1b4e346c6698d2d1a5633846c88d991be63c64951903703224bf46318161075625749729283185e4c9479d93091e2e3a3c9964c639ab633d46558c551be63f1497e92a3137a06449358bd31f6644347ac88fb254e36646c88d2b1a5a44246698d1b1b5e49cc67e8d0118c6356c67a8cab18aa3f1497e92a3165e49ac7d9910d1eb223ec9538d2b1a5a334c9398cfd19fe34042d191c11e2e30c44f98db9185e4a8c5978d2b19a627cc71e9225244e3a947878bb322aa35f497f8f869b7336e494188151d1640248aa8ea50dfa35f46d6922c98c74b946498db9102a3bfc8aa800f185a35f47c38c3521a249d467b85dd2116318c844513797a63ecc5ec8dc9195e442489b8e871a3234b494792912652334c1738dd9204a217c47c9342a26f2f4c7d9910d1eb22f6467a8dc9195e442478b8c311a5a34c46d08d2b1b3a4b7494e928f1b5e2fe44f98f4f25224ca47d88cdf1a36334c6298dd910be23e489b8caf1b922f649948dd911f2217c6698d1b1f623d3c4f98bf91b3a36646c88d2f1a5636846988d2d1862443467a85a320b6202c5d9800f1eae3fa46fe8eff1f02379c6c48d6b248a47fc544901f032228d4822916f127e4dbc9138ea50652303473a8dbb125e2d6c3b98c9d23d2375c88a92e3113a32147ca5137a5ca44dc47c885f19a6346c4f98d2b1a6230c471e916d1cde3a048ff8a89203e064451a818b208a45bc49f936f244e3a9460690eb1d5636ec5d98e1f193a45548df8c2d1afe3d44403875f24b145b671e88f910be334c68d89f31b3234bc6988d2d186245b475292250726478c960901f1d4e47fc96292e0a2db38f447c885f1a3627cc6978d2d186243ac405800f1fd237f492291ff1512407c0c88a35031641148b6916f127e4dbc9138329181e30347558dbb1c3a32748df91e926da37dc7f78c1f18d608ca89bcf791b6e36247348e8b0dba302440a841f1dfe3e4475291551fd2003c6bf92e120b6336471a90790f9e35bc8ce8fe12232033c7508b3f226e025c6eb52f1a5e248ba73bc2e71cee43aa872ce8107a623e442f8cd31a3636646978d311a5a4b149224f8f9c7a30bc80f8f8f20f14cb68128009239e35f46aa8f86a1a3334c1cc86fd1bb5324e6698cf5195649cc67e8d0117a630bc99293091d1e3cec78b82e7204a002480e91cf1bb63c846168eb907323e1c93a8cf72481470666982e71e1e39de80e8e870012409297fc237130e3cba800ced9004640026d3cddf178a2f2c6d34f0f8b46376a9a1d34300114b169a082d7203a470c8e6905b1e0a1afc3e78d0f9ade3d228dfcd9d1b32364488a92e323f232147cb4d6b9eae39bc8aa8d7f19b22de41b086bf231635ac99a524f943a0c5c81751bb9f0237f48a88fe71cea46ec4979232a37737f47c08e751fce46ec3b98efd198a331c1f386bf20be1c849278cd9223a182468791bea377379473c906119b22de41b091baa37f3ad43384e75a16a413473a8cc5198e455435f90b71afe35ac66c50619afe1c8483053358c9a331c85b515fa2be456c5e98fb3221a3d6447d933517e2300c7c2930524d54cd67e6926b19c247f27a5cce919ea37248848f4b17ee2fc466f93351bd249ac7d98ee723ee46fc6ad8f4f17ee3ec462a8dff1be63f1497e92a3165e06444228d991a5a44349398d031aa233fc6538cf519be2f7c5f98c331b9212f4962936f1e1e3de48ff8eb91d16345c95892e5168a36e497f841f1e7a49d47f491890a1e0ddc4978f711e8e032c92189ed21760c5c6fb8e0f22560bac7978139245a3b4c4c38e76a37f3c5c8df8d191d0e356c5f8926b1dce47dc7a78bf71f6231546ff8df31f8a4bf49518191108a36646c88d2d24e6340c6a88cff194e35345ef8bf318663a7c75993491d4a218c81292750012200c5d6840f1fa23eac79a91c1239637f45e88df9230a16746498ea9203e4c9481f91ff26123dc47a383830f62032c85a90d11cf248e48568979265a43928dfd2e51a323a1c6ad8bf124d63b9c8fb8f4f17ee3ec462a8dff1be63f1497e92a30322366469692731a06354467f8c33237e3a94431902524ea00245d6840f1fa228dc4978fab1e6a2f448db91850b3a4c4c941901f23fe3dc47a380cb24861ec48689239265a35547c351bf9a323a1c4228cff1a02329c5fb8fb117be2fd45f98c43186641fc8708eb91d3a2a0c334890b1fc23adc70a8e0d224644f48958eaf1d86476c93a892f15223dbc0048fd1237e470c2ce8fb70d7e1fcc863533599ea2fdc66f8bdf17ea2fc46218c3304aa1aac8878dc9195e44246968d311b4234bc6ce92971f664a3c9948f5518a6376470a8e0d266a383470a8f4f221a33d45fb8cdf17be310c61984bd1f3a) (ReplayFast.packedGroup 6 0x36bc7d891131b9e3d3c5ec8d9d1a5636846988d2d221230bc8d28e43185e2f7431b92f5106a466c63451a5a096334c47c91a51d4a047c8338e6f1cfa47fc80f819123564a8c35d91bf23d20e64877880b1766086c7ab91551df230b46bf8d7d243e45647a88ed316f2314435f91ed1d964b8c7e9506791f2334c68c8d2d204a0024782901d23fe43bc80f8399032246fc8f451a59c8630bc68c8e09221a3d6496e8ce11b9e3d3c6d78fb11a5a44246f391ff1cfa42bc9728f051ede469453d919b18d146967218e0921462b4c8f48e43237e064463450e39ef23a148d691ff21c63a9431b904b19a60a9480c50e39d0a39a468c8e091b3a34ac6d08d3119261b8c6e38df52096334c783881522aa35fc62d9158a2c33c5c71f8c3113ae328c4f98d3f0726368c8ff91e31b8e3a846fa904b22c239fc6348f78a2c3346c1e98f4705ae3eac7838c691ef1477e7428cff1f623a940f48de124ea029c6c993089f4743bc9098df7017a3f1c3199370a34746ec9724d939d822b4c09492e51bee341618b85a30f4e361a88ccc3317ba056431b90e09beb30cc5ee8df4a35b3a1436e8e691a3236746978ce919c234ac6d08d311a5a46b474286dd1a3234bc6968143223227e28d6d1ad1d0a1b7468c8d2f1a5a002488c8baca35b42ac66988f91e0e205420f91551eae3fa46bf86bf1ee235b48ac50aba156409288ccfab17a249a465c8ed4a5c715bc83d51bfa37e32249714f0587a623e46698d991a5e34c46968009175a40748e191cd17a21afc76a8f71197235b482d8f050f9e3d22687c8b10f261f3c6879118a15f39f41e988f919a634646ce8d991a5e36846988d2d0b461ad482d880b001e086c7ab8fe923123be435f8ed51ee248845038d6d248646f451c8f38a4af2f045658e3f1c0e2fc496590f3157223945698beb24ae212a9b9ccd30b461e9c9b9905aa2d730c471f8da321e6031c53d919b2451326671c840d21e5396e422828b224641fc22990a2a3773a148dd4fef9c0e30c45658e3f17c63854621845f26de368c1c9859b127e38148b191671fde396c8ec923506ba093c8518c9914fe27ac8b588650b5e42ba8b5c72d22d53cfe617818b0b363cfa92bcbe31c2a2fcc621916322ce48d464c925722d531c663b8c709ae7334c68d85a30d6a416c4058bb31eae46048c3910b1e1a3bf46b98eb5235a34146bf8d7d0d7e45646c98f48a35b2f8c50986711d5e3b0c979510b96f2442a638cbe31c2a310c6388c85235a30a48d1862f226244942099234a33f2e0c79392059e7a48128bac83521d646749b7532d8dba345c619873317c638547038c4317ee4cb448e890b259245d45f18e0716d601cc8cf8e5aa2eb41fc72f897d110e428c22988e5224a38148d1843519de44c2996d32d0dba345c619873317c638547038bf518862fdc87087c7106a2dac039917522ee459c967916523b23e8c87990a31572477c07080d315a609647ef916125914cb636e8d1718661ccc5f18bc11c0e2fc45fb90eb21c224749648e5f110e212c996519fa3b24c728b0c17b20c9477e70a89b723be458c8b0919f246a326464b8c9b1c5e411c39688d106ba438c4f58a7f2349438e62290e318be42c28b9cc330e662f8c70a8e071886390c8b9901f0316466c8b0916722ca20d453d90e11cbe428c48589b720ce411a8b9ce4318661ccc5f18bc11c0e2fc487590e1110a48a451a919b22e629ec996506798c23112875ce0717e21f1c039917323b24cb295fcc2f1c864afa6afce39081a357a8ddd1bb24d143d67b780091f56416690c91bb86de484a927cd7d22a939d62d18d6b9d0a1e9c80451af9a0633fc65382bd1cfa4c1c5d691af17a2491e7b88f470196491a96cc48925b14be61528e85203136f65d58ef9260e47fa978cd7d210d4cb685190f315722faa82ac4ff20a94b2697292d30b764b249344c939c721834879500b82b227cc8054de79c86407c306919b14f643ca69fc9d70c1a368e71f8da3244944de0c8922a9e970954355910f19d2457c7a591371a7e3ecc6f492969a7f2fdc7d88bf1221237fc5e98d2d1a6234ac6c88d991b3a34fc6538cff19fa315493592731be64a2477392a31f8a346c66991f71e9e4bf46f381912212334c68d8bf71f6249cc67e8dff17a630bc6498161203e47fc79d8e81265a3c5a649cc2f137a2cbc0c8910919a6346c5fb8fb124e633f45e98c9325ca470478b8e3d25e230bc0c88d7d1f0e012c91d52f1a2aa2ecc78790d11d4a4bc493a4de7a5063a2c4ae9219102a3bfc8aa800f175a35f48688f8724ea379c6cc8d9119ee30d49518b2f1b7a0aa4713922d25f204e47974de79e2e0b9c8124d3f9b3a34ac6d08d311a5a37fc5e9910d19ea2fdc66f8bf517e2310c6e48caf22123d549478f4f25224ca468d8cd318a6376470a8be310be23e469f8caf1b922fd494793291bb223e442f8c5317c6383470a8cd31a362fc46ff8f551e9e36746978d2b1b4234c46968bd3221a2fdc7d88c0317e6310c2d191c120b63c5c4058bb3001e086c80e8c311fd23bfc7c08d891bce35ac92291ff08be2a2473a8ea50dfa489459783930b36478c967916720823b249278df706fa3bca73acd2d1a6236846958d9d1f0235ac6fe91511dfa461477d91811eae36646c88d2f1fce39d48dd892f16b62b6c52f905924663edc40d8eb51afe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8a761ce85051633fc68d8bf71f62381c89590a31d864b349b992e4a2e72f1c7d9910d20363d2c8fd8e0717ea2fdc6748ce11a5a3a8c6e48caf22124a749478f4f265237648b9901b195e37248fd8bf5178e3ecc94793291bb223e494e8f4f221a2f8c70a910919a6346c5fb8fb1222633d466f8f4b1c0e310c6ce8d2b1b4234c469691611cde39c47398e311d0a39f47bc91ff185e407c0c8818b233646ac9519165259e29ec35d91bf23da4354752809f1de60e648778bb30436455477c8c2d1afe35f490f90471ea23f4c769835d18be41ea86ace0717c6459475788f92212334c68d8bf71f62459c87990a31d863a8476089b71bee435450191cf1afe47447a88b79100e35cc9725161a03632bc6e491fb17ea2f1c7d9928f2652376447c929d1e9e44345f1910919a6346c5fb8fb11e96381c6cc8d2b1a6234b47519161203632bc6e491fb17ea2f1c7d9928f2652376447c8be31c2a44246698d1b17ee3ec47a58e07188636746958d311a5a30bc7218f8d1c8630bc94e8f4f1a3634b4884828b0322448c915901f23fe42bc78292e5204a27ac98e4f8da5463e347538b79197648a40c5919b259e29ec6f88e6b1afe473c8aa8009176640947b7905b1d4a3bcc2d1916321453e36617901b195e37248fd8bf5178e3ecc94793291bb223e494e8f4f17c638548848cd31a362fdc7d88c431a5a3d2c7c68ea5013e40940048f05203a47fc877901f0732062c9678ef29f1b3d2c7218c2f203632bc6e491fb17ea2f1c7d9928f2652376447c929d1e9e2f8c70a910919a6346c5fb8fb11c0e310c6968f8d1c8630bc68d8bf71f62381c6969109215e3c149728f6f18e23bcc56990a314f6466c6344f8da3fe407c0c5919b22ce45949678a7b1d8646fc75790f321463a846b992e5100e2b4c7a88ef31afe3e341cc881aa2c33de473482a522c21b748d68f0720324b948ff8815083e3bfc7c88ea51c7245547ab9187001e35fc35f905b1a1e3a84879828b0dc6381440391bf1ea145ce78b8acb186245cc6188acb1c7e23e45f18e151c0e310c5fb91091f1e3cfc8b591ff259e3a841e98d9f1ae629ec92b92e4a2e73de4152916125ca45cc73f91ff26de3fbc49f8ad325954afe62993291dce4a5c8fb8cff1bd2315493988371e9e3ecc8868dff1be64a8c7e2828b03222cbc4de92bf25fa3de495a8cff19a6346c5fb8fb11c0e3a8c7748e8524ee3a9404f91af1cea49d48ff92e5081a437496688e50c6637da93bce851dd23ec49398cfd19fe334c68d90f319323a848ff92771e8e30d47eb82d6a56b3c5c71f8acb18622ffc83c922f21e63cbc8ff8ea1004608dc73f8f4726124ad47c353499e2e38fc5658c3117fe48bc8958c971e5d3ba67428fb124e638e472391ff261249dc7748c351f0d4b367608ad3099249d4984839903d23dbc3d88fd10b3a43229b9ce851a36168c8dd9373102a02f48a68efd259949de7428fb124e633f467f8cd31a363a8c8d781e923be49d47508f4705ae3fa47d591cf081e484c8dd8c2d1afa488476492e51f0e3b4c93b52cba3b24b2a8b9c2a511f2334c68d8f0720323bfc00789f920b60e64878516395a64b9298ecea5214531c67218c2f17c638547038c43259e31c4443931ca03747ec5fa8bf31e963724657901b19ea47ec5fb8cdf1f622fc46ce8ce919c234b47a58ea3178e2f8c7d9910d1bfe458c6538cff18aa49ac6f992891dce4a8c7e28733186645cc8fb8845165e3de487092fd1a2e29dc9bc8f171d0a42ac9a48eff2345458e5e38fb323f62f8c70a8bc119ea2fdc66f8f4b1c0e2fd46218dc9195e4a3c994904b1bb21ccc6199163221a4a745fa928f209645cc7bc86dd1a2e3d3c5e38ce919c234b475191091d0a46b48ff8e3921563bfc9348cb9196e4cb28b1cf171c7e45d4870907f14ee242c9bc83930b3624fc7028c2922c6459c72f91d923b6326c91a501b96da314c99492971bd220dc7d98dff251237cc61986692546211480d529784aa1aac887928f252e3eca855c9f9175a42aa91ad0a3136e48d28b0ce690b46334c68d8d9d1a5636846988ca711f21b7482d8bb3001e455477f8d7f1e62076c8ac51fb99c247ec5e98fb3221a3d6447d8dcf1e9e33d46748daf19be2f646ce8d991b2234bc6968f4b1d463724657910922c2329c67f8c5524d637cc6ec8f19254e4a8c7e29037108a0a2c0c88b2f155a328c97e8f171a323adc68c926b1aa233fc6a68fb11c1244646ef8cd31cba34647d8927324d633fc7518e7d235e3a940f492751a0a3a8c6178e432456428c78d8ec900963b040538df71f0e4c2474c8d7d0f260edc79b4d05a506341472393091dd23e1c67b8d931bc23a8460b8f47214a0b5c2ee8fab2345341675190a31e363b0456980a71bee4b9468293089cbb47fc71c901f192640449418ea5023e3a148128e7524ea00242078fd125ca0e6480e8fab239646142ce88e51f453ade75b836903e24afc9418e5d19a6477c8d78e7523fe4b945cb895720e939767428d9d1f624bf49398cfd19fe329c6958d311a5a3a8c9448e5d186618dc97a90c117d245546be8f870fa60f3c93a90f525c9458667091fb17a63ecc8868f591b9e3d3c5ec8d2f1a5a3d2c6e48caf25ba4a3c9948c531bb238248b0928f221a3d6496e8ce11b9e3d3c5ec8ea3221234648718d19251e44347ac92dd19c2) (ReplayFast.packedGroup 6 0x37dc7008f5120fe399474d90b91cd635cc2878f171d0e4662996d16523c2062c2c8901f1fee47fc74087a1265a2f9c70691e1169a069c9518d9d1b4234b470a8bf71f62444c6218d0714de073c979863b1de63a9489f892f18ee41348f683c51fa63be469390249a0f46fc9518d9d1b2234bc6958da11a5a2fdc7d8911317ce310c83f8ea510c6302c7798f990b8224bc68391ed18fa31fc73c8fd31ea22634815532d9e2e12f4979907ea5974b2c7068be7106a2dac8cd91a322ca407c6fb8e011d5e47fc7328e8126594b2e9188fe125a60b0c96591650316407c89c91fea2f7062c64451399d024d02965cc331c2a2f1c5fb8fb117ce300c6218eaf001610b46fb8e011ea239ac74d90eb1e2e12f471e90e112164b2a875ce651b2234bc6958d2d1d0e346473d9031175a0ea47b792109b8f30cc7068e1517ce310c3998e431b8e390c5e0883521d6466c80f4dc7a1c22214485922925963ade8b2818aa5e738345f38227174e4bca95ad2b52222435482151dd87ba190c7ef4ff59c8631a295accaf1b924a5c9948c5317864ad48258c33195e372494b932918a62f1c7d98bfd1f62368494e8f4f221a3d6496e92a31b3a34bc6708d2b222633d466f91fb17ca38545e28dd91fea32bc6e4932918a62f1c7d9910d1eb24b740ac8c3317fa3ec46d0929d1e9e36746978d2b19ea337c8fd8be5178a376474391dd1d0e32bc6e4932918a64a747a78bc71f6644346978d2d19ea2ff466f8dd923f63acc0d38d191d6e3a1c8868f5925ba056494e8f4f1b3a34bc6d08d2d17fa337c7d88ea5152237d47798b6b1b8e468c89c8df71c02399494990cb1ef20f148bd91d324693ade8128009175a3eac6fe8bd11b123f9c9228df71d6e47fa8eed2e50c22367c41a8b6b00e6371c8cd8c9f22ca47746fb8e131c4a31a47bc8a4f1a3e33646f28fb11d0e05647528a911de644e486582c71d82424c63390909bcb4db46f28ef311b244e27facf171c9235cc4f98ff524ee3de43e3883516d601cc7458a4f233a468c9678ed526de48b46fb91ed1c4a47fc9b18e6523c21e847e986111a46380472e4d058a1e42dc7de9121805244828e8cfab1ffe3c9c01491d09cbb432c66cce6912de07047d5915724323a6c4c08cd89d6f468c0c5901ea46b49148ff508fa04a46f60048bad1f563ffc79380292379341e49781a71d0e42d44b781c1078a3e0c8a78ef11df242e496c9025243a1c8468387b1211d326e759883516d6466c8d18df71c02397e7328317265944e67508b3f0f42375c8ff853511ee44e2779cc551de54cb60d38ea3203e47fc3d090cb12de0f147c191d325c23a9c664923d1d9242f265ccd170dba439c79e850f083e20542ec8f0d0056366a824c61117ca31fc82451a397ca002c7089164a46f48dc931523198660504918517b978a2f0c80f8a35233645ec41a8df49faf3c9c0148f68a4ef14fc6fa4ed5986627cc805c53f24493fd671e8c3313e614fc9128ff51be94ad65e38fb31f9a2f0c94b904b195e37249948dd917fa38248868f5923f62f9494e8f4f256a2f1c7d98fcd17864a5c8258caf1b924ca46ec8e09221a3d648fd8be51c8633846968d2f25ba446431b900b00e6379c78b91d923fe34648798e7d1d4242ac5e88ed4a56b3de468b8d2d19c24b7488c900b16d63c5c8b28e850c2242ac9728eff203541ce3088e04982b18dc80890f31d8230546cd8eb920e54b2e619907f21c21024442913f208a48a25fed10d1eb22ff496e5257908a2f9c92b4fef908a38345f387331866448c92bd12b135241fa6cfcbe1058e3c8a8b5cd991b653cfe640913c990b3a046424ffd9d0e3ff27eacec10ee63f5472893089a1f3f0c1e24f91804637b2642c7a11bc936ce6d08d911b6632147e251ad9c122f94399912311ba44aa6d9c4830ff236cc7be51639d0a3c9a6d9cdb31f6947ee8fd911121aa410a6dacdb5137a33dc2ee9162a18325f4638907f21822f7c9524c7191b2218c952516396c63ca2782ce371e0932ee83783c721c14c7661781911aa93c165449040a15f413466390bc9f1b0aa419492da9ae714fc25e92daa08f35f4288905ca49330cc924535398663ae42ec9352991317ec332923c990b32146448deca1ab33d46d78cdea4a349448ab5247a2fa3fa49235161823e027c9525373a06e2b2c78c4fa391ca46ca73ad0a3157243ca761ce4318d139b65d68dfd17a243347369244a167117c85990789dd31e8478650d399b6434a9a4c453224547ce760904309260f6431f91f31bba2cfc73290ca9e3f3dcc3555329a6522f3c78f5173985e4c9295fd1551afe456297ccd1b25f1406e36e91baa21330c4650c845165e32826cdc5bb1b363ef466c4e079ca20cdc6324d8b9b163f2a7a5ceb912f24d4a8fdc2550d56443c8fd8b9511f63d648868fb31bd237ea8fdccf523f62fdc66f8fb11e96381c5fa8bf117e636746cc8d911a5e33a46958d311a5a3724657910920364afc80d8cf523f62fdc66f8f4b1c0e36746cc8d911a5e33a46958da11a6234b46579109178e2f8c7d98dff22e631546f992a31f8a2cbc97e9349221a2fc49358ee723ee2fdc7d88be31a9a354470391231dd206446178e4318d13ba67bc8eaf1e9e26f41458cff19a6346c7428ee91d863a9404f90251cea49d4004840f1fa24b941cc901d1f56472c8c2859d0826)) (q (ReplayFast.packedGroup 6 0x4cb4663933521723b247578d6320823d448d58c7f24aa393c72991f4a09338f4618885f1f622f94824885f1d4603e44978da31016003c7f48dfd1f024db49968df7198a331c00592e1216e42e45448ec91ac641047a891ab18fe395c92a5049a5ca18448248f511cd63cec0c58c9f22ca37dc709936d1d36343a832d1bf1f62444c6d091ed254636746978d2b1a5a33d466f8e871a4a40940048bad203a3eac6fe906510be368c75c8cf519be03e49b68289116a4b946fb8fe11fa636244168c7d186a139c8d18acd1e8941967798d891a4a3a1c81288031f62444c8f68be5185e4194692885f1d0e4094004901d1b463ae45d68dfd17ca470428e849f1fce3f4c7f08df718fa20b4005858309860ec4741847ea0cb4b9430890491ea239ac2fd8665247a062c64f91651bee384c74d9156a5a331f436d804b211135a61ee86431f2d46c68d88f81216e417c6b481331cf535a61498d691d25335663e934d8db6422a8ced19d0e964d32758ceb31d624b4c32c80cf064a3352602d19d0e960e4c8f1924523fe3c147648ebf269b4d3460285831cca37da75fceb31fc24b4c87b8ebf216d30160c18659180a464c75092d0a5bf334c4f98c31253a3d3c6978d2d10be38f49128183072646748ee91e30e964b7c8bb8e9d069a3f8432c832521022a6c3b6906502f63f7a96fd05b10163fa496f534d8cb24d3296fce3d18623e3c91491ff1d4e3a0496f51a99c7a48941c991e318d13c2675c89f31862147424f8fd31fc231f478488e9105a3fca9afce1d1d553fce7f9908aa11f3a148474de79b3a076c6f34c939a423cf477f8d05001e330c82d52c98c1a4282926c519249944ee7428d2125ca474400492210faa0b5c3758ea519be44ec66981870a322fbc36e86bf25223b3c8ff88f70c1a42842728c051fc24b4c96490f71926341289dce851d4a3484926905b1a423a148e882d71d3a32fc6618cc1069a3d1c8dd8fe123fe3cf419288f70c1a341489d8ec126bd324e3ac8dca980b033c1928c049d9f3d1c7b88cc7140e35b46828a3924854a467608b7d25213ffe6ce8f271ffe379e0148df0a49b348473485a30f1a147424f8f070dba205420f8eff22aa3d5c8c3924d0d7e35147a44ee391f2416a948cdd7122634126e6cd491ed134fe3c184931eda2f1c7b986ab221e37ec5ca915f19ea3ecc5fe8cdf1f6244347ac8caf1b924a5c9948dd91b0a47ec69f8ea51a5a4b7494e89d7023e3d3c78b8ef31a4a37346968e0917ca30bc721929120223b047388ee29b9b3de4742902500123eac7834e719a4a2f9435a80f91b46202c5d9800f0436460c7788f811df23dbc7388e731cfa47fc80f818b234645946fb8eaf21ae373485c4da391f243b282cc1d31cfe416269fce09178e3ecc8868f59195e372494b93291bb22ff467a91fb17ca36146968da11a5e367496e929d1e9e34fc94e8f4f1f6234bc6968e09221a47ec5f28d251b4634bc6968e0917ca30bc7218de723fe4a446e38ee29b473de41528e851b463a147d88da1237e4a747a78d9d1a5e34b47048cdf23f62f948e882d700123dbc9108ef31da63b3c8ff8e39192623dc30684e50dc6221c8d4916f1c0a468c757842d1bee3d4462a8e9b005200e47938eab1b76205470f86f7240e451461691689b474b943089165110e324c8ff81d324d2107c77f8fe9175a3b3c7b78ef29a7f3c5c71f8c31194627cc1c98d3f1b4638148ff92b51d4218447bc92e51a4239fc0e991d105ae3d1a767c1d31e8e3dc47508a071d9e375c5be85351bc21394443917122f2468c6248f769dc74b9430891651935371e73e8e431c121ad447c83d3213d4a4653d919b1fe9427e8798e751d42375c7a38913213d3e167c190b6a56b0e4c8f18c689b0b361495a911121aa410a95ad2b517e22f1c7d9910d1eb23e146578dc9252e4ca46ec8bf71f6236848df9291254636746968f551c1a385488991fb17ce300c6218c331b8e3de477182c70c2245948f08b6b169a1644924907f1fee3a943998d731816456c78b85c11f323a2c5278d1f204a31f463f91ed00123d447e98fab07ca4852771cbc71f66443495a8bf11eaa4a5c9488dc71ef230cc6578dc9265237646ce8d2f1b4234b45fb8cf519be3d3c7d891fb17ce4b942dd8ee31d463a2c7a98caf1b924a5c9948dd9178e3ecc8868f591b3a36846968bf71f62300c6b988631e2e3bcc68f91bd1edd3d4e36e8d171ea6474479e82d725c24b2c6578dc9265237645e38fb3106a2dac8ce91a326de37dc9498f16a59748c483f92d31d7229bc682892f1de53b8e6198e0d178e2f045f88ee317ce300c8af87330dba345c9658f171c7e45d483f90e114ee4de41c9859b1c0a26a48b34d859b0a444486a90429b0b32bc6e48c53252e4ca264dc18b18d14cb60d3892f20994b2e74291bb22f73bfc85552f39c1a2f9c979907f16d6459446e91669b8f30cc70691fb17ce371c308916522f5371e5f88bc71f6644347ac8f8523f6371c8ad8c33195e372494b93291bb246fc6978d2d17ee33d466f8f551e9e38345f392e5034e4b2c5f88bc71f6644347ac8f851b8e456c6198caf1b924a5c9948dd9237e3d547a78e0d17ce4cb441a8c9b23363a046c2532da4623f8496985d9265a32bc6e49297265237640d38bc71f6644347ac8d2f1a562fdc7d88be718063abc005842d174e) (ReplayFast.packedGroup 6 0x2fde6788ced21aa401c6294bfda652314a803d0432652444494b4d859b0a401c5fe8bf71f62444c5f88f551c1a47ec5f28bc70bc236846c88d9d21aa4a8c62a91bf208647b488891f91f6644347ac8d6920ca3c5c8278ef3186244346ce8da11f62444c8f691f921aa410c8888d911a5e34ac6988d2d10be3d3c68d90491ef236247458eff2356003c9728da30c223efa824cc311f62412471e8e8123fe3adc544933525c9413e6018bf71626413a6b4cd9d1b422fdc7d8911318aa47b48fc8d911d4a0b9c37e8f171de635a45899166a09f3e346b49167a2ce166c8274eb797ca184475b5007a1aa2ff45f88f550f06124c7b68bc71ee61aac8878dfb172a3614821911122be401c6ce8da117ee3ec462a91bf25463644696916518aa4a8c6ce8d911a5e3684696809f226145967798bf71f62444c8f691f9178e410c8888fb3221a38345f88c4323f62f9470a8bc51a36459478b8acb17823e5c7bc83930b360a94839937525ca37dc07c8c9b09123f4c78a8f509dd73bac81251659a36443467a8f4f24ba3de46178e4322ca466c97286b501f239c46d18ec10b8e086c86e8dbd1bad497668d82a50dba3a1492e50079d4a2fdc7d88c55254636746c88d2f1b4234b482191111c1a47ec5f28bc722623bcc0f48f171c7e30c48038bc7208644447d9910d18862fc47068d9117ee3ec462a8d9d1b42444c8f691f91d4a07a478b8bc11ef21b7420b88f91a364a8c6988d2d17ca3acc35a8c9b1fa6192c798841f1e7a3bfc7ab8377001e1afc82d85111a2637c46ca8ed30392365c78a859b26ea37da803d2e50c2241cc803912507261c045ff8c8e9f2f30c471f8c4317fe365c9b78f970e0232548998e191c5d2f066188e3f17ca38545e0919b256a3e3c73a90f317fe4de45f58f9702961a846408c2899373acc6188e3f17ee3ec488991ed23f22f1c82191111f6644346218be51c2a31f464d81830726166c95a936323ca30a49ba8f7906ba37dc36e8e052116122479889f71e7a4b4c6824c9b986238fc5ff8c9b1b2d44c65fb8fb1222647b48fc90432222383462191fb17ca38545e38b13226644c48b3912d23b241148f290730b361554972933b17ee3ae428e849f1fa63f8463e8c351f5e4c7a99dd33b1fa634fc35a8d1b178e410c8888fb3221a33d47a791fb1b8e3de480d864b1d0a3cf477f83772522003c5d68f3324423f847698659210534fe78b8d69209d371e80f8dc723fd4cee8f28c7d186a1b6c7d7933b21154b5663e887d24812ff65fe911121aa410a64dc2371f2d3a5674a92069d6f3adc80f51658c2238245f28c2f1c86459464d5121801e3bd477f8f3103b64482839ce0917ca41ca702cc3123da3b243258fd318fa4d8c5b1907aa337390c53d919b18d13d4670491fb17ca3d442168e049b9b31548f48dcd25a92ff65e38fb317fa3ec48898cf519be44347ac8caf1b924a5c9948dd9178a36142f091fb1a7e217c6d08d2b19c234bc6c88d9d25464b7494e8c5523da46fc8fc922d1f6236446d08d9d18aa444c8f691f9253a4a8c5e38fb3221a36148fd8ea505ce1bf478b8ef3186235a4612839323ca39746908d291ef24b447e94e5d978e0b9c78b8ea5184a27cc6188fb1222636848f6929d1b3a34bc6958d311a5a32bc6e493291bb2217c67a8cdf1f6644345e291fb1cba27cc6188ea51e9e3a8c8868eb90f1a14648d48f791b6e36247348e8b0dba3b2c40a841f22aa3fa46168acf25c23f4c9b788e91fe5397672e8bc705ce3c5c4f98c310dfa3a9494e8f4f1b42217c7518fb3221a32bc75f8ea5253a36746c88d2f1a563684698885f221a334c96f8f791cd23a2c7ff88151e7a324c8aa8773143a04cc6bf92509d7f23e475f88f913e630c437e82e71d4a36746c88d2f1a563684696885f1f62444c71e922503060e4c8bb91dd23c646046898d0d1d6246748f68e8f1d020d0c5c291ff1e0a3b2485b850f01d246547b291d713c24404883804b1fa546769a0919d23fe003c7828ec9236146767d89113030645dc758839323ca478c47c8ea523da217c9a091ff1e0a3b248d8919d0c0e0b1450a8bef1e6643e47e98ecb19a946767f08659233a464c4b78ec11f0946061c991e311f21bf47528d9d1a5e34ac6d08d311a5a217c82d880b1766003c7f491811df646146fe8f8117de30147378e8106862e148aa91ff22163c146f88ec91ace42ea75fcf791b123a2c36e8de7102a107c79e8fab229a3fa477d91850a1e25bc5f792e11d7e4dbc8ce91dd0305397697284dd23523de474591931d820f6431f8dd71bee2cfc7328e5ca45b419478b8c3113e648b4618929d1e9e3ec48898da123da36746c88d2f1a5634c4696885f19ea337c8868e571f62444c8f691f91a3638f44f98c311f622f948248e8123fe2a2499a92e50c2246a480f8c0d146a062c8b7935f22c9395e7bc8d211d1646ac97286111f7e368c0078eff1b1148b67798f8d1ad248b472b910d1eb233847d88ef31f1a27cc61891a89caf3de46908e8b1cae34846ce8f091ac63ffa72bd2e509ba464c76083d90c7e375c6fb8b3f1cca33648264fbf9ef23a2c690885f1d720a2445a8fe11fa623e46c48db7105a31f420f8fab230e25bc7a4936d1a8a37dc7a881531f7e395c70b80a0a35734847ff80f91ac73bfc0078da2a66b3a3c42f80f9125e368c0078dfd1f02))) (q (q (ReplayFast.packedGroup 6 0x46ac86a904322224a5c5e191fb1b0a2f1c7d9910d1eb21e0c2498f6d1ee61aac8878dfb172a457c832904b253a36bc84f8f791a2e4c5c9728cf119da4ca46ec8fb122263d3c6ce8d911a5636846988d2d17ca38545978ea526f23a948d68cf119da43548219111252e4ca46ec8bc323f636145e38fb3221a3d643c184931eda3dcc355910f1bf62e548af9065209623e494e8ce11b5e427c7bc8d170dba4c5c97285bb1b3a36446978d2b1b4234c469681e920363a1440a841f1e7a3bfc8a8917d1eae3fa48c4800f175a484435f9221249a3b3c7af90d5208644443c184931eda2f1c7b986ab221e37ec5ca915f253a3d3c7d98cf119da4a5c9948dd91b5e47ec6c2931725ca443484f8f790b7634b46978d9d1a2e406c79e8e85083e3fa48c48da10dba34c45e18f5920ca412c47c8f570d7e3bfc5d692211a5636449268ecf23fe38e4007850f230e3bec40a914d03d23a947048fb119ea0a2c8b5913b0c1a42846e68ec11a0a3ef40a889131e92375c11890be9ebf4b747b18df71ebe462c68286c51b954de678b8e491c7e30c46518d9726f22ffc7d2907925ba3b4c0a58edd23da47fc715913d1db239fc82c8c2d18fa379c9268f3d1dbe3f4a8d5d2f91e2e38fc6188ca325ba2b2c71592fb17fe41e479791ff1b9a39fc8d551e99b4203e428e92ff23d12f5647c8d1b10be3a043d083d3248a0b5c80e8bd50a3a368a72fccf119da4a5c9948dd9178e3ecc886929d1e9e2cbc72f8c93197e3de26b6c6dd0f42439a7aacbe51ea9413e0d3907f058e3e6a7afd14f198e244c66d8f5ea13f47ec98b92e51c122f1c86a904322223ecc8868f5919e233b494b93291bb24a747a78d2f1a6234b467a8bc3165e06446178e43203e3b5c8ff8ea7018e419482586b511f2427c752904f11f2346c35a8e7d204a00245d6901d238647345e88da30d7e3dc428e849f1ada3d2284fcb2f0516489484f8e7d1e2d41964228fef20c946b686a8daf1b0a45ac8fd92db23594afe6958d3114aa06b48aa52db99e233b48219111252e4ca46ec8bc71f6644347d8929d1e9e36746958da11a6234b459792db10be334c95f8fb125b6334c6788ced2086444494b93291bb2217c7518bc71f66443494e8f4f1b3a36846968b2f0b46470478b8eeb208644445e38d2d1f624b6c6788ced252e4ca46ec8fb31cbe4a747a781911fe23a0480f91fe9fe3410c8888bc710be470478b8e3d185e168c7f84eeb98623de46908e8b23a225bc16b8eeb1c6a4dbc8598ea51dda4024662932ca57f3e6c9148f791cd234847458cbf19264afc7458d2110be409473b800919823c0295fcf17186238d422f90b3244e4afc6d083990f264bfc8f452bfa012376c4c092bf17654bfe94592ff1b99324e75282e71e2e4866618936e997f3a2c75191ff1dd6074c16b8f019f56405a914ccf119da4a5c9948dd910be3a8c5e38fb3253a3d3c5f28191185e45fc72f8e131c4a407c91491ff1d4e3a046428feb25c13bae8ff81d325c13fc67518191250248ac6fb8ec91fe1470669291c09cbf2f1c7d9910d1eb236845f28b2f1d4a0b9c37e8f1723f24d5c96e8e0d22564bec3808f2f1b994b6e5e3904322223ecc8868f59252e2f945e18845209630cc879904322224a5c5e1904b178e3ecc8868f5919e233b49948dd9253a3d3c6ce8ce11b4234b442292db1d6630cc0c8901f250247fc6fb8e011d02397a96dcf7925b63ecc8868f591d4a35cc97c8f16a1e73e6c3088d9f2246383496e52f99a3e423a8d6d0d5208644445e3878309263db46d78fb11ee61aac8878dfb172a47ec6c2916b22be4c5c9728bc7208644447d9910d1eb233c467692972652376494e8f4f17862cbc8d6904b19a61ad42d192f92086444494b8bc3178e3ecc8868f59235a412c2d18cf119da4ca46ec86b51c124a747a78d9d1b2234ac6d08d311a5a2cbc75290f31ef23bac6908ea50b4633c467692972652376435a8cd31f6636746978da11a5a2cbc1458ca31e2e07a474291d105ae00241bf92211e0232fc66092191e8e324c8ff8ec125913c066908e690b46334c6c88d2b1a62416c7808bb3249e421a775d2dd25f640547b18df7062e3bac6908e690b461ad466981e91d0a3f5c8e88815192600241bf91550cf24bc49104eeb9e2e38fc6188da126de2ffc8ff8f2f1cfe074c6f38dcd09123e8297cd2f9252e2f0c5e38fb3221a3d648d6904b0b4633c467693291bb21ad4669929d1e9e34b45978191203e43cc8ff8eeb209d4be67bc8d2125f2376c78b800f1862328c77f92dd20b22b2c9b791fea09f3c5c651931595964b72775cd251cfa3bac6ed52c99c724b22879d29717862f1c7d9910d1eb246b482585a319e233b49948dd90d6a382494e8f4f1a5e34b45f28b2f03220a2c6178e43203e3b5c891922b21e6428c8ff8ea71d5e23747648ea11d824c5485d92dd0a1e328c8c78f171cfa3d1a8d6c845235a419688c92dc9ddb334c6908f0f1dda3f5a7c8d3091c8248bc5ff8f909ad32e0c5409158a3f330bc71e89f324494b6e6198df525e64b6a7b0cf6121954b5e6198b2f0322211496b8e3d21c21d5c912531f98fa30d498f4f5f9de21b7447c8d1b0d6a462c88591591d3600a455d92071ebe344c475905a9eab0b1c83f50e7834e345c786841f21cd401e61981411a8136165fb8d8519e233b486a90071bb1) (ReplayFast.packedGroup 6 0x49ac6cc8db31b2234ac696828b1a4233f467f8d011a9a4a1493a81e91ede46bc004880323fe3eac8e7840d242643a46f0823b09924c228efd31719423a148fb8f4f24d636646d98d911a5634b41458d211a0633f46a88cff1a02329c6a691df1d4a458481292750012103c7e883991f56472c8e792470b3a484c6be805d23fe3f1c6e192cd1c72103486491b3104e37da8efd317194247dc7a7926b1b3236cc6c88d2b1a5a0a2c6818cfd19fe3404653928524ea3dbc004840f239e491c02e91ff259a10346f0528585162b4c9429037257a3c626b5cfe1014e382c32c934b1e5d41b6585834b20d940565978e3f1862328c81b8f19159640545ff8f2e9d53168c3d38d991b6636446958d2d19ea43546908ea91a0633f467f8d01194e3a146b591bb03d2477c40a841f1e7a3bfc8aa9247162a2eb46be91ff24422eac8438dd713da1ed490b535b851222d47f0935b1f0d4aee3258d7d25763cc2761cce91d85373e3a790ec9d874a747ac88fb17ee49ac6798ce124ee3b0c98251f7a4d647dc7734cf3a53a2fdc9358de91ef24a0c67990711f653b0e0c88c2f1d85335e71a8cd6a3ef47dc5f88dcea42f485c40a8d2b257e3e843d58b4922a930666208cf720ee30648404c0399d24a747ac88fb172a4a546019346a35b36bc67491ac9feb30e47fa51ada53a3d6447d91ad17ee32b46538dd924d637ac6f48cb123f6338493b9295108a339c5f08ca117b248c47d99111255a356c8218cdf18aa32349808d3d17c2360480252ada00630f4956866921c148c65ec8bf7235a4a747ac88fb19c232846568ca71bb232c494a8ce717ee4354821911123f62f8493b8845253a3d6447d926b1bd230cc3349231200a438475c8a6f058e073c75292e51bfe3a1c93b819117ee3ec4939926b1ab633fc67a8cdf1fc234b46cc8db324ea346497e90251f0e00243858b571f563cd488293131d924d149414dffa55e3c5a6c0ce871f6249cc75c8a6f058e073c93a92e51b023e1a5eccbf7235a4a747ac88fb19c232b46538dd919624a54673926b260a49dc42291fb17c22fdc6f48bd91f66444486a904297b330cc5ec8dff17e64b1a650d26b194240dc78c8bf317ea20da650cbf917f620da94ecbf71bd244347d9911121aa410a963c733258e20da6ffd10d1eb223ec5ec926b1e324a9c81b8dff106d49de5fb8fb124e6356c9518fb49bff18dc12b90e0a5133a6488e51ada35a444486a9042a35b33a45fb8de91f6646b4653928917ee37a47d9910d1eb223ec5ca915f23f62f949358c3319c237fc6f992a3108a49dc67a8cdf23f62fdc6f48fb31bfe37cc95192811bee2114670929d186644347ac88fb17ca49ac67f8d19194234648fd8bf71bd23ecc6ff8df325464a046fb8191108a36646c88ce11a5634b46198be524d6340c67e8d5119fe407c6fa8e0d224645fc7578e0121d63a642fd902d261137d67438df71cca30cc8868f5911f6373c78c8f4f206e47fc6cf8df51c023a948128803175a455c6fe8bd1236e3a648668f7100a6490a650d283194230cc6cf90211be9328681b8f191c1a448c8bf902124ad49de78b92af24ee328481b8e251e32495c8915021a5ca3a947439313168a3eac4b78fe6a53b30cc5fb8de91f6644347ac88fb19ea337c8fd8be51c2a3ec4939926b1ab6340c67e8d2b19c236446cc8dff1b6637cc95192fd108a26f494092311bee3f84732929d1bee30cc8fd8be517ee49cc6f492771b3e3c8c8108f171c023ae40e792751d0e3dca94ed0371e32310c706929d25e6448c8bf8f1718e23abc1968ba725ca38047439275227a41bc2ec86330ad23c2c8188f871d323d143cf93089ee73e1c3198f0aa35b46b488890d5208546b66748bf71bd23ecc653928917ee37a47d9910d1eb223ec93591fb19c237fc6f992a3108a3fbc88c92a4a16738d48594ffd9a323ff25fbcd9917ed4a7625e92f297ef33a45fb4bc78b7e41fa8b5c9471b2936167049122a1cf1b748734bf797ee36148b591fb178e34b46788ced21aa4a746d790431e9e3ec488892971f664ca48868dd9235a3dcc8798e5f1f36410c8888e5f1a3633c467692972652376442f8bc71f6644347ac929d1e9e36746978ce11b4234c46968b2f17aa47fc9b7929d1e9e2f1c82191111f6634b46988d2f19e233b494b93291bb2397c5ea91ff0322407a9b7cf791b124be477f8f17001e30c422f936f1c6a368c9138f8d23d13e6e7cd92291ef232fc92e8f1708be38d45f2879722fe480470e8fad1d4200e475550f3978e435482191111f6644347ac8cf119da4a5c9948dd919c236bc94e8d9d1a5e34ac6d08d311a5a47ec5f28bc3108a412c61990f318662f1c82191111f6644347a791fb17ca2cbc0c888451d4a401c7f0904f1eaa4b9496b8d191d0e0b0c5e38fb3221a3d3c0a8934123fe407c7bc8db71b1239a436e90e70c1220542f791591cc2455c6b29154a5af3c5c96b936f1ef235b48ff50f3a1e630cc5e3904322223ecc8868f591e9e2f945978191108a427c8868f4f1d0e346484790251ef22eb480f8bd12469427e78b8d7325ae4dbc8038f7923fe35b47f04f73978e435482191111f6644347ac8cf119da4a5c9948dd90f06124c7b68daf1f624a747a78d9d1b4234b47b986ab221e37ec5ca8bc31b0a2cbc8b591fb22be382498b92e5213e3de42dd90652096)) (q (ReplayFast.packedGroup 6 0x1a942359096a33f3a3474b919e9c432f741e7907ea2d735f48b553779c8e294c9bb52539c9e0d8c21692529ec33d842874c5f98be31847104df38bb23ce2997c191265e3caa93bcc2f1e09300e60190ac9e6f3a5c6bc8f369c47218c7114e21985e3882671ce9b19c547ee8788da29c4338540c8922b247a389c710824f24a62f6c89e50238dc20dd4811514b82a6494a74ad14b1d2933fe7459214a623384400593109ab74c5c7b353119ca2278c98851ad9876012c83d51e798f230d44de81910ade41ec166923ca40b1b84247907a996f43bc65b8dda9f7730ec9154e0394f2408a881d22111c6440a5e7c5ed1d1e42b2887cd1b054a1b74798531f93ee4c7a6c1ce890f623b927bfcc350fb64a1a825cee1209549c624186bd189e3ec49388bf71efe351c7a64f7f9f6249c45fb8fdd18aa3dfa953cbcb196a4a9a6fdcb95196b32d478f8dfa9f633ec46c1910f040a08e44df510fa21e04042e589bea21f187c3bd82049b07360c887861f07160812887c10112d626fa6c1c2050c9226fa981d30317ed3c7e5eb84931eda3c7c6c18db31f9d360e6d78d829e3f315c78f910e97af36cc35e8daf19ea2f5a6d9cd991b652f2e5e58bc516da2f3c7014cb598aa3f1465a4d57996a31546ab8f7c996b32d47dd8bf697fb32bc6e48bfca5433a5c5c192052541311662291e70869300e9038618a4e739ac6bf91ce9bd342f452090b697ef36bc6748bf699c739948ab4be797ce38348bf4bf797ee338c6f48fb322224354821529da20e410476980c7244d338e671929d1eb223ec5fb8fb124e6300c8d68d5b19fe47ec86a8ce124ee2cbc29089bd1b2236646f992fd206a342c81a8bf71ab63ec46cc8db325fa300c6f98d911a5649dc0c88ce324e646b467e8cff1a02334c97291ad19a640d45fb8d5b1f62366497e8c031be636446959277165e338c9398cfd19fe34048fd83ab0b4633cc1d58b2f1a06346c61b8e3d19a6356c97e8d2b032249cc67e8d011e1e2ecc8aa8d7d1f0e012c91d4cf399e6348474590172576402440a8f871d4a455461f8f910f56361a972d2e5257e33cc690901712ba205477f9155001e35f48688f8724ea2cec6da4d0b9a36342c0c892be9a1733cc745901712ba205420f8f3d1dfe3eac8a891850b3a0ddc007896f1a1630c46cc8db3165e49ac75286fd24ea46349178c251c4a40dc97d8f189a17342c67f90171f5625bc77f800f1e7a167420f9187230a3d5c40a9151229625747458d1b1b3236446958b2f19fa35446808d4d1fce37dc7498d43269e450c87680bd25aa39547978f1d1c82361c984534f9a36376c9a791549a174b946858c311ab636646d992fd1b2226f4597927324d63ae49ad9275231a4a9461290711835342e8048d0b21da2fa419a80bd1fc249f47e48d991b6636448c692d524ea4db46a14fc9a63e3f247c38e4120ba08ec9844fc9986236646d9926b245e3c749528f2f24ea3f249b68df6a54b0ca415492a49cab320472a52d59b3236cc769918d26e249d295fce3d186e31a26c3c7731b0d340e61b8e3d1b3236cc75286fd245e463493a503597ee4354821911119c2300c6f98d2d23ee3d3c93b89bd0322338c8d68e9f1bd233fc8fd8f17206a0b9c74390250012200c5d68fd11f56167480b8cf31a0640746ad8fb11b3236cc97e8d911a5649cc67e8d0119a64afc8e78ddb1afa01741d58f8725ca30ec96a93251da633dc98490c924e9340e6178d031bfa47347c191c7238a470c80e8d991b2233f46a88cff1a0235341d58fe71d2632848a190ed017a42ec3b98d77261142ee6178d51194e413485d90b91d9248fc782805323fd340e64492e4a2873664696859f093e14748a14ca1a03a364469591cf1bb64d3e28e90e8a1930e0c8644ed98cb22ab47698ed9217d41c681b8b131e31338e6748ce29d870924521909699c74a747ac88fb172a2fdc9358ce317ee37a47618fb3222243548214ce3a60a457c67190709db3382c852934f1db14ce661f8bff267248ba9b9c9d726e533e661f8bff19f248ba95dccfd19fe340495d4ec397ee33848fb8f4f24d64a747ac88fb1b3236cc86a90432222300c6f98d911a5a33d493b8797051646b47618d211f6237a46a88cff1a0235348fd90151e2e3a146508e851ab63ec46cc8db325fa34b486a89bd1a4249cc67f8d010f4e46ec20f8eff1eae2eb481292211ede3a9476992751a06344c0c386bf1d964d347698e85155a3c446b590bea69b3e1c63e8c352699340e7d88d991b6634846968e8519fe46ec77f8bad1ede49d49108ed31a06329c20f924723fe003c79e8377102a1e9c6c88d2b21aa0a2c67e8d011a9a3aa48aa90e90c9642fc7998e0b1fc23cbc0bd88cf20d9328697293171942477c9428ea522c240948d7927500123f448ff8fab2386472c8e6859d1c721034934921301ea28cc7e386bf21ba354476084450992433c6eb930908ea40ec7a450dda1ba38746038d5f1e32304481b5285a62e32848fb8f4f24d636646d98d911a5634b41458d0319fa4a1493a81e91ede46bc5d691ff1c72103464c8de11f46384c2648df71cf63a6498451dfa62e328474291f71e9e36446958d2d1a4233f467f8d011a9a477c6e18ea5204a46bc004880323fe40747d591cf081a2e5c90990e9036243bc74e80bd20ea290c7f04dc3a62e328474291f71e9e) (ReplayFast.packedGroup 6 0x33a48b08fc516ae4b0c0048d31239d4cde699927b1afa40cc6698daf1a4239a49b58ea51e422ecc6989154a4f732946ac92fd24e13f8e2838fe2a6bb40cc3c9935c9f8b31546a58fc4a06733a48da4fc59f8a3ec29aecca51ab24bf49384ca5994a3d049ae4ca5a6ba36cc7e78ce1194a40cc93d882d26064cda93dcfdb12f249ec99bcce923694c0e61a930326ba36cc652903307324cdc6168db3194a40cc9ae839919a63f3c6ac8fb5254626f47a2908b16760f849ac8da90b123bba99bccd31b5e345c7349336a60736bc68b935d1b6632948198fcf260635647da936b1d4a34dc6598d391a6a3c0c6548eb9201e33d48078eb926ba36cc652903319c23f3c93d8ce9236933d67ed80c111fe339c9ac8cd30f4e3bbc6ed8ec1091216245d9800f043633d477e8f811df23edc82f8ae91d924b0c8af930ca4f736bc68b936b1d4a374469b8d391a6a02f4669927b10162ecc007821b1df63bf477f8ef921f243dc7db89e102be091480b8d00a01f3ae46d78d1726ba36cc652903319c23f3c981936b1d4a374469b8cb31a723c0c65481cf10fa27dc67393591fb602f4669900f0f4e496c777880b04363bec77c90f702be04ec680d305258634029aecdb3194a40cc6708fcf260635647da8daf26d63a946e88d37196634e47818ca91baa345c9ae8eb9039e21f44fb8ce726b23f6c05e900f0f4e43b4405800f1df63bfc87c90f713c2057c8dd9305202a4c329aecb6326b940569518cb520292fce6e88bf317f23c646749036a6bb4d7474f91fca6bb30d46d98fcf1baa31f4659930319523c0c673935d1e8a35647da89bd25454d766d78db31f9e2cec9ac87a71b663f3c6ea8c7d186a36bc68b8ca5206635647da92a3137a4d747a290131d921e7c9ac92231d1a36a28fecce9236932966528ce9236932966708ca523fa35647da92a31b663f3c80493590bba36ac6d98fcf20124d642ee91fd26ca35647da92a3137a30d441690271e5217a47974dab9fb61f3c7e7935926ca36bc4ae8cd3137a30d4690936b1d4a34e469a8ddb17663bf45b18f45202636aa652cce922c140266d991fd26ca36bc4ae8e8b19a635647da92a3084234847e7936b1d4a168c9118eef201227b47608a1d194a36a467a8e5121b63904986844323814d966d7895d1d1634847e78ec916764d949ac51fd9ab23ed495189bd186a36bc6908ce11b663f3c9b58dd11baa31f436d91fd1b663f3c6ea86db18fa35647da92a3137a30d46d78d211d8e42244ae93211ff942266708ce922c147f698682a9035623a48fe9089263e3a2c4ae8ec916763f6c9ac849f24453ff65b18f44a64336bc7428db31f9e3b349b58ea51d922cec67f93591f564c84004837f0ee63ff49618d91210d457e6d492a31c823944096842121b545869b58dd122c24c125face41244d2fee5fd8dd09ddf36bc690936b1d4a3bba77bcdaf1d16348428e8ef697f72fec5fa8ce119d2472a6d7cdaf19d246d266fc1cf211136be6d78db31f9d3e7e2c18f9e9b5f36bc66f915f1ab231fc98e8d5925463ed263fd2fd24e1457e28e9359185e35647da92a3032232226d7cdaf22be31fc66f8fbb22ba33a47dd8d2922be31fc66f8c371c7a36bc9b58ea518aa37446ac8d4b2476344c66892a51f8a44dc7da8fb125464d840c88b2f0a1e03a47c08ef51eca3b6c7648dc1253948ee7dd915f18fe337c61b8e3d1b5e44dc9b58ea51a52376c0078f811a6e34d482f8ec9186e38f46ac8fb52546064491d515da2ba353c6ac8fb52546064471e8c37226e34a49b58ea51a6e34d44eb90371bde3b2482f850f1dea373a6a7cce9192145769b58dd122ba2b2c6708f18a26f4d646ac8fb50cca44dc9514fbb9ab23eec97e92709f77457c63f8cdf1d5a3eea8e5d0371e3131fe62a8fc51f9d457e66f915f18fe36bc9b58ea51a5234b46708ce91b663da4004901d1e4230bc7e78dd51bb6344c87691cb20523e0c79a840f21aa410c88882550d564c3c7ac8d591f6a4a8c55681911a5e3b346a78ca91a964c8c7ed83350c7a41748838ec91da60edc5ab8fe51e0a40e47d88e0b19ca3fec32c8f2f1cfa491c50e8dc498ff4c346d98fcea4a731fc9294f69a6d63a946e88d4b204a487c7438b57260a45847d8515f9ab2457c7b48cdea2bf4bf49384f69a63a35649518fb49b5f337c6d78db31f9d302e61785fb247936be6d783ab26b2302c6ac92a31f694a9665a92a4a2c332d48b05295996a4a527d8cf691f6137ee6fd915e99eb33d48535305996a4c12938cf8724e140de65a90369ebb3c7c7ae51fd9bf647f2957ccb5255d3ed67da9270981730bc0c88c889b5730b4509517f97ca45fa7f2d2711f6a42fc7c38fe51b5536be6d78c0b0322337c61d8c691c8633a46484c0ba4e235649518fb49f7749c46ac8fb5254606449868e3d1f75324665a8dd119c24c126d4cda9192236649844da99b2236a28a3d14718163c627ddccdf00963eea6d7cdaf1b663f3a6d7ccdf1b6636ba66fcf1f1eba33a4670930e9b5f33a46d78ce1261d36be9388cb51ba2356497e8f8719d233849828d0124e233d465a8f1f1ab23ed47ac92a30322407c617936b1d4a37446548daf260a337c8b08ed7208640cc753911116ae095480686ab081e33946968de31a5e491a680d30d26e732d49b593731ba133f65ee8e3f2211342e3909206a06b)))) (q (q (q (ReplayFast.packedGroup 6 0x417a9bbcf751c124dda6add1bf1ab647ba5f3cbe7237d418674b87e120c149be77b926ea51346fc7468e69264e4a0470992891bb9435685990d520054a8e5b68f6d1ece4a8c93885110d7e3a7447c82c3209630cc8c852a382a636d286acfe5244146466f68bdd232241ba620cded1dee36446cc8cf718822f743e990770bce422a6d9c9011ee1452e8df8c79100e452a6a5cf5d1ba3355c6788ce119d233b46298ee726514a0e6749282a6d7355c6788ced22a534ce6ab91bf251e3f346c2904a9bab10848df4ef7937a46fa8dacaad237d356618691be9b5f22f48df526b8a4246fa94dc0ff237d4a6659791be9c471e5c8df4eb3832246fa7bac28b237d37b642291bea3b7168c6698ee299971b746654cfb9fd233ea6ddc4ff1b7533be6218c33108a41fc870912b121644f48ed8cee9e8f1ec49844e35987a38d25e4ce1117ba2f227eece871fb9337e63e8cdea4ef34748b54fb59d724bac8c84c9d942e32726a3d13d1216438284bc19b212d2fde8f58bf71a8e3df2828d0511b45355e97e8d56990f321c7da50159f6a33a480a4cf999f23ed2800d0011f6930667da88d90fa6306299cd3391f693b667da80a9036e3b627c8cf911f6936d66da8fb49fab3f547da5309a6123ed2797cf2f1f6946368c68fb499ef33dc7da50bfa17e3ed295ec09f2579429668c9220a1371ca484d896121493f8e31f8fe2a397338467491ca991f008c0eb8c8e9f6b1fe47da4c85834e321266dc1c1209930469178c11244d434e778914f21a6336c2d690d69fbb0b9c7ee4e6d8f420af473693069dcb46fc5978ca29b1b349c7438d8d1dca2eb45e891bf032249dc8ff83d30f420af46978f46a3ff47fc6748dec9ae335c46bc8d7a97df349c7438ee5175a2f448df81911a5a33a4697924523ee3d3c80f91fe9b1b46fc0c88d8d237e06443fc8d77217d36367da8d77217d304e8df8b2f186238fc565912b213b325c9175103a37e06446178e42991330ec0c88c889e5317742f48f28a01746fc0c8928324ee47fa90cd1bf165e486271ace350486402a7b5cf6b216d36ee47b860d1b7542567b691111ece37745958f1498df39ec5d65099a13231bc84a520b9a4e482c90380090ce6440a841d083182642727eecd251dc9329674b8d7a993b1bf45878ca6a1a7453c77890d2a40b30d490250dba1b6327484c5121994a44826b4cca51ad14be665292f8a3a332948e85297994a4a5a682cca51a0937ee6528dfaa37f46fc7ee4bf79b1a2fda8dccca523713d0e6528f42a3d747ac5fb4ff9994a3fe28accca522b135766528d5ca22f329488b4f4d9e9a2fda72ccca51cb1454e6529152a5174a2c7ee4fb3994a3eca78bcca51e2d333e3f08d7a978f25f45e34ccb8b763cc2623ccd324e5399e733911c9a1735fc74b8d0a9c332e0c6bd5047831a411a787cd1b1e1d37b67a791f699170f946bd4d5399ce37626d8c329184932c648591db2279329e8258ee7252a329c6588ce71b6135ee6bd8bf69a93063479c4bcf87062f3a7dacbf718aa3ed46a48d531af73df46bd4c87990e322c6f64ee38d6a3b8a707c98d0e42482a90bce691a62485a65cca4f179632e272dcbdd1cb5476e4be89a923b540661528d1b2031414e74f8ecd20a53e765ee8f9c99d7393c0fc8cea97bf2f7c70750b3986242ca9aace8b1a424d525f6cbed1c3131d663a8c47199535d66ba8ccf17dd3ad66ba8ccf1d693df67be86bc98af329462b8bd71ee9468663e887d1542130c59d8c3508fe46845b18f4499b32f2c66c50d9834e43626cdcbcb1b353d2e6198f4aa5c3329c9704f9f89ba3e7a79bc5ed1e6d32fe6538cbea26b30f489a4ce39cd6338a5e7ce97179d411e68e9046a48b3a049224f0f99a63c3a930c46b24c14a1e61a92869e2b3acc78a4f139a463c4a707ce0f1c45408e3cf90229c4331047104cfd8d7233f293ccc2f191147061d591c0a00f2f848034d55986a3552721ce4318d131ee63d92789e0f34847834cd79862335a6c2cbdd1b094c1e68c9306a3ef47dc94c52fd9b3a4bf281fcd171a3640fa985cec921313b9e9858ee6a50744349418f7924d64a6a7bfcc7b1efd3f767ee8bf797ee32966528daf1ab24bf49384daf9b5e33a48da4f1d9c82075c78e52c39cc245526d7cdaf2586257477b8dd51a66345c9b58ea51ba235646a58fb51a5a33846748db321aa4a8c9878fcf208610847ac9359222209543558fb119c233a46ac8fb525462cbc6d98fcf1b5e4b0c7458dd51a664dac7528dd1116a4d9c7698b5712ce4c346d48c311c823c749138f2f182232047269037228d3ec67d892a5261a497c7b48ce50012200c7d58d3b19fe3b2411d8da91c163cbc5858e02a5874b0c7e28ce119d24582961d2c31ba233846748db3260a4dcc7e7930c9b4b345c73f8da4a1ab36cc7e790d4a58734cc45a8daf26d63a9468b8b572586002481493231df228c420791851006454479a8c231baa2fec6ac927b1fb64d641248ce919223ed46c88ce117e63664951937101fe22f498b8d430506011457f8a43219e3b148468e911d96254c8828ec91d8549ee6d98fce9bab34cc6ea8db31f9d34ce699927b1afa4d748198cd31b5e3484734936b1d4a37446988d2b19c233a46d991551f9e2ecc9868ddb26e625749824d33a4f635f48198cd31b5e3484734936b1d4a34cc670933712ba) (ReplayFast.packedGroup 6 0x4a8c7a64be79bda355c5f38dd0a6a700a46bd4d9b925e366a61cd1bf22223c5c6f68d57221a3d646e88bd709263db461c9353250237749968d571d6639949478cf119da4ca46ec8ce1190a47fc71b8f2aa65b2f9c7b353539aae3acc78b91111bda30e4947910d1eb237445ee8cf119da4ca46ec8bd709263db46708da118aa4bf47be8d2f1a5a47bc80f91ff0f42491416b8fe91e6a299c7a58f6726a64cb465d91111d6646fc61c8bdd1c2a2f5c24992fd123a22144858fcb247a44f47648c2d25d649c265dccbb23d52f9e5f38d9f25b932166978d2d248a3fac6424f4b9d6649e297acded1aae44448df8f171d6644347ac8dd117ba33c4676928f265237645eb84931eda33846d08c5525fa3df46978d2d1d4a30cc97a8d571e2e37b48888ea5221a3d646e88bdd19e233b494793291bb23a7c5eb84931eda4bf462a8ce919c236847a58ded22223c5c6ce8d5719e233b494793291bb2293c7458c331d4a44347ac8dd11d3e2f5c2498f6d19d233846d090071eaa3f2c7b381511a2e398c87391d11e7a00ac0a18d0516ea42a27a5d1ef1cc620547d58f3d0286143c1bb90a90d9a366c7b38e2124923d2c9458fcb1afa322c97552f5a506407c97a907f21c247fc96e8eb9123a38347e5912324ae317c442924523de3d3491e82d71afe3b249388f3525d5366e6ce8a371b3544468888f169c17382c0538f2f14f2426a7f7cfef22324b72790cd9d1aae3b4c42f83991b3236446d08f2f1dba08dc800928b070634a46be8f2120a23cdc40584eb1ff12ffe94c8d57237e38f46178bff245e47e479792dd192e4caa7c6cd5725323384674918d1f1a48ba95bd1bf1c9230fc95b5271809649c27c9d2991f253c5e6ab92991e2e37ec6e48caf19c233a494b929526522ff45e98dd91f6644347ac912b25ba328c8c68db09947355c94c8ce1221a3d646518fcd25fa31546d08f7d1b3234bc6988d2d1d3e47ac64e901d23fe335c8e18c831e5d44ae6ab929917c638346708ca31f9a4bf462a8da11efa36646978d311a5a44ac75282a923d640748ff8cd72386320c797512ba37e4a646188ce119d247dc7a7912b243232fc94193571c7a427479751c3a5323b4c97e8c551b3236446d08d1b1e3a261c984928b1d1e0e0c45a8f371af5320e94c8d5719c247fc66b8ed325fa31546d08f7d23d6328c7e68d991b22346c6418edd046e40049458e8f070622d479b8d7aa03b217c47c8d1b07a6491489c82d7203a470c8e690ed0d7e22d46b74ca39aae4a648868f591c1238fc98a8ca325ba2f8c7214ca3a532328a721cc311827304c5ff8f2ea62b355c4eb93149e2f355c6fd8dc9195e33846749297252a4ca45fe8bd31bb23ecc78b8e431eea355c8868f5919c233a497e8c551b423df46968d1b1b1a3a940f482e723d64a347048e6f17de488485f8e47014e428a721ceb31aae4a2c6708ce923ee3d3c5eb849325fa31546cc8d911a5e34ac6d08d311a5a346c5f78c351c86355c77b8c35221a3d6447c8f7d1a3639a492e8f070dba0a940f482e7083e3eac77f91eb251a3d5c004837f001e33dc70486bf24423b2c8438cd51e1a2f34669911b20b630b475c908a979b3db45e691f11eea36746ab8f07102a35a447c8d1b0dba107c7ab86bf230e3fa477f8f3d1d4a0a948858ea1198e42846ce8d570a1e0a947348ec10252341485e8ddd0a322aec874911aa143428471c91ff1ee236cc51c8f49093e3412721d2831c86012c7e6900b05ce33ec9224f0d967636d2885d18722163c347a44bef99c233a48fb8f4f1b3236445f74e6f9aae33a48868f5919c23634173928d19c233a48fb8f4f1b3236445f780091f563c1c881928297df3a247428e7d26124a0c129900a9b1b355c759910d1eb233846748d2d24ba4a0c6c68d2d24ba4a0c6ce8d571d9a094c7f28ce122062fbc7e64d8d985e3634721928ca1df334c3c98d7d21de2ecc10d91551df239bc8124d6f9ade2a2c7a44bf797ee49c45ab8d949bf7355c7598dfb1b9232bc6968ce119d234bc94b91f7252a4ca48258bd31bb23ecc8868f591fea3a946b98f171a323a1c8128009175a3eac5e88d89248a47fc71b8f2a9feb355c6f691bf1d664a646708ce9252a2f4c7d9910d1eb24a5c5fe904b17ba38546578dc9265237646d08c5525fa3df48fb8d991b2234bc6968dfb1fea3d346198c431aae37b494b8bfd20962f7497a4c43a5ba310c706912321c232c4757890b17ee44f461692a11d66443468c8e871ede00245d68fab17a236249228d46a5433c5c79d8f9125424a0a6a3d01f23fd3fd66d08c5525fa31646bd4dfb9bda46fc6ab8ce119d24a5c6fd929517fa412c6c28bd31c2a2f747d9910d1eb23fd463091191866351a7fad1bf1d6637b46ab8ce119d24a545e98fb3221a3d6494b8bfd209637ec6c28da118aa4bf47be8d991b223d347fa92831a2e31148df8ded1aae4a646708ce9252a2f4c7d9910d1eb24a5c5fe904b1bf636147578caf1b924ca46ec8d2d233e3a345c18d79253e4a2c77f911921564b7478b87331c7e33e2622d3092232311496e4d47a5ba310c3998d46988b1ccc72d4cefa53230f435c8f909cb73dd48df8c331fde38245ee8e151c8e396c8518337188a33ba7a3cd2d1b2236647a3921c996337b48df8e0d17c6448c70a8c4310c644ac619907f19624382798cf311992)) (q (ReplayFast.packedGroup 6 0x3d9c67181c11766447442f8da118aa4bf47be8d9119c234c485a86fd23d613748f98f8b22224a6c5eb8d991b22425a7c5cf8b188e484285ad1112536399442f8bd71b3236446d190b51d723b0484bc17503764c247d4846b212d31be6978d2b1a5a34941738e8718de4092675cda118aa4bf462c8d7a9e874bd49b6511f9d36460e6ab8e651a5e33b46958cf11cd6460c7a1911e9c9b393401181d71e5d393694c8dd5244e42c432b8e4d1e5d4db68888eb31e2e3bdc8df8bd709263db46d08c5525fa3df462b8d991b224a046ee936d1ece28746758e3d034e432c7188e811d1e4c2486b91bf1aae4a647118d911b324c245f28ce119d2315c35591f7085a494c727912325063de47ae92ef1c3a38348018ce525ba3e441218c11181a157c7ad50d79e9a31a49418f5d20063e348f59095251631f40969286a19744448df8bd709264a046ee8da118aa4bf48658e9b1af5432e8888f17237e2f5c2498f6d26da3d9c9408ddd19d638f46d08c5525fa35ec8c1c1a7143a39946978d2b1cd62aec671911f1f8607048c1814d21963e2486b4e3d9aae3acc6708ce918ae33b46788dd926523b9c9478f5d200638f46344ceb9aae399497e8c551a5e33b46958da119e239a47458ceb1b42315497e93251d3635ea992ce8b1cd239946978d2b223a3eac7314ceb9e86447c74d8d7aa6db46fc8888d5717ae124c9408ddd1b3236446978ced1a5633c430893271c4a4db48df8eb3253637548888d571c4a38b47328da118aa4bf47be8bd71a5e33b46748ce11a5633c467593251e9a11ac7358e9b21323b0439c801f23d63ea49448e651a5e34ac59f8c3d19b63a2c67181c12195336e62b92831eba400c64e8cdb1c46389470e8c570d56338467491f71a5e34ac6718e8b1d023de4672803908be4152944cf431bb2447c9948e8b1eba3b9a9b6d30926da3acc634536da6da4a247d58e631cb14db66ab8e8f19c233a46d08c5525fa3df462b8d2f19da34ac67892831eba400c7738f8d265247ac6ec8c9d187a4db40e08ce31af530f66748ce110be293c7ae8ca6a5eb3c5c5eb84931eda36446cc8c8718ae33b467892f5200630f471a901f1ece35cc95784bd0b7e14fc5e58ee126523004629862f0efa37b48df8be1058e41bc5e486111c2a46fc9358be119ba24747a08c8118ea48da6b9cded058e2f8483f501fa03e4a646f691111aae35cc7ac8be1187a315c3558bd7092636646c88ced19e23e4480392191f96339460e8f5d1a2e2d144f682c919fe205420f8ee922a5407e7598cf119da4abc9948dd9034e368462a92fd1efa16fc8f5892f1d4a35cc7ac8c570d563d047f58ce5203e3d747458d571b3a46fc78b8d1719e233b495793291bb2069c6d08c531d4a2f5c24991d112de3f9c9554feb9a5e34b43d092451fd6413260ed299237e307471e9357244a3cfe797814b1e7d35ce94c8ded222236746ab91bf19e233b46748ce11dce4ca46ec8bd7092635cc8038fcb02a2069c61e8d911b323e443b992191ba22f845ff8e9f18ae1aac8fb8d2f1a5636846988d2d1e820b0c89c8ce51ef239a468b8e63102a3cf47308d0522aa3ae461691349c6b3c5c6ab929918ae4bd48018c3d17ae124c7b68ce119d21aac8fb92fd18aa36646c88ced1b4233c48f790e11ece38d478b9299237e2f5c2498f6d21c23d9c8f78da118aa4bf47be8c570d5636446cc8c8719da33c47ac92b117862f1470a8f9d1d4a4abc25e85bf0a7e4ca48f59129224e37644978a3723f24c247208f1d191e3cbc66b8e4d19ca2fb46428e1322813e7678b92991aae2f5c2498f6d23de3d649588c3d18ae1aac6cc8d911a5e33b46788d2d1f3a3e4490c8f5d19ca27b45e38da49c6b37447738d7326523e747c892191bb238d40d387731d3e4bf462a8d2f19d233846d08d2d0f4249147f48a67049a41348548a371e7235ea71acce51ef227b473188151a1635ea8fcccf119da4ca46ec81a71b42315497e8f391af52f1e40a841f22a63fa492252b19aae4a6461e92fd18aa36646c88ced1b4233c45b68c53222e4ca49578f9120c235ea870d1bf2532355c6ce8c3d18ae1aac6708ce9252a36646c88d2f19da36846788d2d21c23d649588ded187a368462a92fd1efa2f747a58f5d18722f1c8f552b196da314c9b5911725624ca440a84f123964abc8fc8e351daa3e447ae8ce51c620b246d98da517063572870cd57253237b488891bf187a33846748da118aa4bf47be8bd7092636646c88dd11ae638545ee8bc920fe43847c88e212212377475c897d12163a3c0ba928b1c4a47ac89e8d1d12ce448c6308f371e9930e678b91bf22223a2c7348bd709262f246ee8e651eda47bc6978d2b04de30e49368e9b1e5930e66d08c5525fa35ea97ad1bf2222355c6ce8f1717ae124c7b68da118aa4bf47be8d991b2234bc6768d2b19e234c4696910d251e3d649948dd11bb24bd461c92831d16293c66c8d9d1e2e46fc6ab8ded222244346788ced251e4ca46ec8c39250630cc5278e8b1eb237445ee8bd709263db46d08c5525fa3df468b8e6323a2205479e896f0a1e3f9c6ee8d8b237e36746ab911117ae124c7458a4f1b42345c8e8896f1fce37749408dd09b1747bc6cd91eb17be4b740ac88d920ee1f4c5768d8b251533667b38bc91bba399468b86dd1cc6336440a841f26da338c7ab91eb22b2) (ReplayFast.packedGroup 6 0x39645b68611264e4cbc7168e291c4a4bd475e8c2b1a3e3d745f34ebd9bda36746ea8da118aa4bf47be8d2d1ede409491091eb1d4a3b4c7108fe50e723192959cda118aa4bf46bd4ceba5fa31546d08ceb18b235ea675d1111aae33a46708ceb1dce4acc7ae8e8b1cd22f5c2498ebd1bba39946d08c5525fa3df46978ced1a5633c47a68e9b19c63f0c40a8e63222d4ace6ab91111e2e2f5c2498ebd1bba33a46708ceb1dce3d649478f6d1b42315497e8f7d18ae1aac6cc8d9125663d2c7b38c3725fa31546d08c591af530de7a68e9b230638c47438e811d1e400c6729309186e13fc72652b39e2e2f5c2498f6d256644445eb84931d7a37746c88d9904a64c2474c8e8f1b42315497e91831af54ace3328f669aa73384674929519da33c46a94ebda37e368462a92fd1efa313c7a68e6b1d7a35fc95992811aae3384674929519da34ac6788d3116da314c8dc8ce71a523f76669911a9fdb47ac5fb8fed1edd354e1d581a71aa542465bf8f2ea567355c8df8ef71baa3c5c75e8da118aa4bf47be8c4f1e9a33a46708ceb1dce3d645eb84931eda315c3558d991b224a2c63e92b31aae3c5c8df928b1d7a42446d08c5525fa3df46278f4d19d233846758ee717ae124c7b68e8f1fba355c8df8f171d2e39ac5eb84931eda34bc6768d2b19e2454c8ab8b6d1c2645fc6858f669fbb070440a84f1071225fc30c8fdd1aae33b4678906121b2445a7eecf6715423f745c18c891eb93f766ab8e8f19d233846758ee7252a33b46788fdd1dee4a6c945887d1b42315497e8f7d189e3d3474b8c7d24e230ec92090131da631b48568ec120f93f767ae8e631fb94ace9848e5125661e7c79783bf1f820dd481186e110fa3b048d6907b21623d9c7ae8c2b1c6238ec0148b45242e0b246724fdda6aa354a685c7e11a153af678b8d572122368462a92fd1efa313c7a68ebd19d233846758ee717ae124c7b68d991b2233b46788fdd1d66368462a92fd1efa313c7a68ce919c24a546cc8d9119da33c463791bf1ab23c5c68e8c5525fa35c48488da11efa313c7a68e6b19d62f5c2498f6d19c233a494a8d991b2233b46788ddf1d7a33b469592a5199a2db45e18bc51a354a966ab91bf25324a3c62b8d2d254a3d8c8e5918d184a400c1738dae9bbf4b0c0e084f110060e244bf8619254a3d8c8e58bf91bbe37646298e1126223f8c98490d91ecd31be8f58c6f237e4a045b64c6fa6d6376440a861919ce31bc94091be98df2f3c9848d771a96322c9aa4fdda51631f47c0926f16c647ac7b3892f1fba4c247478e970fc231bc8a891531a86069c8ea8d571dee444494c81a719d233847738f59251e315c3558bd7092634bc6968ed30f624c7c8018fcb19ae0544161913919c94756856881303fe47547c19185146242dc87f8151122648e2637cef71b42315497e8f7d189e3d343f08e971d1e3384674929519da33c40e0881509e20e244bf861921b242b46ec8ed319ce46b46374fdda37e3bdc63e92b30f3e48147974bcf92ce2f3a8c6cc571da646347ee9002a54b355c9478c5719d233846968ea5254a400c6d7ce872049424678b9111253633a46708bd709263db494a8da118aa4bf47be8ced19e23ae48488f17237e368462a92fd1efa33ac5eb84931eda2f94708800b1b5e355c6ac92991b3a38445e28da118aa4bf47be8c4f1e9a39ac6748ce119d63b9c7ac928f18ae1aac94a8d991b2234bc6768cf11a5a4c449848e8f21aa49ac8df8f171dee36446cc8583001638445f28eb917ae124c7b68e551e2e46fc5eb84931eda14748bf8f669cab4a2c63e8cf7098639542d18f2f1ece0efc59d8f28a1ab377c6ec90d51ab249ac8df8ef71b22366498893090b06002c5f28eb91b42315497e8f7d189e3d3463e8cf7098639546bf84bf1e5e0efc66a91ad1856467c7ae50d5a51635c486a8f17237e2f5c2498f6d031a45fc7b350d59a3a4b0c2788803248a43546724dafa3d636bc78b91bf17ae124c7b68b2b22fe3d9a6d7d28b1b5e28dc8bf8f669b5f49ac78b8ef7222236bc63e8eb917ae124c7b6903d24fe49bc61a8b631e5e472c7b3931b16ea319c99f8fcaa1232db46298ce7233247ac7c0928b0a3a1a447b38fcb154218fc35290909f033bdc6cc8d91186a2d8c67b8cd4a58733846958d31258531be9aa8f5c99d744445eb849319da33c49948c5319d631bc6ee5189a0064a0a8cccf1717ae124c7b688b501f2466268dd1111ab23c5c9358bd7092637740058e1117ca3db46cc8d910b064c449848e971a36202c5d9800f1fd246246fe8f811bf243647b391a11f3e4a2c61685ed1d29346e78b8d591d1e160c47c8d1b10be2f5c2498f6d1b32364482d90ed1a263a947f18f671faa44443f08bd70926321c32c86db1f964a2c0a88f6b25d5321e8df926b236a3d8c2c18d911b32321c261903d24c631f4797928b1e6e3b4c8408729119e30043be8c74a1b31f8486c4fe39ab246d42c184dd0c7e3f8c7d38f2ea3333d9c937928a98df4a048df4ceb9b42315497e8f7d19d63d34735904b19e233b49948c531b3236447328e9b18de46647458e8f26123acc62b8d772506400c7248c311e8546668258da118aa4bf47be8ceb1e9a39ac7328e9b18de33c4676932918a637648cc8c2b26d9466678b91111cca34bc6958e9b1cd6466402c856b156a2f5c2498f6d2306))) (q (q (ReplayFast.packedGroup 6 0x3c5c6ab9111237e33c46768e5916da2f5c2498f6d1e9e3d9c67591ef1a5e34ac6988ce324e637746698bc920954d4678b8d5718ae33ac9a883831d1e2f5c2498f6d1e9e3d9c8f78da118aa4bf47be8ced19e234b46528fab1e6a3964731927716da3d749459117200634647b78bad1bf242b47198e9722963d32652d2fd18aa36844098ca52159445e78b929917ae124c7b68f4f1ece33ac8f78ce919c2392490c90e119ae3a9465389871e413d3e78b8bd709263db467591ef1b42315497e8d911b323d3c4978a37222e3acc6bb8f1725323b447a7892f17ae124c7b68ceb23de3384674929518ae36646c88ced19e24d4c8e88d5318423d3c4978d2d1a322a447b78e6d26d6200a6a9d0031c9230c47c892f51d4a354c7f5936b1bb22ecc7878ce6a3a3355c6ce935318423d3c62b86ab19c233a48fb8ced1b4233c46968d9b1a32474478b8d5718423d3c5eb84931eda33ac8f78ced19e234b468c8a911ede00244018bad1f06453c7788dfd1cb244446ea8e3b125e124c0d392d9209a377459f8cc71ca23ea46f485e5113a4c2a8e8cf6f19ca00247bc91d11cb1445e9849117034e3ce46bd51179e2e355c5eb84931eda47bc6d08c5525fa33b4678911720c235ea9a8d2991da61ec466b90029b373c5c94c8d571da22f5c2498f6d19d647bc62b86ab19c233a48fb8d991b2233b467890031c9230c47c88edd25ea3a946728f591ef23b9c65393291813334c6048dd8a6a73c5c6ab8c211e9e2f5c2498f6d19d647bc6768da119e24a3c9419329168a4d4c6ec88151e7a143c6cd4edda5323b446cc8d911db9308694c8ce119d2315c35591f71b3236447458e871d023a3c9848c211b2236647479351261130867bc928319ca400c76ecf1d19ae400676e90009e9f3acc6708ce923ee3d3c6d08c5525fa3df462b8d991b2247ac6108e311d163a1c7408e8f261235241298c2f2082402c0638f932005308678b8d571b3a44446f68da118aa4bf47be91eb17ae124c7b68ceb23de3a8c6708ce923ee3d3c62b86ab1a5e34b461092b316da069c9a890911c8238ec8e08e631a2e1b74890841f23b63fa492292e119ca400c7ac92f91dce329c7528cb918662f747e58aed1a81470678b91111bda069c5b68bd709263db467591ef19c233a462b86ab23ee34bc6968f5d1ef24a0c8018ce5238249143d083d3194e0b5c7f48c3317ba32f42078fcb260e2bb448e8ea520ed424678b91111b42315497e8f7d23d6308484892b3034e2f5c2498f6d19d647bc86d8ec918ca368462a92fd1efa31748c18f4c98cb319476089e30fb237747d48e65062e244c59f8f61217931966ea8c64a1b744446108da118aa4bf47be91eb17ae124c86d8da118aa4bf462c8d7aa1b73d348c190db13c6447c6ee50db9baa436c6324d49a53233846748c570d5647dc7bc928319ca42cc801509194f242428c1d11117ae124c7198e512306377286dd0db21214d467598d76a567355c7598ced19d23384678936b1bb220549948ee725663acc5a293511eb94ace9a98d771eb94d4e97e8c551b42345c9a99214a6a3094c9a84c2198423c5c6ab8d911b324c246678bd709263db467591ef25fa31546768da119e24acc78b91bf16da352478b8d571b22366498487731b42315497e8bd709263db467591ef19da33c461090af1e2e3a946c88d9926121dcc6d08c5525fa3df48f58bd709263db467591ef1a8a3c5c8888ef717ae124c7b68ceb23de368462a92fd1efa36646c88eb9031a17649458fcb19ee30d463c91111e2e46d46c88d9917ae124c7b68ceb23de06349458cf70bb23f2c75c8e27020624b49a58f2e9c4f3c5c713877317ae124c7b68ceb23de368462a92fd1fa244448df91b517ae124c6cc8d911d7206342ec928b1f9631ec67b8f2f119e42027e8cf391af531e64168ddd21163a6463c91831e99351679c8d7aa15f35ec39087e120c20f1407490af222d35266c88d9926121dcc6d08c5525fa3df48f58bd709263db467591ef18ae34b46a48d4506c23d346f4850f01d23cf47e88f6523ae398c823928b214a3c5c8df8ed31b42315497e8f7d23d62f5c2498f6d19d647bc6cc8d9119d23384696928b210a31e48f38d1923823d748128ca71d4a3102852ccf7186a479c7ae92831f1a42948014d499e2e1dcc5eb84931eda33ac8f792fd18aa36646c88ce11b4234c46968d7b1afe1c8474b8d4920c237cc9049183113603a42038b431d6a25944ed90bd2466098c7a48cc91986342435f52b3a22e41846bd4ccfa5fa31546d08cce98433c5c6ab8d911b324c245eb84931eda33ac8f78da118aa4bf46768cf1034e445c8308d7a99d744448df8bd7092633ac61092b31bba48ac9408b6ca45744446ab8ef724562f5c2498ceb18424acc6ee8da118aa4bf47be8ced19d233846788d2d26d6376440193291dce3d1c8df8ded236a33b46788dd926524dac4018be11b3236446968a6f17be160c8e58c191a324a2c9108ed3217e278c8414f47a3d62a447b78f47243a30ac68f8d271da63d74945825319bd48ae8df911117ae124c6758c212566377462b92f51c92400c8868f5925023742610ceb318ae36646c88e311d163a1c74792f52612308472490032506094c91552b39e2e355c8df8e6519d62f845eb84931eda34bc6768d2b19e24acc7358e9b19c6460c88e88031ece) (ReplayFast.packedGroup 6 0x33c46768ce919c23b9c9948dd91e9e4a346e88c5525fa35c46d08f7d189e3d346cc8d911e26412c69991191d5e4b748cf87331cb64c22766d1ef1996356a7bccf792506400c766920b1e2e444494d8da118aa4bf47be8c4f1e9a39ac6b88bd709263db46958d311a5a23e4669879321de34548cb81e904360ddc8f58ee325d636547b38fb51f9642fc5699034a417412c6c291191d5e4b743998e5b261242fc7448e9724153b3678b8d57237e33c46768ce919c23b9c9948dd91e9e4a346e88c5525fa35c47668bd709263db46d08f7d23de356c7f78ca70a3a1ad469292bd189e315c3558e2319ca39f48da8da118aa4bf47be8d2d1fd94af696e92bd23d62d5c0f490509a4b36646c893091d123492705c73325b946d608f91bf236a382a711ce23007236ea7f7cf17237e37b46ab8bd709263db48f78ce119d23d3c9468fef1ba1332e665925d237e355c6ce91111e2e375435a851d16da4c5c62a92fd1ae236847be8c4f1e9a3d3c5eb84931b3236446748ce1221e1b747d58f3d1dfe44840a183771db63ccc6ca8ea51f963b4c87891bf0a3a315497e8d711b2a313c7668e851a4a2fdc0538ed8a1e343c44b381c9261242547238e06a4bb4b0c40a4d499d66315c7ac8f5d221a400c666d111237e3c5c6d08c5525fa3df46968e85189e3d346b88ccd1e4e3eac0048f6f23d648847668d491dfe003c79e83771a6239ac695881522aa2f5c2498f6d24ba355c7428da118aa4bf47be8c4f1e9a39ac6b88f4f19da33a46708d2b19e234c469691031d0a3d3c6748ce11a5a3c4c8bd525da3de4b0c152925d1e663a9428c8fcb1db21ce47b391111d82278c78a8ddc999b355c7428e6b1e9e33b46748ce11a5633c46988d2d26d646e46668815223642ac8128b292429440e8dc9103223545ee8bd8f26a207334c8554f318b763cc2634c987046e3cba759cd571d66315c6348f4f22063f3479d900298d33acc6c88d9918d23a246bb930898d33c5c7598d911b3231a4722930917ae124c7b68f4b1ece368462a92fd1efa313c7a68e6b1d2e302c6aa92711a9234946938d710012200c70792c29ccf3d3c6978ce11a56399a692cd9d1a4a36446cc9309199e4bf462a928b1fca35246b88d8e98d33acc6178c689b1f14746c74d499b3a34b49458fe51a4e48827a7cf1717ae124c7b68f4f1ece3d2c6a48e871e2e4d546ab8f1719d233847458ee71b22366462a92fd17ae124c7b68f4f1ece36847be917323d63c349458d1d0012200c6718d7aa6ab36446cc8c5525fa2f5c2498f6d1e9e3d9c6d08f7d22e647ac786928b1a3a34b48128f171bda3a2c9aa8b6d1b42315497e8f7d22e647ac5eb84931eda3d3c7b38ce919c23a941738ca7186625f45ee907e9a933c5c6708ce91a923c5c6f68d571d164d545b68ceb1b22366462a92fd19c233a45eb84931eda3d3c7b38da11efa45cc8f58f0d251634748f78d7d1a5634c47348e631916205479e915506ee2fa46698fb5194e30cc7918cb125b935269418e8b26aa368462a92fd1efa45cc8f58bd709263db467591ef18ae400c6a48e4921ca4bd46534e8b9e2e4a646ea93551b22366462a92fd17ae124c7b68f4f1ece36847be917323d63c349458d1d18ae1aac6968f591eba44347458e631f562f1c0048ce52166400c9108ed324c242fa9aacf171aae37b46c88d9918aa4bf46708ce9252a2f5c2498f6d1e9e3d9c6d08f7d22e647ac786928b19da33c49b58dd9102a4ca47738f5d19164d546738c33196a43028b9cd571e9e33ac6708ce9252a315c6768cf11a5a45cc64e910d1b7e355c8b98c9d221a36446cc92792612368462a92fd19d233846968d9b1e2e46fc888929916da45cc64e910d24f22f5c2498f6d1e9e3d9c67591ef18ae36646c88d2f19d233846968e81178e439492287a11cc63fa47ae8a67194e30cc5e48ddd1cca09bc8668ea515223e448014d9b9b363a1c68c8f6f0012200c7d58e631eba3b9c6718d7a9b7f4dac6ec8dbf160a200c994903f1dce3d74745895d1ede339c8018e491c6936fe6ab9173193a44346c88d9924f24c246768ce919c233c4696936b1bb2205440193291dce3d747458d171b7e3dbc1648d9aa2e73c5c7598d911b3249e49848bd709263db47a791731ecd49e678b8eb317ae124c7b68f4f1ece49e478b8d57237e37b4888838317ae124c7b68f4f1ece33ac8f78ce119d2315c3558d2f19da33c46968ea3231e355c7478ce119d2315c6768cf11a5a4d449248f171aae4a6462b8ceb1d1e2f5c2498f6d1e9e3d9c8f78ced19d233846788fab1cb2398c7ae8ee721c23a3c97e8c551b4234b468c8f6f1006338c6bd50e1a006392490c90e119ae3a9465391c31e41492600488131c323d7477393291bb249245e7928b222e400c68c8f6ea4934bf462a8da11af5463e64e8ce5178e34446a58f5d1dce4ca46ec90e5248a1e8482584f1231e2f745e4886d1bba49247328e991f96434c57c847506aa430a751cf171aae2f5c2498f6d1e9e3d9c67591ef1d4633846748ced19e2443494792a725063d649948d171c3237449018dd9253e30e49738eff194e003c8684d119a2e0b2470c8d10978f355c6978ced19e234b45e34c9d9e2e355c5eb84931eda3d3c7b38ceb23de338467491f719da33c47ac8f791ba23b9c61c9329193a30246534e19a5fa31546d08e1899c7)) (q (ReplayFast.packedGroup 6 0x36846bd8e6b102a4b0c47c86bf054a3bfc0078fab1026050c6ce8ead1a5e34ac7468e97233e399c88e869d215a219c4b391fa9e2f3c5c94c8ef71aae2f5c2498f6d252a47bc6788ced202a4ca46298be51c2a37646ce8c311d663d3c6708ce9251631f495b814b06ba489c77b8f17252a2f5c2498f6d23de33c467690152652314c70a8d9d17ca4adc1ae8c7d237e30c47648ccf1e8a21f47b35227a44e31a46ce5227a44e422c71f81cf251a412c7ae914d221d46fe78b9299237e2f5c2498f6d252a47bc6788ced202a4ca46298be51c2a36746188e491b3236449848bf51e3a3cfa6adcf171b42315497e8cf119da40549948dd91af639ac6b88c5317ae124c7b6929523de3acc6ad8e0919963d72704cf171aae4a646788ced202a4ca46298e091b3a4a547728e3f17ae124c7b691ef17ca30c498a8c1325b9405678b8bd709263db494a91ef1b3a3d3c6748ce1202a4c125fad2991b3a30c46cc8d9126123c748008bf4a52b367461892991b3a4a5471f8d1719a63acc6d08c5525fa3df46cc8d911a5634c47c68d572532367494a8e3f1a2e334c6cc8d9119da34ac6788d311cd234848dc8d17054a4a546698d9d18ae1aac6cc8d9111f2365c752931520323d6473f8e8d19c9365e94c8d9d252a38fc68b8d991b22365c7c88cf91da63864829928aa37346e46ec911b265235f4945933913ae2b2c8e54f8d9eba3e3498a91eb1f2233e4917928b1da635f46948edd22d60ddc8cb8e6b1af53b7697e8c551b4217b46bd4ce599ca3b7498452959aae4a6468b8cd31b3a3acc7a78ce119d2315c3558d991b2233b4678928d260a3d647ae93291bb24a546ab8cf119da33a47a78ce1260a4ca46ec8d171d664a347ae8d211cd2334c6958d311c324a7c40a924f22994a569848c311dba3e446728ea51cfe406268bcd57253236747598f4f19c233a497e8c551b3236446768da119e230c468b91bf25324a546ce8c311c1238fc67e8ee52096472c5f18acb18254a566ce8eb31e9e3384674929518ae1aac6cc8d9119da33c45b68c531ba2352c9b5932919ce3d6440a9305255e33bc688921919c9345e94693051eba4ca48258e691a2e376481b8f911c323a3494f8fab1af635fc74b919f0116399a81bcd9d1e9e33a467084bd0a7e40dc6e94d9d9d66315c6ce9283200634646ab8f171dee33c46768ce919c23acc6ce8f5d1dce4ca46ec8c572506400c7a7928d1a96313c9458bd709263db46d08c5525fa3df46cc8d911a5a3fbc6d08c5525fa35ec6708ce91d6636747ae8d7f194e355c78b8da118aa4bf46bd8d7f1cd633c46768ce919c23acc6ce8f5d1dce4ca46ec8c572506400c627928b17ae124c7b68f7d1b2236646958d3119a645545d98db51aae34c46d08c5525fa35ec6bf8e6b1a56334c8aa8bb319e233b46748ce11d6636747ae8ee72652476c6ec4db59ece2cec6da8cb723d5329e6538f17237e37b46ab8eb318ae33846748d9d1a963d3c7ae928d1b0a3abc5eb84931eda313c9458f251ece316494190031b42315497e8f7d1b32364488c92dd0e6632c472d91eb26123a5c7448ccf0b121ec46014fefa3de356c7f78f8118fa329c8f588f90d6a07a48cc90ed04363be46c1921f26123b4c9434cb7873207a465b4d9d9a2e3c5c6f68d9d1aae3dd46d08c5525fa35ec68f8b6d2442313c9458f4f17ae124c7b68f7d18ae36646c8910d1e2e3bdc6ea91bf1b42315497e8d7b16da39a47a78bd709263db46cc8d911a5e33a46708d2b1a5a3a148558eff22c63b2470c8d6100524c2473d8f671c263dfc79792051f824d24811510da00644349478fcd1a663d648258e091d5e2f6c7f78d7f233e4c24723937723d63c947b38029146e3cc440a8f3d0a1e40bc7608bf918293b0676092dd0e66428a798c0291e623c9c1c48e73240d3c966f68d571e4a382c7104d1f9aae48847a78c5719da33a46708cf11a5a46e46ec9329251e400c7428d1f215548866ab8f17189e4a2c5eb84931eda368462a92fd1efa36446cc8c5719da33c46968d212442313c9458f6f1e2e3bdc6ea91bf1b22366470c93091d922db45eb84931eda4bf462a8da11af600a47b38f7f1e5e0dd490286e11f82408c82b93489edf313c8a6910ea4434dac6ec881510061614994928f20063a149108f6f23d6421c70c92150f4e3c347b35349984e4d228a6cf17054a3484734928b17ae124c7b68da118aa4bf47be8d991a6234b440a841f1e7a3bfc8a68f571df6461c287800f18b635ec7ee91ef1aea23e436e926f1f021afc7b391eb1e9246640a890f71b46156485b4fdd9a5634c46bf8fdc989f313c7598c571a4e348c8c44c4f9e2e3dd46ab8da118aa4bf47be8c4f1e9a3acc7a78bd709263db46708ce91b3236448fb8c8b0bda26346a58f5d26123d9c9468e47099238246ad90a32022382c78b8d571eea3acc7a78bd709263db46708ce925fa315c62a8d991b2233b46958da119e234c46968c8b0bda26347ae928326123d9c773928d194e400c72384c9265238248518dd91d4a23e487751f7a37e37b46ab8c5525fa35c46d08f7d189e3d347598f4f19c233a48fb8c571b3236446768cf11a923744773928d265237647bc8d571e2e33c46768ce919c2352477393291bb23d3c9468dd11b42315497e8f7d189e3d347358d7117ae124c7b68c57199a400c7668ded1aae) (q (ReplayFast.packedGroup 1 0x4ca46ec8eb31e9e33846748d5b251a3d7494f8d571a6234b420f8f57252a33c46769015265237647598ce119d23d3c6ad928d1eba1b7462a92fd1ae2) (ReplayFast.packedGroup 0 0x1e2e34748df8edd1aae46fc6788ced202a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80080000000000000040080000000000400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80080000000000000040080000000000400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact eq.mpr (j7.mpr trivial)
  exact peel_all [8,34,47,58,103,114,175,187] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b57,b87,b93]) rfl
