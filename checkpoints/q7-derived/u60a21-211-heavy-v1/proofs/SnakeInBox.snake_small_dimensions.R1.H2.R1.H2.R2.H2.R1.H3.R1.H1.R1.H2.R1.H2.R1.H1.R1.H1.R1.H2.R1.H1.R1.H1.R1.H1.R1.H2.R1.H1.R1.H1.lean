import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 52642485)) (leaf 4587977)) (.fork (leaf 4374801) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 673) (leaf 29139004465157)) (leaf 15935627749403353115)) (.fork (leaf 437334549187) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1242968575382764907675556167798)) (leaf 72022507970563)) (.fork (leaf 58384725) (leaf 4424081))) (.fork (.fork (leaf 4407775) (leaf 476799378221)) (.fork (leaf 52883652708) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 119311307448473)) (leaf 70926621139049)) (.fork (leaf 44535388905489) (leaf 4276553))) (.fork (.fork (.fork (leaf 54696447) (leaf 7129)) (leaf 792339655980340863884071403552)) (.fork (leaf 46734143692805) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 35736342732825)) (leaf 653)) (.fork (leaf 4473319) (leaf 24740957921293))) (.fork (.fork (leaf 57056031) (leaf 69825498701855)) (.fork (leaf 822053845287203943693542785036) (leaf 131403384971407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 1257824460501553204927940493436)) (leaf 139103322218701)) (.fork (leaf 21441483431939) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1228113899115955198962762645616)) (leaf 5218380)) (.fork (leaf 85214097530891) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 56875785)) (leaf 461765157637)) (.fork (leaf 57105189) (leaf 463107498759))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 99513654550581)) (.fork (leaf 4309265) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 53221707)) (leaf 1138976170883411369896697167948)) (.fork (leaf 57662313) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 112705378295877)) (leaf 110510650499207)) (.fork (leaf 593) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 58039191)) (leaf 139105067163771)) (.fork (leaf 464449839883) (leaf 56335047))) (.fork (.fork (leaf 135805190037703) (leaf 124805778268291)) (.fork (leaf 54494462076) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136904835670185)) (leaf 137997233119347)) (.fork (leaf 453979579121) (leaf 4358465))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 70927023824991)) (leaf 53331750412365)) (.fork (leaf 4538777) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 85221748859011)) (leaf 822024830477183337389646970892)) (.fork (leaf 55269957) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 129207851573347) (leaf 43488321625)) (.fork (leaf 57449295) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 72019286745091)) (leaf 62129454227497)) (.fork (leaf 647) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 42145980485) (leaf 33538661785629)) (leaf 4309293)) (.fork (leaf 4555177) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1208304440598833875863278780520)) (leaf 30238650343447)) (.fork (leaf 57613155) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 698225385127853240133640929290)) (.fork (leaf 1010224360840251973481320841240) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 5218508)) (leaf 123710025179351)) (.fork (leaf 673482905652448238364382035976) (leaf 4555183))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 87421711769627)) (leaf 89620063739907)) (.fork (leaf 473577759523) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1049843277800703140339202981928)) (leaf 4407799)) (.fork (leaf 443643552467) (leaf 132506252353743))) (.fork (.fork (leaf 55220799) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53332287299657)) (leaf 4325661)) (.fork (leaf 64328477483107) (leaf 39192829977))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 841863304062557166928214392852)) (leaf 123709622067353)) (.fork (leaf 136905372803273) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 123705863938201)) (leaf 91819355463811)) (.fork (leaf 58384693) (leaf 66527500509225))) (.fork (.fork (leaf 67626206978075) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57072417)) (leaf 129208120270947)) (.fork (leaf 58384665) (leaf 56711925))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 132506252353737)) (leaf 871577492225609516479488393296)) (.fork (leaf 141303956250817) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 15971647750865510403)) (leaf 629)) (.fork (leaf 4522451) (leaf 4456873))) (.fork (.fork (leaf 17044108140551) (leaf 15976151900248694787)) (.fork (leaf 970605443289509498214958530568) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 46574649350)) (leaf 4555181)) (.fork (leaf 132506789404841) (leaf 133))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 458677773053)) (leaf 4301323)) (.fork (leaf 4497955) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 141304358904033)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 84122371432583))) (.fork (.fork (leaf 70926889525313) (leaf 88521357615255)) (.fork (leaf 141304358772929) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53286355050)) (leaf 911196408632676376074215096368)) (.fork (leaf 812149115309177476872504115208) (leaf 53401953))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 99517815234611)) (leaf 4456945)) (.fork (leaf 4522463) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 55040553)) (leaf 985462536780692576485103419406)) (.fork (leaf 68727060930605) (leaf 4456929))) (.fork (.fork (leaf 49796268086) (leaf 1109271653573446052925511303232)) (.fork (leaf 54532587) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 851768033450251791294591041560)) (leaf 53332555767885)) (.fork (leaf 34636696870935) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 55531042086981)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4432411) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 643)) (leaf 4555235)) (.fork (leaf 129207986053219) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 53565813) (leaf 693292364427729395758477246472)) (.fork (leaf 668530540958600925356459376646) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4489633)) (leaf 4440531)) (.fork (leaf 92918464454791) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 110512261243017)) (leaf 4440493)) (.fork (leaf 4473335) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 141303956119769)) (leaf 141304224555201)) (.fork (leaf 53330676293663) (leaf 136904298930389))) (.fork (.fork (leaf 58384741) (leaf 123705863905425)) (.fork (leaf 80823433846787) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 454113813233)) (leaf 639)) (.fork (leaf 4587981) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 57285435) (leaf 1030033818471898054197563752480)) (leaf 24740957888517)) (.fork (leaf 55530505150469) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 46173003905)) (leaf 55056939)) (.fork (leaf 136904298930329) (leaf 26941055115281))) (.fork (.fork (leaf 44535523156041) (leaf 4342113)) (.fork (leaf 53331750395977) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4489713)) (leaf 45501833335)) (.fork (leaf 70927023349823) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4292893) (leaf 1188490447982663666200514658400)) (leaf 139104127393965)) (.fork (leaf 56908557) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 125908377215173)) (leaf 85214231765019)) (.fork (leaf 4235779) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 109411004637315) (leaf 125907840344261)) (.fork (leaf 4522421) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4260159)) (leaf 4588001)) (.fork (leaf 54909465) (leaf 4456897))) (.fork (.fork (leaf 128108608430249) (leaf 54335955)) (.fork (leaf 4440461) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 18144022454287)) (leaf 4227333)) (.fork (leaf 52212482138) (leaf 55810695))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 68725987057741)) (.fork (leaf 57645927) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 911196409186092210183895384112)) (leaf 464718308107)) (.fork (leaf 7194383321030331514884) (leaf 16223910910703919227))) (.fork (.fork (.fork (leaf 54139323) (leaf 125909316690019)) (leaf 56138415)) (.fork (leaf 1228113899115946189564484649072) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 58219437)) (leaf 121510330736837)) (.fork (leaf 140204578660475) (leaf 139105066262651))) (.fork (.fork (leaf 4571523) (leaf 70927023808625)) (.fork (leaf 455456154355) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4243741)) (leaf 58006419)) (.fork (leaf 58203051) (leaf 56498907))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 70926889590881)) (leaf 54680061)) (.fork (leaf 55073325) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 88521357615247)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 41743278143))) (.fork (.fork (leaf 131403384938639) (leaf 53002939)) (.fork (leaf 1064700371365736244199323451438) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 127007486189767)) (leaf 52822711)) (.fork (leaf 141304224751841) (leaf 4522461))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4276569)) (leaf 970605442699177659059233914888)) (.fork (leaf 458543538941) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 46734412161093)) (leaf 140200686117039)) (.fork (leaf 66526426865689) (leaf 734096635537178628))) (.fork (.fork (leaf 4571585) (leaf 52228882915351)) (.fork (leaf 80814775779332) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 67627817787491)) (leaf 123705863954577)) (.fork (leaf 99509896388629) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4456857) (leaf 47832447000599)) (leaf 35736342700049)) (.fork (leaf 1223161534459014884902752075886) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 693292363247137775041065943048)) (leaf 4325755)) (.fork (leaf 4243811) (leaf 54319569))) (.fork (.fork (leaf 17043571204103) (leaf 4522493)) (.fork (leaf 4407703) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 45099130993)) (leaf 58384717)) (.fork (leaf 623) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118207768879239)) (leaf 473980461859)) (.fork (leaf 132505178595533) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 123708011454617)) (leaf 469282267927)) (.fork (leaf 53332689936415) (leaf 97318524526737))) (.fork (.fork (leaf 4374827) (leaf 440690401997)) (.fork (leaf 4243763) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 114912724066501)) (leaf 43432789811215)) (.fork (leaf 53795217) (leaf 478410187567))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53975463)) (leaf 4522389)) (.fork (leaf 95111849844781) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 106115557138605)) (leaf 42336097181701)) (.fork (leaf 53332555767837) (leaf 12645390409731))) (.fork (.fork (leaf 35738356211743) (leaf 1010224360840251973481186525208)) (.fork (leaf 5014110) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 438945358537)) (leaf 56171187)) (.fork (leaf 124802288099427) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4260113)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716972740661) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 72018481422339)) (leaf 4399639)) (.fork (leaf 124805644050563) (leaf 138004481400955))) (.fork (.fork (leaf 40132468775) (leaf 742796666782183246296282071052)) (.fork (leaf 55401045) (leaf 54368727))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 461630923525)) (leaf 46843117578)) (.fork (leaf 127008828317795) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4473257)) (leaf 673482905652448238364382052360)) (.fork (leaf 871577492225609516479488393248) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 53332555702301)) (leaf 911196409186092209084383756336)) (.fork (leaf 1158785629363652716749034520660) (leaf 132506789404873))) (.fork (.fork (leaf 107211712913411) (leaf 53746059)) (.fork (leaf 4506061) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66526963769429)) (leaf 4210987)) (.fork (leaf 51407077454) (leaf 4276579))) (.fork (.fork (.fork (leaf 4506029) (leaf 58384705)) (leaf 69823350956087)) (.fork (leaf 18143888236565) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 44535522664463)) (leaf 436126442177)) (.fork (leaf 50601672770) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 48453926946) (leaf 55827081)) (.fork (leaf 121509793341517) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 123709085556937)) (leaf 69827243532351)) (.fork (leaf 457201197817) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 55450203) (leaf 871577492225609516479219892256)) (leaf 72018749874179)) (.fork (leaf 58384761) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 86322064891931)) (leaf 131407143362735)) (.fork (leaf 4588017) (leaf 53328528777233))) (.fork (.fork (leaf 136905372803241) (leaf 66526963769417)) (.fork (leaf 68726792233005) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55630449)) (leaf 57088803)) (.fork (leaf 1010214688548219814063071363096) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1129071441495734758279226654792)) (leaf 106114751766697)) (.fork (leaf 53959077) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 137996964618331)) (leaf 931005867666333555936184696888)) (.fork (leaf 138001260109979) (leaf 54548973))) (.fork (.fork (leaf 4506083) (leaf 127008828055651)) (.fork (leaf 72019286728707) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4292891)) (leaf 136904298930377)) (.fork (leaf 464852542219) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4587983) (leaf 55089711)) (leaf 35737416605713)) (.fork (leaf 85214231748619) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 53762445)) (leaf 599)) (.fork (leaf 123709085556881) (leaf 476665144109))) (.fork (.fork (leaf 57465681) (leaf 1005262323854377006304043515926)) (.fork (leaf 645) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 76424849481731)) (leaf 55253571)) (.fork (leaf 53330676293661) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 455724622579) (leaf 112713163448397)) (leaf 135805190037671)) (.fork (leaf 58399683) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 34636696870927)) (leaf 16228362279233740827)) (.fork (leaf 112707257344069) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4571561) (leaf 68725718491165)) (.fork (leaf 132507057627309) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 625)) (leaf 114912455172233)) (.fork (leaf 136905641205941) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 585)) (leaf 767577834835439091427274276886)) (.fork (leaf 4506001) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 4260135)) (leaf 1049843277800734667185996464168)) (.fork (leaf 16228415060087103611) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4440533) (leaf 54172095)) (.fork (leaf 58186665) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 97318390276241)) (leaf 443509318355)) (.fork (leaf 113811198697607) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4227393) (leaf 732911281978543932467369508872)) (leaf 125909315919971)) (.fork (leaf 4424129) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 5021876)) (leaf 55958169)) (.fork (leaf 66527500738601) (leaf 4440549))) (.fork (.fork (leaf 4407791) (leaf 14844413698051)) (.fork (leaf 434515632827) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4538831)) (leaf 114912724066449)) (.fork (leaf 1247920940039705221736103870584) (leaf 55530236715013))) (.fork (.fork (leaf 70925010280529) (leaf 1242968575382764907674482425974)) (.fork (leaf 473846227747) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 120406926254107)) (leaf 70926889394241)) (.fork (leaf 631) (leaf 43354087511))) (.fork (.fork (leaf 120407060602907) (leaf 136903761928345)) (.fork (leaf 4497955) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 35736342749209)) (leaf 132507192058031)) (.fork (leaf 876496006111077417330701516834) (leaf 4473289))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 47380054034)) (leaf 132506789159081)) (.fork (leaf 68727597867061) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 127005338443943)) (leaf 130304007577645)) (.fork (leaf 44) (leaf 451160662759))) (.fork (.fork (leaf 123708011454609) (leaf 122609976631447)) (.fork (leaf 131407143526567) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 107212249784323)) (leaf 136905775440087)) (.fork (leaf 100617059377319) (leaf 4571545))) (.fork (.fork (.fork (leaf 4260137) (leaf 53332287348761)) (leaf 4522465)) (.fork (leaf 123709085196433) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 112707257475149)) (leaf 53942691)) (.fork (leaf 1005271995260933923337441165334) (leaf 4555189))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 5021748)) (.fork (leaf 122606352326811) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4522453)) (leaf 965653078595662189055595044870)) (.fork (leaf 1064685864255900868649226977326) (leaf 42414448713))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4571567)) (leaf 31339772813337)) (.fork (leaf 16079734143533146123) (leaf 128105521160329)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1109271653573455062323789299776)) (leaf 673482905652376172523805573128)) (.fork (leaf 4374789) (leaf 4342033))) (.fork (.fork (leaf 4292987) (leaf 4538755)) (.fork (leaf 124802288083011) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 130306155323469)) (leaf 4530727)) (.fork (leaf 575) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 56924943)) (leaf 435857973953)) (.fork (leaf 138003407855771) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4268551)) (leaf 95115071070253)) (.fork (leaf 29138736029701) (leaf 5014111))) (.fork (.fork (leaf 55614063) (leaf 475322802985)) (.fork (leaf 136905372803303) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 56154801)) (leaf 1247920940039705215139034103928)) (.fork (leaf 42334217707533) (leaf 54729219))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 135805726941411)) (leaf 140204444672231)) (.fork (leaf 1188499817268455153417153937504) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 827006209981051255601953849414)) (leaf 141303419347153)) (.fork (leaf 1079557465668652625655670014100) (leaf 470624609051))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 85221614641283)) (.fork (leaf 106114751783085) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4358445)) (leaf 4407783)) (.fork (leaf 4571529) (leaf 4522487))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 980510172086854270676569718796)) (leaf 4268551)) (.fork (leaf 140204713140347) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1010224360840251973481320742936)) (leaf 1109271653573455062324326301760)) (.fork (leaf 132503030833297) (leaf 57252663))) (.fork (.fork (leaf 44964896879) (leaf 62129722466349)) (.fork (leaf 139100905971885) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 970595771292620742025836265480)) (leaf 119307280490633)) (.fork (leaf 106115691372719) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 56515293)) (leaf 4227357)) (.fork (leaf 583) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 58384737)) (leaf 58383297)) (.fork (leaf 136905775308983) (leaf 58384657))) (.fork (.fork (leaf 134702591025205) (leaf 140204578398331)) (.fork (leaf 1119166712108040132263515553860) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4424089)) (leaf 120407194820635)) (.fork (leaf 48051224604) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4555257)) (leaf 56351433)) (.fork (leaf 101716973658265) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 57629541)) (leaf 18144022437905)) (.fork (leaf 130303739076653) (leaf 54628696190))) (.fork (.fork (leaf 123709622493337) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4243717)) (leaf 54876693)) (.fork (leaf 72022507954179) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4522401) (leaf 137997098901595)) (leaf 671)) (.fork (leaf 76425118900227) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 136904835915945)) (leaf 110512261111943)) (.fork (leaf 117111747322053) (leaf 58384765))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 136904835915977)) (.fork (leaf 437603017411) (leaf 88520417992841))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4538849)) (leaf 4587989)) (.fork (leaf 4473239) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 51809779796) (leaf 106115288703129)) (leaf 58384669)) (.fork (leaf 4424105) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4473303)) (leaf 52231030431771)) (.fork (leaf 439213826761) (leaf 53188935))) (.fork (.fork (leaf 15940131898786537499) (leaf 467805692693)) (.fork (leaf 35737416605737) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 118209782145159)) (leaf 4522397)) (.fork (leaf 4473321) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4506097) (leaf 89619258433539)) (leaf 470758843163)) (.fork (leaf 112711552868493) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4358443)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 4505999))) (.fork (.fork (leaf 55531042021381) (leaf 48185458718)) (.fork (leaf 732911281978543928618877485064) (leaf 16223858129850556443))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 62126769446957)) (leaf 4456961)) (.fork (leaf 140203907735727) (leaf 442032743119))) (.fork (.fork (.fork (leaf 54352341) (leaf 4456849)) (leaf 141304224751809)) (.fork (leaf 70926889525345) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 66524279119897)) (leaf 4571537)) (.fork (leaf 4358441) (leaf 125906229502117))) (.fork (.fork (leaf 88521357598865) (leaf 57731139051561)) (.fork (leaf 4456887) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 57990033)) (leaf 124808194449539)) (.fork (leaf 53205321) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 437468783299)) (leaf 4473301)) (.fork (leaf 100617059360903) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4563499)) (leaf 4342043)) (.fork (leaf 911196409186092210184164016208) (leaf 89619526868995))) (.fork (.fork (leaf 122) (leaf 472369652513)) (.fork (leaf 1129071441495703231432567619656) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 42334217674757)) (leaf 35737953542169)) (.fork (leaf 827006209980988204657079271438) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 4407727) (leaf 473711993635)) (leaf 41877512257)) (.fork (leaf 4473315) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 443777786579)) (leaf 4456953)) (.fork (leaf 4456905) (leaf 16512123694669062235))) (.fork (.fork (leaf 4424109) (leaf 681)) (.fork (leaf 99517413531813) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 123705863954585)) (leaf 69823350956063)) (.fork (leaf 141302345474209) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 54499815)) (leaf 87421577486363)) (.fork (leaf 30238247673863) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4440501)) (leaf 136905372803301)) (.fork (leaf 127007083520135) (leaf 51272843340))) (.fork (.fork (leaf 112706183635021) (leaf 117110136316053)) (.fork (leaf 615) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 445120127705)) (leaf 4276521)) (.fork (leaf 137997233119323) (leaf 4243813))) (.fork (.fork (leaf 106115288719541) (leaf 62128917192781)) (.fork (leaf 141302345244833) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4506057)) (leaf 53332287332425)) (.fork (leaf 95117218521101) (leaf 4473271))) (.fork (.fork (leaf 130307497500845) (leaf 4555265)) (.fork (leaf 99509627953173) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 112705378295821)) (leaf 46732801122309)) (.fork (leaf 792339658304644129070137147440) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 737863646672391243276268879882)) (leaf 136901614280857)) (.fork (leaf 4506031) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70927023808609)) (leaf 51944013910)) (.fork (leaf 95115071037453) (leaf 4522489))) (.fork (.fork (leaf 52228882915343) (leaf 4325657)) (.fork (leaf 35737953558581) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 87421577420827)) (leaf 107211175518211)) (.fork (leaf 4276505) (leaf 4227345))) (.fork (.fork (.fork (leaf 58384681) (leaf 85218258296859)) (leaf 732911280207620468745741565960)) (.fork (leaf 935920755438411884356153589818) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53332287234073)) (leaf 99513654485013)) (.fork (leaf 31339638497305) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 18143888220177)) (.fork (leaf 66526426767385) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66528037642341)) (leaf 35736342749201)) (.fork (leaf 62125695672361) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 53598585) (leaf 141303419248833)) (leaf 53582199)) (.fork (leaf 655) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 990414902064898750246649167888)) (leaf 1188499817268446144018875940960)) (.fork (leaf 141304358969569) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4391269) (leaf 132507191861423)) (.fork (leaf 792339658304644129070137081888) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 469148033815)) (leaf 106114751766673)) (.fork (leaf 4530727) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 56367819) (leaf 4489665)) (leaf 57269049)) (.fork (leaf 48934106505241) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 66528037642313)) (leaf 4596271)) (.fork (leaf 4325697) (leaf 62127843418185))) (.fork (.fork (leaf 31339772813353) (leaf 4235779)) (.fork (leaf 457066963705) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 62127843434573)) (leaf 98)) (.fork (leaf 1178595087991454503741959667804) (leaf 58384695))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 633)) (leaf 74225826193411)) (.fork (leaf 62127843385361) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 577)) (leaf 4456879)) (.fork (leaf 53008689) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 136905641074869)) (.fork (leaf 123709622493385) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 43435608825863)) (leaf 1084509830362490931464203714614)) (.fork (leaf 55528894341157) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4473333)) (leaf 55433817)) (.fork (leaf 4555201) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4366867)) (leaf 129207851311203)) (.fork (leaf 99509359501333) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 442301211343) (leaf 138001260044443)) (.fork (leaf 4407759) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 1138976170440675999679115264076)) (leaf 138001394393243)) (.fork (leaf 42686259806) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1105924)) (leaf 44535523156043)) (.fork (leaf 83022322917507) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 97318389293101)) (leaf 70927023743073)) (.fork (leaf 58022805) (leaf 4243757))) (.fork (.fork (leaf 138003407790235) (leaf 18144022437911)) (.fork (leaf 24740152582149) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 673482905652448238364382052364)) (leaf 4260161)) (.fork (leaf 990414902064898750246514917392) (leaf 466194883345))) (.fork (.fork (leaf 70927023808577) (leaf 124801348558915)) (.fork (leaf 665) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4588033)) (leaf 112707257376845)) (.fork (leaf 4424133) (leaf 4456855))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4424141)) (.fork (leaf 827006209981051255601953816590) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1163730740281207899548793618518)) (leaf 132505178546321)) (.fork (leaf 4473237) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4538837) (leaf 1158785629363652716749034913876)) (leaf 727958917284696619459446849542)) (.fork (leaf 16516663028424859803) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 649)) (leaf 53330676293649)) (.fork (leaf 99516339658901) (leaf 64328208916533))) (.fork (.fork (leaf 55530505183301) (leaf 4555191)) (.fork (leaf 1228113899115955198964373258352) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 141303956299993)) (leaf 693292364427837485998026178568)) (.fork (leaf 4522423) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 657)) (leaf 97318390243373)) (.fork (leaf 130) (leaf 138001528610971)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 812149115899509319876720754696)) (leaf 56892171)) (.fork (leaf 88521223381137) (leaf 4334095))) (.fork (.fork (leaf 136901614280873) (leaf 141304358969537)) (.fork (leaf 16516627844052246619) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 43431850270727)) (leaf 4309253)) (.fork (leaf 461496689413) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 470893077275) (leaf 132507057823917)) (leaf 1267728283084220674327277207680)) (.fork (leaf 1030033819615609698666218127392) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1247920940039705221737177874552)) (leaf 62128917192777)) (.fork (leaf 45636067449) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4538769) (leaf 990414902064898750246649135120)) (.fork (leaf 138004481663099) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 16084304263614980227)) (leaf 955748349207967563039883952259)) (.fork (leaf 99515801968661) (leaf 57826173))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 140204577906811)) (leaf 4506089)) (.fork (leaf 16079778123998781467) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4440525)) (leaf 123709890928845)) (.fork (leaf 137997098901619) (leaf 4260121))) (.fork (.fork (leaf 132503030849709) (leaf 55777923)) (.fork (leaf 4505993) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4489645)) (leaf 134702322458677)) (.fork (leaf 469013799703) (leaf 4440517))) (.fork (.fork (.fork (leaf 42817151055) (leaf 66528305913909)) (leaf 455590388467)) (.fork (leaf 70927023611969) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 112706183602251)) (leaf 4473241)) (.fork (leaf 4571549) (leaf 102814874558491))) (.fork (.fork (leaf 95111044505613) (leaf 38655893521)) (.fork (leaf 56531679) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 92919001325703)) (leaf 439079592649)) (.fork (leaf 106113677861009) (leaf 55990941))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 138003542139035)) (leaf 1178595087991454503742496538716)) (.fork (leaf 101716973494325) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 124806046703747)) (leaf 250)) (.fork (leaf 120406926319643) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 53017886822) (leaf 4210983)) (.fork (leaf 62129453998121) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1267728283084220674327277469824)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4489679) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 4563499) (leaf 127005338427527)) (leaf 46440415236)) (.fork (leaf 48856629288) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53025075)) (leaf 4210959)) (.fork (leaf 53823291506) (leaf 55417431))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4424117)) (.fork (leaf 35736342732817) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53331750395921)) (leaf 58384685)) (.fork (leaf 1049843277800734667185862017064) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 43756789853) (leaf 96218610196615)) (.fork (leaf 1059748007188411278803332268172) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 464584073995)) (leaf 85218258313243)) (.fork (leaf 110511187435657) (leaf 440556167885))) (.fork (.fork (leaf 56548065) (leaf 4440451)) (.fork (leaf 52229017165851) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cf61968a3d147228cc53486ff1206149c4c28b2f0c522cf423a4b53959e20a430484cf168a2b2c562852b07f22d4c57f894116062b2c1228175160e195417c8b09080a0afc19c8515085a09840978b5096a70adc01a837d04c20afc09789f9164f0e0459381de96a312540ef4b4590122b2c5a24b4f84a21bf45598ab7101d2d360e08acd1697087c0ef4b49959a2d1e4048b4590ce077a5a1c97d1306261c4c486a4960f2bfc4a08a1b142e09140ba8655160d2d064768b3f8a4e246a59ec861077929a6596832d016a1bfc33585270b56246c5348b3b84362cd259cc5670a560fe44fc837d057d2cde44b859f04ed2cd645f8b3512ee25e4424847500f2109259acafd100203b439c8079109225fc23a4a5f84e6297c2d54b338bea2cb60f48b318f46086c45f8b2f166225e44bf8b2c96632cc414b86cb0f460c0410d890300f228d423a4b3181da10944008afd12ee21245168a2f08ea240c2e283010d952cbe4bd8981165b24dc57e884916571ce44004b29856e0df41fc4b27892a1d02592cb03080a0ce458b812f04c2145415f4b2392fa260c352818c9643298c5358b1c963f0fc43fd84d90816298c535814100c615e43aa8b1e962b20242b388670e822c5258fc955005e165458ec5ab134a09ca58dc97d130624dc57e884900b6200439c8b19877a11d258bc159085a172c24a8b1587022b040ef4b13843a0172588c8bd14c12c3e2e18a618dc60f52586cb0d134a26b41398a6112052c362d58a5f14ce09cc4d3890296170f8450986f29613285450c8b0787c22bac3794b05857e28544148aed07c12c0e4708b01910a2bfe4a0831c95fb192429f4afb89be1ad40cd4af989be0ebc0cd4af789be16cc0cd4af589be0a140cd4af389be1ca40cd4af189be03740cd4aef89be1fc40cd4aed89be13840cd4aeb89be0d4c0cd4ae98a7216c2573c1fb0b612b961ce85b095c724bc2d84ae18e4e1eb426f4adf8a3a1c9a56ec1e10e4d2b6e1c1872695b300f43934ad792261c9a56ac79b0e4d2b4e33f872695a31c9c26b8416959f1c9c0c88416959b1c9c2d6841695971c9c13a841695931c9c2048416958f1c9c0668416958b1c9c482841695871c9c174841695831c9c3c48416957f137c0db80d8957b137c1b180d89577137c00c80d89573137c4af80d8956f1c9c395834e956b1c9c20d834e95671c9c071834e95631c9c3fa834e955f23542d84aad81b2175c26f4aab81b20ab426f4aa981b21d3c26f4aa781b210dc26f4aa585a616c2551c7790b612a8623385b0953f04c42d84a9d907a16c254dc52d0b612a660f785b0952f1a542d84a95872616c2549c04d0b612a461bf85b0951f16c401c8282951b16c41798282951716c43cb8282951316c42418282950f16c42a78282950b0d3c050872695070d3c46f872695030d3c2f0872694ff0d3c15a872694fb0f0c06c4a7b918a036253cc5c901b129de06c80c30fdd29d606c88fd0fdd29ce06c86070fdd29c606c82df0fdd29be06c877f0fdd29b606c84730fdd29ae06c813b0fdd29a606c88470fdd299e06c853b0fdd299606c81fd0fdd298e06c869f0fdd298606c80550fdd297e06c89310fdd297606c872f069d296e06c80e5069d296606c87f9069d295e33485b094ab0cac2d84a53869e224406c4a51869e164c06c4a4f81d60d3a526c7ff069d292e278834e949306e41a74a4780360d3a522c675069d290e19b834e94831f641a74a3f869e04dc0004a3d869e210c0004a3b869e14c40004a39869e07d40004a37869e1a6c0004a35869e0e640004a33869e013c0004a31869e24ac0004a2f869e18e40004a2d869e0c2c0004a2b889a066a514c1110335289e488819a944b18740cd4a23833625bc26f4a2183361a1426f4a1f868e066a50ec19b115a137a50dc19b04f6137a50cc19b0822137a50bc19b1216137a50ac19b05de137a509c19b0f26137a508c19b0f4a105a507c19b10ca105a506c3cd0505282e04682829413174c1414a0785520a0a502c7490505280e13884169403105c29e872693ff080c20b49fd882e0e8c39349fb882e15dc39349f9882e08d439349f7833604cc3f749f5833607c43f749f392a20a0a4f8c15f050527be435828293db15b414149eb844e0a0a4f4c6d90505279e1e5828293cb0a0c03585b093c70a0c45b85b093c316d414149df85060a1c2d849dd8506138c2d849db8506067c2d849d985060d542d849d78506001c2d849d5850603442d849d387e60a0a4e8c4cb0fdd273e0c387ee939b22743f749cb8b4a1fba4e4c2690fdd271e38a87ee938b0ffc3f749c3817e1fba4e0c8f90fdd26fe30087ee937b18ec3f749bb861a1fba4dcc7ef011603624dbc7ef119a03624dac5d10fdd26ce3f780fb01b126c63f784ff01b126be3f7836d01b126b63f7801f01b126ae3f7894701b126a63f7832101b1269e3f787c501b126963f784b901b1268e14182fb0b6126860a78282933f216c141499d8ab20a0a4cdc213050526663608282932f0edc1414995800216f43f74993844200024c8c6d50001263e0008447069d2636000881d069d262e0008517069d26260008037069d261e0008619069d26160008795069d260e0008481069d26060008851069d25fe000854d069d25f6000820b069d25ee00083ad069d25e60008069069d25de00088b5069d) (ReplayFast.packedGroup 6 0x4fc1a84cd985c21414322809294bb2454600cc0114b92af63fd84d908162af266bc3490c05331e50c8aef15ea2be41f086f3198e20a266ac6ed11e6206c3e94b0989660f742c087bf1611334e13385e498fb2edc63e4a518692232a5d6ca511759307e60f82be99a31c2c3b34ccf856219aa666c14b00da128412684350cbd325664a82be9997128421a4c618ebe1aa2653c65f194d31a63fd84d9081605040318c691662318438c4cc984ce23ea663cc1b0a5616041fc84450cdd331634986d299870fe42954b218ff61364205814100c6269443d810514d219ac5904cc1880a32c2630cb1918c20cfa58ccbb5163132fe0a0806310f532f647f89329977258c1508cb982b22c165828b0304c132ce20e83450e361e341d4816b11b625546594ca381561f246518812996f15cc08e8435196b197c37c4cb387e216540178b209963197c1cf8caf8ae610d2656c049195731ec3014ca9968e1f7401d4ca7849a01b2580c37d1602029a652c89b0ee9328e2b98875086a052c32f8c9f049a0a2c0364ca18992190a64fc90f161e186a64ec71b0f19326e476841d068a1c6c3c683a909560ac4196866b0dfe2c8264cc40b0282018a64bc36902b532565778af907c22ca64148aff165214aa55ec14100c6318252eca5d156e2af40d04c9381ea2282648c6e5019e151449d4c8f8e82133a582c1ed025e2c141fc4c8d82b6322e1b4833c9913076c5484c7d80de24b463e86bc95c32b841b24c87934a06c445480cf14d615142d5893b16661b9421e4c85982610a2641c9371091320640987c898ff13240ce4c7d8ebe0b6a63dc349107131e6231812a98ab295462a4c77976a065a63acaf115ee0f843798c1b0b0130be636897b18d2149c5378a73185d31ce51083b098e320144ee829a94cf107434181a894d32cb4534866b1206299c2d54c6f89ba291413f49c182d227041184c6d98d2149c58f81270ff61364205814100c615e41588b0d10c224dc5378a73165e30ba635cc2d120531a63fd84d908160504031857905620cb447686ff0cd62c82633ca2d08e9319629386ff04e5318e2618b33165a2c82630c87b087a130c5998b2d164130d661a897498bf313441c4c5d91361c0a62dc357027e212a58ccbcf0fd52cbe4c28b19165d31665cb82990e8e0e9a586c32d0c520e2c29388ed0dfe19ac5864c578afe1faa62ac6150325314e4188a6098a328cc51c8b34989f2954574842105da1dca4ebcb630e6a298441889d7134227cc4db854b00ce03fc0fb873f16b531361a4897498971d7c4774c498d02311e1b483d6988b14845304c4391360d5a620c4c909d530fe3288230987b18543b94c3b8e6a298261cc75f03b930de3018c358692004259eca3d1472240c4c289ad165e11d459e83bd161a21843358c330c512d064d289a70b56240c3358b40986723b42934c31820a0cb459686ff098619ac293843d0b5606344d68a31185f240c59a8c2d9236086a615ca31146e2cd2614c38103be219c07a4b0590522bb45798b0518361bcc5098a19184d2c163378445048a160415b837d1609309e1f082bf15fe309615b837c9847306c3794c21958a2b2c5934c1f848a0adc1be83f9072214ac479882912b62bb460ec4450b020f8260dc9410ca92bfe57f817496032c040514b338f9e2cca596c0b516592cc641a8b3094c308dc5304c198132236260bc5db055d30563a884389827040440a4c118a16074a607c377005530364a7866498170c9c3e64c09898205fa603c88f0b21301612886fc98070fb40584c0191d217c25ffc2c50edd2ff622c811e97f7245c3114bf985fa1e725fbc48902a12fd642e855a97e708543624bf1877601d25f7c0e90ff92fb627681b497d70d8400a4be992ba19c25f3c3330fa92f9644b859e97c7098c3874b11898a2c425f0c59716212f7e12e8b1097bb1c1c5884bdb8c921ae25ecc64907652f5e58883d30b612f5658880950b612abe5578b1097a7141c5884bd1839e2c425e7c37316212f360138b109797252c5884bc98cc22c425e3c7cb16212f160bd8b1097870a4c5884b0f96221cc45874bc19622107c5874bbf9622039c5874bbd962206cc5874bbb96220d7c5874bb99622004c5874bb796221bac2d84bb596220f6c2d84bb38c9201c25d8c5bb16212ebe1478b10975b19244a94bab8c9220ca5d4c6490a492e9e3248388974b1924237834e97471a3c5874ba1808e2c3a5cfc91f161d2e763168b0e97370c0c5874b99961e00b414149f393e62c3a5cbcb0f0cce0a0a5cac8eb161d2e4e2f98b0e97230b1c5874b8f8ee22c3a5c6c45b161d2e2e0908b0e9713148c5874b8783ce2c3a5c2c387161d2e0e5888673161d2e065888335161d2dfe3eb8b0e96fb2c3c2638b1096f72c3c2d08b1096f32c3c1328b1096ef2c3c3888b1096eb2c441fd8b0e96e72c3c05d8b1096e32c3c16b8b1096df2c3c4948b1096db2c3c12b828296d72c3c380828293a7274c5874b69961e09bc5884b67880e2c3a5b2c0c7161d2d8e4808b0e96c3182c5874b5f85c62c3a5aec783161d2d6e32481c296b317bc25e85050dc208bc409814b0f9221041f3806c96af2c7c0934b25905a1dac37c828d0cbe27ec21a8b25073e15ca5aac01116a30d2424f4b0396062bfc4a080350a2a0adc15f824502ea19545844b138e8e2c3c4f989ef1625)) (q (ReplayFast.packedGroup 6 0xfc40938a75167628c40c68a7514e229b4532843d18622ccc58e4b3b96822cea534c1d70b55349e51f8b43051a349c08e8a1714361be45348b49168e2c9a534ca690cbd35ae5408a7f039a2f4426e4d67947e2d0c1468a3714622cd451d851f1ace1afc3968b1f1542049c6b5860e9983330437c4d7f92f61fec26c840b0282018c2bc8a6b14de29cc2d58c1b120535f665281ae9af726dc0fb4cf3942a284c6794d7995722afc3b94b158dbe2eec4694b45905a2d1437c89fb0cbe2c5453449f793ee27d450484d5092135de48d85629aeb1f845ba81a716b612d41514d7391c61adc4f04d7180fa33662a4847a99372fc42ae4d699ad22182691c0410a3e348c2f7828d097a326c4508cd898530b8461488a09adf1b844094b0196020afa640c0ab0dc23202670c44f16ea17a26aecbef1ab930f65728c3c9a4701042f784bd0a0a024c32282e1114227ec69184cf11fe24cc37088130f9202ac28f828d15962b3c6708b4a9adb1fec26c840b0282018c2bc89a9135e298c5358273183616aa6b5c043091a05545978d698716240a62eca910ee631742244b458ace10b419c80c503fe059c15580250b1a20b43b586f9051a197c5a28a69886a133c2b98609073d29865b681990fc20d64290873514c133f60768425100221244bb8afc968f27e4594cc1f1652308a693ca3f159a2d0c693828d0672047437c865f086a15cc1cf8609080a133c17c8af9168d2c265848cfc96431b3c1d04b0d8ff61364205814100c62c7c0938a3710f604145868861165e298c3fd84d9081605040318a31146e2cd410d8a3b1206246c29388ed164221ec53482729acf078c42c8c2f163e06340938a3f19d60a346b2c51f04212c2e5008bef16d624f40a188e3101619ec5ad8b7d0fc1326664c857899ab0f8437987bf19a9297e19688ed0dfe19ac52f4c1b965a19ac3aa82b1005e1bfc293891b04362cd4518818c99c7287450d8a1715ee308c6714c25955e2fd43ef4b07943a2c1c61282be967f28cc617818c969b28fc5a18b4d051a22841c282e10bde191425e80930a0933ae6758d62968329d45388a6d14ca0cb45868b4110c209cc59786ff167e240a57fcaf515de091457f8c1b1615358e0d888a9019e298c2a2827312761b945344c3f93e21cec61f4d61992e1a026afc46306b929a659684c3020a10f4586818d10c228c451b8a3b165e30c44dc8a689abb1e8458c4d5b88262ef44574d5397ea2e5c6a94d598ec216dc0894d578016099c0958c1315ca09ac04389209aab304c572826b119224826a9c803171a15026a8cbb50fd630d459b4c8b99160f5a6a7cae9186e2cda6a6cbe90225318663081dc98a71cd46294d4b90b21cb26a4c2450bc5351e0bc87bd116135162168cfb1592077a574cab1156607e268ac84d1a292f5e5eb842115d22082658c16b11b52c9617c8cbb03fe059c15580250b1a2c925a9cbf5155e1f7c1bd84d298430d243f44b258ed62c94610828c964b0be465d81ff02ce0aac012858d105a2c9437c8b5319612ca65758af307c22ca415f4c7b98f61fa26a1c28b1a6e24b466487ae9a2722545fa8aaf124e344c68b4d4197ea2abc252808704d6134c4908d3f98f2002a69ec43d166616aa663cb5112cd2ce64fc8b0499d32ce46744d1597ea2abc24c84211a2934066808a13183d341e0bc8d0695f32be4414852b198e0fe265fc40b197e0cfa69dc8731a730da40564cc795ea331a69bcbb110821752663ccc71426285437982bf183632561be8245056d331e6638c9499c72bc457d8ce296972d2c0e04d35888a0f742c087bf161534ae349821e99e72bdc6958cf29a671b8407e4d31962a133a697c2b90012287a696c809099d31d663a84449877148461d4d2b856e1bcc60d82449a1b2bc46868cf29a532ac4559869c99f3019467c4d0199fa0fe41c8852b11e620a468082be98fb16e463e4d27959a10b467d81de9a4b300c4b84d2390122d1c3698ac919c134864ad80b89a3f13240d24cf995262ed42d3850319f2012268ecb45099d32de65b828c9a3730543744d198ae61d341064cc3998620a268bc927112a129a68ac4a71a27316c2d44cad899a2a646564d11814e0f8457f85e29a1f017c1bd89389a1b0f8457f82b698fb2f7c32e8c7c9a171b0c5e14cad904a1bd465680509a1315cc21a865f049a01b405589490d761f2440988751946052c28d828b07fa02dc58b4d0785760142682c51b069202da681cb49099d34064ad8af319ff111437987bf07b933f62598245056e0df415f4ce9885a32e42b38381158633a258bc461151e04a2581cb030b352c165828b16997732ec1364cb99972172a67dcb05092933e662f827e98532b1c5668c2899bb337440d4c21960a27e46104b3d91e6256c15f4c9b958a2b3c1c08829057e03d44ad86d311e61a4a55ec1e30aae10741a2871b0f1a0ea42558abd19360ac435f85270a3e0a346288c2d1679339e673892c99ef0a3467ac51f0d7d33ce57d8ce899e30d2428d4cef8f5e33b6231800299d728dc5188b35043628ec0d888a9019e29ac2a28b4112761b940824a27981a198c51381d099d30afc414837d1985339e2008c7f1161339660c852e99c70f8415f88290b021a4c222895b11e532de1cf8cb699c31a4c4144b27960a2b1c5668b2699bf1f241f34cdd8de61efc3764cdb8182) (q (ReplayFast.packedGroup 6 0xbc45bf4e0d88fe2782705c1391af538262388d7a9c0f14cc6bd4e058a9635ea4dac86d1369380e24d89b49c031d0c5ad4dff89f22d6a6fec06716b537ee3fb8ad29bf316fc5e14df787722f0a6fac81f1521262e03b898a9be7168c5d24df18fa623ca6f7c1c1114137b63e480aa9bd710741a24de98ff613626f3c105065931f61f8812695fb123457e4d7590c22bf61de8afc9a9f2fec6a74b0b9aea2c2a67ccbef19f134566068d1499672fbc6594d17981a345a500cbfb14022b9c63e4d5997d235624e0cbe5138129865038a0108a22e845304d0f981a343a69bcbe91a6d379660989209bc7304c3484de1982618ba6efcc13071d3776606805e9bb730341894bfd97fa10fa6eccbfd0ead375e5f488e49bab2fac3364dd397ca229a6e8cbe50b5d373e5f287e49b9b301c4344dcb97ca1ec26e4cbeb0065371e5f487609b8b305c2564bd597aa06fa6e1cc170e41370660187989b7f300c17a4dbd981a192a6ddcc0d0f6536e65f483d09b6f2fa40484db5981a129a6d9cc0d1271301660281c69b632fec1cd4daf97f624b26d6cbfb03f136ae5fd80509b532fa42ea4da797f614d24c5c98b0845369660b80d49b472fac4ac4da197d60cba6cfcc0d129936765f481129b3730340e84d99981a14226cbcc0d06e936565fd808e9b272fec4674d9197f608a26c7cb830fa136365fe83f69b17304c0784d89982613d26c3cc19107d361660c86969b0730343314d81981a00a2593cbe504612d1e5fd86dc9693304c39e4b4194021f82599cbe510ed2c765f284a298632f942ba4a7197ca05a2614cbfd1125306e5fe825a99c72ff43824b4d97f61a72639cc13009127ce5f28192931b2e5c4c64b29955e2ca26bdc9f31af534a65fd8d2895d32fec5744b1997de2c62589cbf51625327e6018c9e9ab7305c6ad4b1597d22c525d9ca5917652d6e5b58b5a97332e646394ce197d23382638cc1318e1357654e8d5c9a472d346914d0d99e634324d9c9b319c6036418784de99c7338c0cd83cf09bd338e3f7836f01b126ce4d98ce30fde008406c4ce383361b6c26f49b381b218fc26f4b1b97f60f640c788ce990f2abc5e58b2898db304c1824cb393a62e4449e4cd3829621d44094bd794422ad45588c4f17ae334c1fa498d97ea017411c8540930f303c3a54d459762351252fcb2f0a4e28fc52f82b1031928b65f8876c964b2a9430a8a55166d33ae5f8845698af2ed45f7821918ad2cae572883695ff0d2437d4b39890e204c35086e099fb2e941b4877c99072ff4083497f933e30ea633c5c5052e1094633897f12f2320a633cc6719f932c638d878d075232c265dc1ff1976031419c8b39056e2bfc2168b2b0acd318e63181b11152033c2a2893b0dca041419683f119d5318e0c681b11152033c2a2893b0dca10f46314b45867210126b6cd6d013e17740b583a90f1a1c6c1a2841d0aae349c0c64cc18c8a2c160498c2f8a0a2c7e25e89838bde33d667a83b51306010435f8b1f19d7049c6754d6d8f6a1ab4309827912da0a440a68d6d185e2c1419c8cc1105930be6178b45143a20b437c865f086a15cc1cf8609164a133a6b6cc2f168a2cae50e82f8985f2be45a24983831a33d41da81b11152033c2a2893b0dca10f46314cf580821afc1c28cf496472c8c35f851f147a260c1464b23964628bc6174b239476063267accf5164625f449b8c2e99eb2cfc1464b098cde2c242224a39947233d45954a39947235b41464b2b965628b46174b2b946e063257ecb2b15f926264c4898392fa260c4c383a49adb25f44c1805a960b27ec5824d639ac626346b64c2d9ac630b44c689791ad1358e4c28d63120535a649b8b349a472d0c51f828c967f28fc59f4d639ac6348c06c886f069d348e69187ef0f8e0362691c00111120d3a6b1cd631a4600042c4834e9a471fbc19180d89ac703640b1834e969720a415f895b11e61a4c33783f90a5629dc5358a63169622843c089330dc2204c3e480ab03c6155c20e83450e361e341d4816b1ac6263c51f8b3f165e1afc2938d2305f226ac4d8818d04e616ac46d8d689ac71e0449986e110261f240558a7714e629bc6b181e30aae2c7c65986bf0a3e2c8c1464d63824e2624146851f169a1afc56984e91136168c5d28d63076a06341c285ef097a1414049864505c20be44d589b118d9358e518818d190e358a6b4c02f0dfd26264c389891ad22c6a591c98713122c8a5a6c66f07f22bec53b8b4d14d6298c51f8b43051a2b3451d8a37135626c44d98ce304e616ac4818b4b183622842bc878100c624cc0a086e10816204c26c87c90ff602ac67a4b4d99d620a417c83b50a560e145a685ef0d2612f4479850512b6024c15f864513f230a259dcc0f05b21dec3a54d7f982e09f2597cc51043628f451c8629123621845978902988b303c4684ce9853227b41d389d10e6a33a46224b2997ea16a261ecab5156230f2674c73b10fe00a26a2cc03156e2ac409a8be10f312ce62168b391a8a33a44144b0d946228dc59a821b1476240c48d8a81163e2c3422f833f16321c6250eca1d1436285c5944b2d965a09ca636cc6d1afe298c1394b2585f232ec0ff8167055600942c68b250ed620a4567828c98d32fa41164d7594022dac5bb8d74957b28cc49b897d051a147c35f8be91462063455e8c6910be0cfa53ac105065a) (ReplayFast.packedGroup 6 0x23c45ea4f3191063a8263dcda518f631b2797ccdf1ade29dc65e4f2d95f63c447934f2b932e25844e04f299d262aa45558d1b0c4228b267aca6314d633366678b2c997732ec0d5867d19992d665ac8cf499df2a4c2bf8bcf10be3a9c6778c689e4f2cf46624f259ade2c7c08a8cde96432c846e54f238ef607cc6698cde9e432e346ce4f1f97163ae26b9cc5318763b5c03f8d729e3b31346fa4f1b9d2e319278cca091c193c5e5358a631dcb109c1df8f1299e72bdc5788cf31dca343278aca6b14c6269c4d68f1394d23192788caf715e234d277fce971dfd3c3e5358f0d94c63c2e69e8e95134a2cb268dcde919323a5c5358a631dff2cc477f8e24949b2bdc5558aa917a617f46d582bb149e1d8c5268db7145a2c3c68d8dc29e1329ac531898919623c1e63e895514d226947474f0592f6260449b8e9a9e073bec6bb897b126d3c066f48c991d2e29ac5318c3318ca3bfe4d28cce9df729cc59a8a6f16ae3bec4bd8c669df729cc59a8a6f1ac62d5c57e898118cd3bf657b8af115f63bf457b8afb142628546118cc5192a334277ecefd183a308c50c8c271df53bf657d866f19a2331277dccd11989330653b8cc09df3209c5a04ef794d629a277acde9186632fc6f38a6314d631944d28e8c9de72e8c5a04ef1933e2d9c6fe4eef813a374a776c36b173134d62598d349dd72b345638ee993f23b9e7438c929dcb307450c8c229dbb28c46168edd12f6260474d4ee39d062b347434ee19bde2b345688d2a9dbf314c0228c3a946b2cbc76e8e2295d72bac6134a2f9a923444575caeb18453b7651d8edc9aef35dc517860f0c520552517ca2f146a2cd276ecc6b18553b6e5e48ea694bf26c44d58a5e9a8729543278b3697f72fec4208d4299cf2fec5da8ce699d32fd46068ce8995b304c5fd8cac9aa32a745f78d509a272a8c6068d129aeb016c23a884912060e2c6ba4afd80b611d4424860f00862bf26a0cc1315323502683c48b17f6341a6c7c34912ae363a4eac9d5019606544834ed993aa235c455890697ab26dc273829f17a93b5e4ea85e7081a241a5b7cb6f0aa60e5431a4ed593aa154c38e890696832db40cc8b409da700c46c74ed1936e10ac5ea4b4b95f62d2a6aac791153235524fbc6e7133e27da6a3cbb517de122c6a34be794b62f9c1614ecf94b62f9c08d4ecd94b62f9c2f64c15982a15f2765cc1502e1274e4e98bef07553b264e98bef0d5d3b1e4e98bef127931664f78bf518b1302e6058abb01653b164ca8be307d12fce5f9809a9d87302455c855e9d832e5c5fa86a69d7f2e5c5fa805c9d7b2e5c5fa83a69d77274c5f7893c9d73274c5f785469d6f2e5c5fa82069d6b2e5c5fa85409d6730544404eb197da143a757cbf5155e134a756cbf5155e228a755cbf5155e062a570cc1115c13aa65f18a5309513a9e5da8bef0fd531de5f78c769d4b2ed45f788b098df2fbc5da8c6e9d472fbc5da827e9d432fbc5da84dc98ab2a945f28c549d3f302455c82169d3b2ae460486c697672da41a4820f17653a6e02d8475109218a46ba4bad93461d7c1bc8bac9d332da42aa8bb29ad72fbc54f8d6a97b72fdc5588bda97b32fdc5588bd8993b0cfc64e83a90955333e0c68ccf0b5534f669e818c996332c40c64e97831a0ac41964e95831a10f42614e9383521fec3f34e9184e61c642ca845e966309cc38c86ff16613a3e1398595024d348615f8d210ecd325664a82be9acb0afc19882d099730e0401d87410fb92d161c082f919722d12647cc8f0701324e6498380960b0be42438b0511fe015a699c2f9085a2d1265eccbd05f1330666082e105f130be617822f0295332e0a58cbb19952c7e1068d33163d318e146872d1aca318a65ac28d196a0472746c5ab020a19aa534c02f0b5535b66b68a6899bb33741f04d499a92029a745c6bb129202aa4c1c983064a1aea66fc06d19be33d2695c8291a56077a581c8290ece2c0c2954cc5998a20a2744c82900960202743c86703bd33ee67d81de9d0b00ec21686769d0700ec40487dc93c31b3c2a889e096b71b3c2178b5a9d031b3c3c749ff8a9218344ff4e7f8a9203dc5ad4e7d8a92249273dc5490c8139e62a4824695a704fc2748ad29a1704fc6854a91827e11245484e77827e17ea73ac13f12e539ce09f858e9ce304fc3184e6f88c606b45694e6d88c604345484ba588c61c4c5d24e6b88c603ca734c4630add399e23183069ccb118c3554e6388c60fba730c46307e9397e1a482c1023139761a4835b15a52f0e1a480731785396e1a480bd174939661a483189caf0d241154e558692092a729c0cb0401287e46b87f3143d394646b80c913fd393e46b885313c1393646b86109c97235c1754e4989ce1d745484e4789ce06145d24e4589ce1d6a721c4e704a5390627389229c7f0da422981189c7b0da42584e3b86d206f271cc369030138de1b480de9c6b0da41f24e338bce1e144ff4e318bce12fa717c5e70bbd38b62a982e513fd2dfe2a9801716fd35ee2a988451af538ae2a9880b16b538a638c82550595389e38c83f108bd389638c88ed1661319e481860f071605526bbc9030c1e35dc6334e238ebe003c5694e218ebe22ec5e14e1f8ebe14645484e1d8ebe17fc5d24e1b8ebe1e7a70cc75f0831385e3af861e97331a2c5cc4e1581c2287a709c1a3143d38462728a1e9c1f)))) (q (q (ReplayFast.packedGroup 6 0x3e8c4aa8f971e823cf459e8b2f18ca3c443598e8f1ea627b45358ce914d1287650e8af919793e8e51f89b3196237ac2ab8a771a1a078c68e8f9f9bda3e8665e8d6e9f2f3d0479e8a631f363e1c59e8a3f1e221acc7cb81e30aae37ac6588f5f1ea6343468e8f831f423e244f88aa9155a3e546688c311876314c4f189a9134e2acc51e8ab514662f8c4eb8d75105e3e7c58f4fa194c62cbc6328f9703c6155c7cd8f871a1a34747c18a3f1bd632c47af8f53167e352c7a08f3d167a3c443598ab3156a30c45f18aa9155a29ac7ca8a6918a633a422a8a9513e22c7c6688f9f8b4e0c547cecbfd010639c6738887c9ebf255463e8e8f134a3bda7cbcded1ade3e0c7c38d0d1a393e364ca8a3d146626b40f28d749d3f169c5fe49db95662ac466d8db0986330c44ed8b1c9f0f2b3c7748cc319e619ba7c4c999164d3e6e5678f9b198633cc3374cf1816e3d246788c9e939716747b04d738b3211947bd4f69962e3a2a7b7cb2f147e3a5c7c281eb1c4d3e6e5318d1d1dd23e6c68e8f411e7a3ba459e8a63180e2cfc5978a3f181a3dbc55c8c0914d626cc7c28cbd1ade37b40f185571bd632c45548af115ee3c444598f691a962a8412f8f7b01f2231c0428f491e5e3db46328a691ae62a847a08f3d1dd22cf47888af715e22a9c5568aa918122adc5588b911876314c76f8a551efa272c60c8eaf17722eec5de8e491f11272e45982091b0217044e58c231bae30745be8f869ae732745e486271ae62acc558800b0cf2332470d8dad08fa3a7a6b9ceaf183236042e08c231a9235cc4088cda9f373d141a18599030611947c98f8f9f0a26cc7a08f3d167a2cfc5978a3f14ee2ab45538af115ee3c4465e890d1ade37b40f185571a9637ac6588f7b171a3e3c7ca8f9b171a301c55b8ab10e8a3d2464f88231cc23e647c68f9718a53e6e7978f9b197a35bc6f681e30aae37ac7af89e71f32314c64e825914aa2b945da8e489ebf2e346038ebf131a30646118c1d003a35241b88f5f018232946368ae518a53e6e7c689ef19a13e667a08f3d13de314c6688f9794aa3d8a7cacaf715e23dca7c6cf411e7a3e3459e4f9388ca3e144d981830b320d0c7a08f3d167a301c59f8b2f147e2ae411d8cbd1ade37b40f185571a9637ac6588f7b171a2ab45538af115ee3c444868f911e5e1d147a484ef18a53d865ae89a11c093e467c78deb15662ac47c88bb91ec23e3c6f58f411e7a2cf47c98c23142626340bb89e71a222f4464e4f9397723d0479e8b3d192a30740e4801d19a235241b88f5f1f1610027b0cebf13ce3e2c64e84011ec13e467a08f3d167a3e445da862715d23e2c2004f91993a279c75f898d1846325460e81c9003a33446a483711ebe0b6c0608e1b194a39d46368da515ca2f8474e4f8f9e823cf459e89e3154a3e3675f898d1846325460e81c919a13e2e6298edf14aa39227c4c44b1b813e1e5068b989efb2adc558800b0cf239b461c8bbf178237027b6cb5d1ee230ea7b4c90d1ece3da45348c651eda3af476089db1ed72dd47024f6f9ede078c6f68d6f1a3a26cc53b8cbc9eef2bd45778f73984e32527b7cee91ede32545788af7184d3dbe51f85571bd632c47a08f3d1dd22cf468e8a63180e2cbc55b8ab114ee26cc7b78aa1025a097c7bd80f9010a3d2464f844b1a3e2aa45788af71e223dcc60c8eaf179a3dfa7b9ca3f1bd632c44aa8c07165e2adc55887ed1ee63a5c53489a51d2203e44638f491e5e327c4118e6119923ddc6294f6f94ee28fc2ab8deb19623d0479e8ee9167a298c59f8b2f1a9629ac5788af71e2224347b38f6f1e823cf47748b3d121a34746038ab715623da406d8f49193e208c7308c53187629542fc8c3d183a33447b58c229edf29a47b78c64984f3df46134f85965e30cc51f8f809f0726cc53b8cbc9f03333c4d28f1a9eff34446a48f7d9426308a7bdc9551d22389c7bcc9a514d13dde7af8c0f1e823cf455a8ab114aa11f461e8ae90ee6334431389e5193a3dd64f58d889ee732f46b78c07165e2adc55a8ab11c4e319407c88c716ba3d247978c9f104639847b8898308fa2c5a7b8c9a111ea38127b7cf6d1d7a3b044ed8b751c0a23d461d4f6d98763d9c459890d134223d47028d8116fa2dd45158ebf1846277479a8c1c9ed710ec62c4f699ece22cc4868d810b8227446118ebd1d8230744ee8b7717313d9e27e831f1ecb308c60e4f4f95962b147a74f63956a2ac457287729ec3189c6d64f5f95662ac46d8845d1b4d35ce5598ab10c4e20446d84ce99382266c61d4e5398a626bc4cd89ed172e394c62989af135a266c4f68b97139a273c0f28ebd040a04f41738e4d16d63b5c4f085d91eb9394e59986470d4624d47298e4d012e3afc6748b73118635ca7aec8c31b01336e66d8ea29eb720446734f59997a320664081e29eaf30ec4cd89c09eab2ad45588ae50f221dca7a9ca3d18a228cc57ecc6712f626044c28afc9ea3266c4d789ad0d662c740f2820516be3cfa7a7c9f91e9b33ec6474f4b9992398c5598ab114662ba45d5cda705922eaa7a4cc2f1e8f26cc65e4ee99e822b2c5628ee89e8b3d045658e871d053d0e4f583df1b113d064d98cc09e7f13546fe4b6190062e345b08d9c9e7b37bc5658acf1a553cee6eb8e790f0d274e5c889d29e732b046474f3796c2371a79ac5f909fa2e62799cf1b1c4e) (ReplayFast.packedGroup 6 0x3dc447a8b651b06289c60c8a771e922aa45788af71d5e308c33c8c1d1872251453c49919ef62d747b0873f19c230c46fe8991040929e66a28d489bbb26ac304839f1bda35bc65e8ab9157637727c1ca6b1c862c5c7a9899b1f523e8c7a08f3d165e3e0c43f8a79162e3d4c7d18f411e7a2cbc7d68b3d1e22298c6328f8d14d129e659f8a6318ca29a47d689ad135e2cf46868f111e8a082444a8f7b19c206241028b5f18a625846fe4f839c862c5c7a9899b1f523e8c7a08f3d165e3e0c53c8a77136632f47af8ee9167a3c4435988b314c631945348aa91f2a33e45e58f6b1ef533e67a98a9518a63d0479e8ab3156a30fc6188cd117c6273c22a8d9f163e306418a85a71d5e322c5fe4a799f523e8c7a08f3d165e3d7c7748f45167a22543848f7b18ca29a47888f6b8d6608247b54f5f959e330c679866e9f07390c59f8b171ea6266c58b8f5313da3d0479e8fad167a3c443598b26967f2cfc6a581e31bda3e0c6b74b179f4625545318e8e9c8734747a78d0c9e972e446ce4faf96ba3dc2640c14519b53e4e68f8eae99b7140c694ccdb1a513e6e5c98eba9edb2d7c536c99f1e7d3b7e0c48ce09ed730c44e38ce095df06241024fa9967e3ea44d58aef1ed63b7c5368fad1eda3b7c7b58fa9136e3e6c5ff8599030611947c98f8e9edb3d0479e8b3d1ed62bbc7d489b71f462cfc5978f111eda3b7c6f68f831add3db60f18d4b1a1a097c7a28f6d1ef529b6536812d19013b7e68e8f4f1a193dae7d68fa91f363dac53589a5134e3e8c51e8c5114d231f46338d0d1e8a21fc61d4f6b9ed63d0479e8b3d15de3ea44db89a5134e26ac7cd8bff180e3e8c59f8b2f147a2adc5588c511dbe29a463e8f1118ce26647d78ded1f0635ba7d7c1e314ee352c65e88951ade3dec5ae8e0518123ebc7978f4b1c86208c58b8c9f0e1a30ba76fca6d0eee320665e8c811a953dae6868d1c95df3eb461d8aef03c6155c6f58fa913563dac53b8cbd1f363b7c6868f4510e23cbc057817d1ebe3d0479e8b3d136e2ffc7d18b2f0af6144458f8a791e2224347b88f6114d63e545ba8f7b19a23afc09289e718a632745728bcf19f129e66038ab3156a3e147b78a7914fa29ec4a18dd9160a08fc5288b4e95df3ea44d58f6b1f363b7c6868f4510e23cbc0be8609073e32bc7af8f411e7a2cf44db8bff180e3e8c5978ab3156e2ad45588ded1ade32f45368ab915de2bd47bb8d35121a3da455b8ab116ea2d9475f8f9919a53da67b88f691a1202dc07c8cd71ef604946d64edf9ed63d7c5fa8fa9136e3e6c5ff859908ca3e4c7c74f6b9a1a34726b9cfa31ae62cba7afcf411e7a2cf47d489b7134e3e6c51e8c511a1a3d7c6338f6b18763ea44d58edf1e823cf459e8d0d1f36328c53b8cbd136e3d7c6308f2f134e314451e8c6717ea2ffc603816f02122c7c5d58f851f2a33447ce8f4b021637227b5cf4502fa02bc7b58f109f0f30242778e0516ca30ba7cecf11028e1acc4d58a77197a042458f8bff03c6155c5568aa913da37ac5598ab515622a642d38f9d17fa05b411f8e4119ae15a46d68bed12323c7c64e4f9d93322f8c6e54bab95662ad45588a3314fa29ec5d54c619f52269c7cd8a3d18a23ebc6334f5f9f463d7a651c609073e3d0479e8b3d134a269c4d58c071f4628f46288ded1ade32f45368ab915762bbc57a8a691a6a31f46338faf1bba3d140be80af1ed5377661d899917fe2adc62981bb1ed6381460c8b651bba31846514faf848230ea76fcd0d1a393dae48689ed13323dac75f4e4395662ac45198e4295f32be464e4fa99f36298c7d189551d1e3ea47d68edf1f5e3e745318fa312aa3a3c7d48fad1f5e34740c18f869f3b3d1459f8f9d1f5e34747c14f9d9ade37b40f18d4b15522ab47ca8c3b15423d0479e8bff15662ad42bd851119a22c7c04e85a71f393ebe6868fad959e3eb276fc9b314ee343468e8b2f147e298c78d8f411e7a2cf4788890d17ea3e8c4aa8e8f1f523e6c5ff8cbd1ade37b40f185571bd63e1c7a2887102fa3cbc76f8f9b1f4625545318e8f1f522ffc603812515d210046208c53187629542888a971f5e2c7a76fce91171a3afc4f189e718a632745568aa714d63e3c52a8bb51baa3b7c736810a9f5f02744f94f879f4625545318e8f1f523e6c5ff859908ca3e4c7c74d0598961aa27cccf991a0a327a7d1cacf1f463ba4679866f19853ea65678fad165e28fc7d48a631e36319459f8d0d1a3a3e1c6868d1d1bda3e0c6b74f8783c629dc4d985571a9632f461d8deb1a3a3d0479e8b3d1e223e8c7a98f9b17fe301c55b8ab102de090443f8f2f1e8a1ddc44a837b14d23d2c005882315523e546688aa31d5e2eec5de8bc91b82327461789e91f0d3eb67748cc319e619ba721c2591c8602da7d4cacf1f523ba46618cf30cdd3ea67d189551f52298c7474fa9965e298c6328a6b1e823cf459e8f531f463ea45344fab923233e27d4cf111f1a30ea7d3c1c91ec93bde5538aad156a2ac441b8a910e052eae41d8dd902da08fc721ce4319ae2eac6d64b17956a2ac458b898295f32e2c75d4f8d921a1acc4f6899b1b9627347c68eb518a63cac7cbcb751bf93da655a8ab11ed13e1e359899b1b963e346298f2b1de13e6e7cd8f871f2e3e8c57c89a51f4a3bdc63e4fa59e823cf47c38b3d1ea627b47c486b31e212be65318f9b1f0e)) (q (ReplayFast.packedGroup 6 0x2ed452a89a514c6309c59f8c1d1f4625545978ab515622ab45538c5d152213bc0d78f49166e1e843138e911ebe33e276acebd1d7e10ec76a4a7998a6307453c8ab91576341253ccc2714c626cc7ac8f851532314c4868b3f183a3e2c64e89e717163afc5318f85165e3e8c61389b3197a35bc6f681e30aae2bdc5788aa7155a25544d28791121a08247a08f3d167a2cfc53c8c9915ee30743c88a551d3e309c7ac890d028e2acc55b8b131d6a26340ea8c751846299c00e8d4905b22be404483290a8636ec605803f14f529e67488b8d14f2301c7c78f9109de33e47af8f489f172bc45558aa7155a314c52a8ae50f222ad45588ac5176a31747c58e6d1bea2a4427782cd035e31b459b81cd0f421c8c7698e99178529ee1598c04962732645c08b8517162c4c5334a7d984e2cfc4f68ce893b72f3c4ed4ed5971e308c6a44f87957232f47c34fa99f5233e25f9c7a11a5311f46944b738af61d1c4f78a091e823cf459e890d0fda3afc75e8d8b16ee28a479a8c74932b27bc5cb86b3121a1fb45998ebf1d7a362c4ca8b73170a27345148e0d17e63b5443c4f6b8c4e353a67cc9b31e5d3d7e3a28f5e93b724644ed4fa593ce2e2c4c64c279a3a3d3c6864c95992a05740438c2693a308cc6124ef7992a173c2b58c269f132cbc63e8f8918c93e867478f5299172ff46458b2899572acc5588a9915ca32aa6a6cb9d1681260e43f8f52989317e4506894517362e627c4cf5313e205bc7c44d0594aa1e4461e8d051bb5390e4d08e4295d73e247a94b13993a1e841218d5095f32b945528c7918da303c0e68af89b2f22946c94c598e3e2a945b0c77b1f530bfc6a74e9f954a3a7c04e816d1882374a7c1cf83192932ae1b88c6d1956369a5eacd1f17aa2eec5944f83879212646134ed194ae1cdc7aa8e611da13dbe5e48b2893b7140c3bd89da9e672cbc51f8f1b1d2e389c5d78a570e6e3ccc12c8f62983b30747b78f411e7a3eb459e8d0d1f063ea459f81831e8a3c444db8b6116ba3dc461d4d73896e0dac63a4fa99e823cf460e8fad167a3c441048fa91ae62d747904d73983a3eb468689b71f0635cc7a28c3b183a3d0479e8fad167a264478888b3121a31647d48f7111ea2df45ba8d9716263b0475f8cd11456277464a8f3515d53dbe68e8f4f1a19316660e89ab1f063ea47a08f3d18b23dbc5ae8fad167a3c441048c4913063d0479e8fad167a3c441048c1d1ede2d747d48b8d1a99260e59f898315de2e546ce4983930635bc53b8cbc98933ea460e8f6f16ba3d0479e8fad167a3c441048c591a1a3e0c7b88f4503063c8459f4f6f9876307462c89b71f063dbc5b08b3f1e823cf47d68b3d1ae634347a289911e2222cc48689ab1eb23ea47b888f516ea360c75f8bff07b214444f38f2f18a6327452a86271892336e53b8f4698b334747a78d0c96c33e8c597812d04be3dea60ecf831f523e8c7a08f3d165e30745318c651f5a2cf46868f1111662d847a28c59167e04b45348cdb15e22bdc7ca8cd118762cac2bd8fa0965712dc1b58f649f43367c6c185c10bf23d9266dcfa9165e28fc5318f1b1e823cf47d68b3d1e2208247d18c651f06307462c8b3f025a29a44aa825f1d223d2c4d98f59193a26bc4d68cdb1e5e3b7c4dc820516be36745ca8aef14ee3e844c14aef810e05741848f7e9eb337ac2ab8a771eb13d2e4d789ad1e9633845af8aee99b7103c5508bc919b5260e5548aa11306295430a8ae516563bdc12c8bb91f2526e64d789ad04123b7c7b6820498b32cbc5318fad1a1a2d847a28c651f5231645978a6318ca3e8c4dc8a6b14d131665358f411e7a3eb459e8f11116624347d18a691f2a26446688c59187627442bd8d9e99b7189c66d49b997ea2cbc5318fad1a1a2d847a28f411e7a2cf478888b3121a3e0c7d48fa312aa26e47d28c1d1f5a34345b08f451e823cf459e8f1111663e0c7d4812519f2314c61d8a5514ee26446248f6b1e8d3e967488dd5171a042c6298e6114aa18547b18c0913223e927b5c2950a22367a67ccf830c2a314a5b0cfad183a3e0c7a08f3d03062cfc5b08cf913de3e546684cf994c630747c184651f522cbc7a08f3d1f5a2cf478882091ae6060c59f8fa318ca29a44868d53139233827afc9af135a3b7c1028b5f1e412d865978a3f14c63c6c7a08f3d1f5a2cf47888f831ae630740c18b3f1f4631942328a6918a62b945528a5513660d0c1048fa9156a2ac453b8aad154e32f46b78ded03c6155c6f58a7913ce32745da8c5d09de2d847a44a799e823cf47d68b3d1e2224341048d53139233827a3cf47163d307668e8f4f1a193a7e5598ab5013a3a7a7d2cd9713a23b02624caa515662ad404e85a713e631245fe4b2b94aa2ad455886151655368e5a98da29f073e0c61d499195e22bdc7b34f8394d63e0a721cb650e1a38127c1cf83136e26947218fa31e823cf45978a6918fa3d4c7d68b3d1a1a3c444c88f83134a28fc5978c33199e3d0479e8fad167a3c441048fa314d231f47a989b71c863ea47d28c1d135609047978fad1a1a21fc7a2816f1e823cf459e8f110ae237747ce8f9519a130767bd8b5d1e41264659f899110fe3d1444a8f7b1ec206ec6294991965e3d0479e8fad167a3c4410486b31f4626844db89a9134e3ea47c489e318a626447a08f3d1f5a2cf478888b31a1a3ea444a8bcb1e8a) (q (ReplayFast.packedGroup 6 0x3dfc5548c2517923dd25decc271eb23d7c7a38aa11e823cf459e8c1d1d5a2ca42528bbd17922f345eb8c9d1efe27ac0528d890b0a196463a4b95972a0d3410488e7078e37145be8d9c96272e4475c4ddb9b6a2c4c6ed4f759eea32726bcc9eb014a3aea610c2ff0f4233e47a18c9c9eaf3d1c1768a55184e26cc7ac8f8504123d7c5508f411e7a2cf45578c1d1f462cbc55a8ab11466249c5728e9f1eae002c4b3833d1a3e355c6af8e6118f2398c7348b51184238e423c8d05164a374c6278d791bca31b427787c11e923e2c7368e43193a2ee45df8bc118ca29a47a582ed14aa2b2c5628c591676261c6dc8dbb1afe195c6054f4b9ef62e9c7a5863d19560a947bf4f57983a3d7c4938aa115523ab26a0c8271dcd3dd60528f749f132e4c3788eba9e8f3d1c7c48f791ea621fc61d4f7994d63de27c4ca6b1f1133a65b184d51c132d6c7044c3f8b4e336a7c4cc3b1e823cf459e8f1118a6309c7bc8f5313363d1c7a08f3d167a3d7c7d18b2f0d66298c4d98f851eb23e5454a8f891ef23d4c4cd86b31e823cf461f8f5f184e26cc7ac8f851ef23d4c3598ce9193a2f244d28a95165e3e8c45989551a8230645778c4918ea17047ab8d9f19f2021464089191d2135065728f5f184e26cc7ac8f851ef23d4c3598ce9193a2f2454a8c1d1652002c63c8d4115ca1acc7bc8f531ea229dc7c34d419a8233e261fcc3f19a13e265348c651f122bac47a8cd114ae27a47b08c9d1c4e275c67c89191901275e47a8f5f152a22cc3598f53184e30745598ab513ae30c45f18cdb0b4e0c545fe816d1a3e2ca460c8aef1eab17346c14d41828a140c6364f838b9a367a52bcf5f179232744f48b269eaf17344438d9e9e8f29ac7a38d0d1e893d1e61d8f471ef23d4c7ab8f411e7a05bc7ca8cd09e8f314c7ab8f5f124e3d1a7abca6b1876314c7ab8f411e7a2cf47888f791ea6266c7af8f411e7a1acc52b8f83124e33444f88b269eaf34347a249d78d663d4c4d389a915d630c44eb882f04093d1e5728c3b17fe3de47a9810914ee309c7af8aa3183a3d1c5548ead001631e42d38de497ab1dec6894ce993d233a27c3cc27062a3e1a52bc6b31e823cf459e8a571ef23d4c7ca8cd113e230ec4cd8b269f0f3d1c22a8c3094af3c446138a5713663d647c28ae50f223d7c5518f791ea630747d18b2f0d6630ec4cd8f87184e3de47a9879114ae1acc61d899b13663d647c28ae51ebe2a8c60e8f5119f22f540058b29179232744f48f569f0f29a46328aeb1f0e27a464e8bc916523504005833d1a3e31e471c84791bca36d46ed85a716252f5657287911ebe2a8c63c8c6d164e140c4f48c9c9ea326943598c271ebe2a8c7bc8f53183a3e8c4aa8b2f1ea23a446188c8708aa002c63c8de50b4e29dc7a34a579ebe2a8c60e8a570e6e2f5412c8f549ef33e8c63e8f79162d3d7e7af8c3a9aab2ae455d8dda9ebf2b3c7af8a1514323ba46618c750cdd3d7e7af8d55184e2cfc5b988b3121a1acc6aa8f411e7a2cf45318c27167e3e8c5978c531ca626ac4d28f7111ea3d645be8b7516ba3e544c88a6b19a23afc7608f8514d23dec4ee89e313ce31f479a8c9d130631d45e787a1145632046c083d919f13d7e7a08f3d1e222cf24c1c9831ebd394e5318fa312aa3d0479e8b2f18ca3a3c7ca8cd114d6314c6aa8c27183a3e8c5348e5317fe21fc2888f5314aa3a7c66d4e53984e2cfc7a08f3d167a35544c88c53116630747298f5314aa185474f8a77187933c652a8e9e987b29546138ab715623d1c14a8d811b3e30242348c0719e230f26aacf411e7a2cf47888d551e823cf459e8c27167e24346ee8a0913de314c0dd88071d7a381453e8a789d7b298c5978c6514d6309c59f89ef121a3e8c5348a7d1d7e3af45bb843b173231d253ccb751d7d37766aa8bff14c6309c59f8c1d1f463d0479e8b2f18a606ec6ee8d0d1f2a3d146688a79134a3d845358f7b14d231f47c68e431e823cf459e8c270c120e7c1208f9d19f13e367a98a5518b23a7c67c81d919b529e66298f411e7a309c7ca8cd115ca24341048bff167a298c59f8fa312aa2cbc6328e8f14f229ac7d1895514c63a3c5978c65184e2cfc7c68a6894f33d4c5358aa5136629a47ac8a7918321ea44648ed513ce327453b8c5c9bbb298c5358f849f3b3c8c6ee8f9c9aab3d0479e8b3d1e2235547a08f3d167a34345358c530fda24346138b3f13de28245318fa312aa3d045978acb158a26cc7c28f5914fa3af475f8d8b1b122ddc5c08b8b171a28a46078c9d1ef631d47438a931732324c2ce807f022e3a3c4ca8cf917e63d4a6d9c4511dcd29f60e487c318e935567a08f3d167a3c44535890d04121acc7a08f3d167a298c6138b3f183a3e8c59789b31f0a3d646868f951e8a33446298791153235546138a6313663d647c28f411e7a2cf454c8c5315ca1e445978fa3121a08243598b3f183a255455889a51d1e29f47a98a5514f230643d488c91daa279c64e8c5d15722aec6bc8259189631043548b371b661e843138c071d2226e467c4d5594d231f463289a11f0e3d7c52a8e9f1eaa09643818c41194a2bc459b8d551a0a30643d489cb13422dd45c78e050b3a34424e5cebf13ce32743d086271ef633e45ae89cb1e420f1c6884d0594aa3d5462586a90bee38e43c88d051b6a2c4e2188c0a9ebf3d4c4f68aea98bb) (ReplayFast.packedGroup 6 0x3d4a782cbb11ac63c1454a8bcb155e2ed42bf885f1c4e1a241a58c7f189a33b464b8d391c7a23dc4b387af1e522d4c7578bf11c422c445f08a351b0e09242018569148e29246db8e3f02c23052747ca631d1d322e0e48c7493772a4c42f857f1631389e42f8b189da30d046fe4f41976207cc6d44baf9b962c9c5f1888d062e15a458f85a719a13d4e18d8a2c9f43249c3198c4499733a0c2b38e87158232e2707ca0f1422383a74acae518d9379e5968de71d2a319476e4c7d9c3e19e27d1cf0518d535de7828d769bb730ec6ed8a631e8e3e8c5978c7d1e8e3e8c4aa89a509e63e8263eca6918fa31942e38f529b2f1d146cb4ddb9e8e3e8c5978f791ea6376c5d78f791ea6266c6298f471f463d0479e8b2f186628fc7688e2718a62ebc7bc8f531da2266c7a08f3d1f5a3e5459e8cd11e2227c40b786b31381389e5348ccf1c4e3eb47ca8d0d19a228240b78a63136631947ac89a7135226ec1df8b3f1796322c67c877b109a2f2c7a08f3d1f5a2cf478887ed0d6627c47a38beb15962b145388a951a2a2ba460c83c90c6636246a08f7e95d32f8c3bd8bcb1e823cf47d68b3d1e221fb40a38f4717d62acc5588b290016399c6648ae91b4e24646078c9d190a2aa45568ec918222fb42b44ddb9bb63d1c567873b1e8a330c679866e9bb729a47d68d0d1e8a1b345318c649de300347784c8b9e823cf47d68b3d1e221fb4359816f13e22824686899b1e8e2fac5598ab5181a29c479f8c851b122f8c1028c11183220bc66d8a950f6e322a799cc191b113b467a38beb1f463d0479e8b2f186628fc57287911da21e447a38beb1f463d0479e8b2f136226942138f591e662cfc557892715463eb45318b3d1ef63c4464386b300160cf468f8e3908f22ab457b8ddb1ec2374467c4ed194d2333c7138fad167a3c440a38ed1136631947ac89a7135226ec1df8b3f155e249c5518c8700160cf468f8c791c7211e46368de5181e2ab45788af71bb6276c7a08f3d1f5a2cf478886b3133609045388f3f040a20bc61f49db99f2276c1b88c9d1f363dfa768cf4717d63b426edc79115ca31e46f289e9193a169c5da8ddb071a39b25d7cd1d1e9e3432768cbaf1da13d867a08f3d1f5a2cf478881471a1a3d1c5f58ab3156226c439d842714c63d647a28b3f1f0a276c493877b193a321c0058cc91b4e2bc457b8c0f06e23e6c7bf4dd1933609044e04f7597262c02659c8a509f6364a7abc76519e3282c5a04f47959e3d1c50a8a191dd2330c63a866e9ebf0b547024bbd9e822b2c5628db29e8f29ac7a34c1d8f423a8a779ca0b1de5309e7a08acb158a3b9e2f58ee69e8f30ec7a38f411e7a309c60e8bbd17fe34347ca8f5f1e8a15ec2888cd119b633c46294f5f9e823cf459e8a631f0a3c440a38c271f2a34344d98f59177a2ffc7af8f47154230747d18b2f1eae3344373881719f2336c6cf8f7b1966309c5de8f951e823cf47ab8cd1102e336c3738cf917fe3d7c7a38aa1183a189c7ba800b1abe37427bacf5f1e8e2a845e48c1d15523092659cc9d1e822b2c56289eb1b6632ca6cfc2ff0ef62ba42008c411ba302746e84f579e823cf459e8a631e223d5c6294c0d9e822b2c5628c29822e3b9a5decf411e7a2cf47888f5f1e8e2a847a08f3d167a309c60e8fa3165e1fb45de8a6313663e147ac8d0d1f2a30a46068cd1141235cc6298a551b3e3d1c6138f411e7a2cf45de8b2f1f46298c4d98f851f2a30346688c5314aa3d646b98a0918521fb44598f5f1542307447a8f711eea3d846c18b6919b63dec603809d179630846d48b551ba5367e6328a691b3e002c6af8b3718423dec4dc8fa919f1367e7a38c271e823cf459e8bbd165e3e8c53189b31f0a34347ca8c0d19a2314c52a8d73141230a47ac87ed11663d7c5508c1d1b3e3d1c7af8aa1183a2f2c5548c249b3f3dec4dc8cf91f52353c6038d831b3e17e42e08c749f533d045658ac50c4e32744f58db31b1130366148a63177a30344598f5f1e8e2a847a08f3d167a2abc60e8a3318a629545728fa9001619e46ab8d5f1cc231e47318c391c362c947b18c09155a2bc47368ec3176a3df46038a271b0631d460c8c4918da3dfc31e8d45174d3ea67a38c5314aa30a45318bbd11663d7c5508f411e7a2cf46138c1d1f462cbc7d48c531e8e29546148bbd11663d7c5508c1d1d3e2f5c7a38c1914ee30f25ebcaa91d593ea65348c6511ea3d847bd8c8718322bbc6c18c070b9a3ea2614cc2714c63e545978fa3177a1fb445987251e8e3d0479e8b3d18a61854327847d19a2336c67c8d731eea319453482951b3e36042fc889f18ea014c638865b18513dd66b98a09116623d47b88d8116fa1ccc7768c74972b17ac5854b13972227ac1ef8eba93a32f144e849b9918e26e25decc2714c63e146868f451f2a26cc7ac87ed028e3d7c7a38aa11e823cf459e8c1d1f462cbc55a8ab118a629541768f5719a228245de800b0cf20cf468f8d5f1cc2399c7358e3908f2374c59b8c4f013a2c4c60c8633079230847bf8f7b172a33e43138f7496270bb452a8c2713663d647c28f5f15422abc60e8fa3165e2b2c5548aad15ee2b8436b8bed16260bfc3d08cf9193a0f7c4f58ec896273dec6ed80451c3e2ed464e89eb16252ef66138f851f2a3d0479e8cd11e8e26cc7ac87ed1ebe2a8459e8c1d177a306431983c90932))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc5498d6d179e2af41a58c4d192e259c1118be3047a2c7c0848e4b17d62bcc7c54e4b97d228e45918fa3166a25f467b89a11c122c744f6893518c6392c7828c2e9adb2a4c2bf8c53155a2aa44be89a51ada26ac6608c3b134226dc71485c71c1227b46318bc91c62290c7978c4d19d23a9c47a8a411972088c6468b5298b7316c6f68a2d1add316e51c8b231ad23c247d14d55924e1e446aa8c5b190d39be0a9877b1629389e5258a47044538c65e48ae91c5731345214e0996c626847048b27126a38ac39f8d7a9c132d8c4d081bb12c23822700ce011bda28b46b74e5193d2267c5b5897d12f2191c35189351dae38cc7158b791ca2393a719c97d06b238ca728ca0b1ca13b16629899f12ee372c593810912c23b147188dfe987b0c7c27e8d2e97af314c2798b9713da27046e584f7139a39e46a94e01987628e45918a771e123e8c6b48b3512f225f44cf8e011aee33dc6f489b11932330465e8aa9155a2bec5318aab15e23c3c67a8c9119aa2f5c12084d5187a32fc5e7857f1526389c1a58c4d192e259c1118be3148e39bc549857f1c4e33b43d78c4d1032217c5e78be9133e392c7158c2f16d23c146db8c6903e63682737c9351d862c744f68beb1f152f5e53b8cbd198230ec7978a3916463e8c6b4897d19ee37a47878afb15e233546488a63155a2aa464c8be9133e2cd45eb8a3916463e8c6b4897d19ee37a47878afb15e233546488aab155a2aa45f4899f166a2f2c54a8e6f152a2f2c0a98aad155221fc0848cb9163e22543bd8b53047a002c4b38e6716a2088c5258b149cdf30f465f8a350afe3c14737834b185e002c64b8e4b184a088c49a8dc497af318c57989ed17ae32fc5e7857f152639bc713824f06963ca464b8b8503aa088c75a8be316420b9a7c5cc2518c52f5e4f68b9718a6267c5b5897917162f5c61e8dcb09ee273473c8eb49b8b2fac5f18b1c987b267c4f489c117af27a44cf8b6b12fa25e4351893517ae191c4be83591c652f5e7158b791db239445058e4e989310046d58d07004637ea737cced1a8e31bc0118e6e972b25f471984d5133e282c5ca4e79827a0b9c76b89e09c97267c0068b671c5538be2138eb49c032c8c51c8c3b12f225f44cf8cf71bd2346c64c8b5f13623c247d18d77166a314c4e38f0f192232fc67a84f318ae318c5cb89ed1a82380473f8e4d00b2354c4e68dca9a83314c4cf8b6b12f20a7479586a31db2393a62bca6315522a4c2bf8b5f1876267c5e48c5714863a4c6268d151a82161c79784d516b5271e6f48c9919ea27a45c88c5316be267c27989c709e627a45c88b5f12ee191c35180591c5e392c73c8c491d71271e6e58fa9138e2d6c2c38dd69893345475849b19bd232644d88cf4944f0a747154f7d8d66268470287db164d3b0e4cd8241138134065e38d009ec7372c4e68eb4973f301c2fe8d25173e3dfa70dc01d1ec934063108c68983f307c50a8d009cc32bec67989b89aaf2d7c4cf85c71bfa1cfc7024fa993d23caa4dcc66f19852d565e48c6e93b72f3c44a89db16513d9e69a890d18423d9a69fcd3f1bc9308639d86cd1e253e6e5548d0f8ef62d4c62d8d0e987f2b945778e1f0a5231b269fcd3f1d5d333610e829919992bce21383bf1999320e2d38c829a572b94639c40318e5335650a8a1919aa37bc4fc8d2b198a2bca516ca77136632f271ace351a7228b24edcacd15022b1c0058d1f19da39a423c8ea11f4235526e8c0ef00f63c4a7b0ca69118231925d4ca8119da2ba45d44da7980236fa635ccb50aad3e8e7d1898518d52bce5608c929ea737a45918a391e1e3c0465f8fa31aee3d4c59a4aed980e231c1e38ee31efe0bb40c18b530c66347c23c8db49e13078c2ab8deb1e023c2467b4a439032259c6d14f53976a11f452a8a97154e2bec5568a310ea615fc4f9896b0022387c6268ae718ee05e47114edb97922a046608beb0306338477180851efe301c46380f91e5e30bc145847d0c4e3d6a62bcbc90afe2ed454a8aab14d6298c5538afb155a2aa462b8bc90afe2a545558aa902163b6c40c4c5798ae2f242bf8a9515562aa40058edb12cd315e6d18a550ea6315c344834b1c3e325c69c8ae70ad233ac56b8e229b47368c6124edb99da2bfc76d8a431ea539765078a1116fd3b2e5e2831b0ea6295454a8af715562bec5568aa908fa15844f98681002206bc64b8d391c7a310c2b48f5319d63abc4158ad71d9639744278a0097532a045188ced1cc62ea476d4ae997922ba26f8cb6f16fd307e58484b30722330c60f8df115da2bcc50c8cdc9a0312cc6804ae995d23b6a6a0cea715d30b247504be79792189c6a849d1950a2a045188233178a27444b38e5515fe28b66758a2d01522f9a501cebb140638b268acb8909a2375a79dc80309a22e3479d8eb49c7f051c75d4f679ece3afa748c25f1d22373a739cbc706361d4c3648a55152e2bdc5558aad155239cc5f84cb99d0632e44fc8f2c931729541768599166d3a466af8bcb0016309256cc47d166d39ce739824f1abe399c73589f318aa15a43278ad915c138a67148e25131233dc6f48c990eaa3a444d289b7199e3dec76e4e919a363b745318e90975f2a547708a8115062c9c5d787b9192e3b8c19e8b529ce7188418d8bf11ce6262a65ccb0915f6330c65c4a498696325c2b44a35997e15fc55e4bf18c42) (ReplayFast.packedGroup 6 0x267c76e8a811dae318c5548a6316ae348c78886b31e7e37f46ab8f2f18ca29a454a8fa91c623bd276bcb9716be267c5b5897913da3b5c5eb8ec49c0f2bdc5358e06944f05746684ed798a6267c5b589791dad3b165cb8c53133e2dac4bc8b5f1d8a3b5e32386a3126a3b5c5138e4e9d8b2d7c2b28ec49ce71e4463649c796be37f2787c1f309de1e446894e079c0e3c3c62949ab933e26aa4d8ca0b1c193c3e4be8a2d1ade37b467b8de9193229cc5378f091f462cd44d98cc11e1e32445538afb155a2aa44bc89b11876271c739897d145a35bc6f68cf71bd23c3c61d89b114c626cc4e38c9914e629bc7848fa3166a2ab4554899f0d66388c4be8a2d1ade37b467b8de91e1e29cc5378f091f462cd45568aa91876267c3598beb1e4a32fc2bf8a93157a0d2c64b822317c608f458f81091639388e711897d145a35bc6f68cf71bd232645398a6f1e123e8c59a8a6313662ab45548c3b1e4a3bc45798c2f18c62ec45e58a95184a002c4b38e6716a2389c6348a451482088a711ccbf179e15fc5498abd0696313464b8967044630945f1823d18c62c7c57989ed02122cca739cd770d9229546a98e73152e1d4c7488cbf1d26318c71189e7172e2e1c57d899f16d624345f585991f4a3ad40ea8e0e9c47373c340896b192e088c49f8e111c4536b65538aad10c6055c70f4f2592fa28b46b78ded19ee37a464c8a7314de3c247d18b35155a2aa461d899f121a051c35989e91de238245938dcb185e33d45ff8241021225845f189cd1e5e2d647928dfd02a60a2c6d68b7508023ad475c8e4118c62fb454a82229c1f33d45b18e051ee2383c2ce8c751d05271e5398a6f145a35bc6f68f091f462cd44be8cf70c120e7c65789b3155a2aa465a85571bd632c44aa8c3b133e25e44d881471c522d7c7b68f2f138e2f9452a856108fa2a5c3a98f5313e61a040088dfd192e335c5fb822317da293c66a89d2938f25f45168d6f1bda33dc6f48f0f0c120e7c6578cb50aae37ac65889551c522d7c64c8a7314de3c247d18b35192226cc61d899f12f21acc6bb8d571bfa33d44e38f2b09e632fc4f68c5718c533566078b4c98b7230467a4e1b9efe2e3c75f898d1c3532e62008561081e140c6248149169926ae1208b269363381c4d889ab198232e462d8afb15e2335262dcc5b1bde1b246298a551a7a2aa45568aa71e222b6a65cca7314de28b465c8b349c0f29cc5378a2d197235a26bdcfa31ad132e66b78fa31bda3c2269ecc531bde26c44d28d3d192226ac6608b631876267c4be8c5b17d6097c2cc8aa9155a2a9c5168cb91ade23d46f68d7b1c0e33dc6318477187a37a47398d531d2632fc5c28e8993ce3afa6f7ca2d136226ac6608def134a34f4304839f195e25f465a85571bd632c44aa8c5b187635bc6f68cf71c522aa45568afb154e3c447968de91d1235946298a55152e1d4c6a98cbf1bfe01ec47a8e0a9bff32e41768dff1ba6318c340896b13ce325c4f282231c3e24fc5db8b4a9acb2bec4d58cc11bde3a246b2897d1ade37b467b8de915e22a9c5568aa916c630ec4cf8beb18a6354c65f8e0b11ea167439f8cb919ba39fc0c187871f4a318a705cb63133e382c7038e331cfd26c64d88ded145a35ba7a1ca090dce3d0a55fcabf1576320a4f2c99f13ca2b9c5728c931a420d642288b0a936325f462d8c3b14722c8c7848cf71f4626c459a8cc118a6295474086c9165a2aa45568afb154e2bc47888cd515b72a5c3a98dcf0d0225ac64b808304462b6c5a58e11976e3842596cc5312fa33dc4d88cc11bd232645f5825f059e16646318de7165a32e46488ccf15522ab457d8aa715e239cc6a98cd51d2632fc5c281d513ce3ad47938e4d1a5e04f2740c97d19ee26c46608de9193228e45918f091f462cd4304839f195e32d42ab8deb1962255461d8c5b1c522d7c5548aad15f62a9c5788cf51e1e33546488d53197e2e447408beb12fa33dc6608afb15e233545af8c531876267c5b58979172238045c88beb19823c3c6488b5f1876060c65c8b5b1d9538066318b971c02279c70a8b5b141a375c73c89c89d033a045ad8cc09d033a043a98f1118a633046ff8cb901de3b2a740cc63172e200c4f38d151bae3a044e44dff952e2a9c5568aa918a629541768dd30d0225ac0d78c971886020c1118b5315b62ee45a58e1195ce387a6a9c753152e314c52a8bb5043215fc1118497192e387c340886313e527264e48d529d97367468a88c71d263b2c7974f5d971a279c75c4f27972e267c5b589791e4d39365cb8c53133e2dac4bc898d0b820c7c7268e790bb213dc7ae4f27941a13f47934e1598a6267c5b589791a5e38547088dff13aa0a744f04f279cf23afa741cf271d0538064f38b8d172e2d7c7d2843b1e763a026f8c57b1b1138b63a989f296b72bec5788cd516be267c4be85870dde2d6c1ac8e2c9cbb33246d54e8196be2dac4be897b05ce11dc7408e5d140637c262dcc5b1c0237b45168d6e9c0338044d28d3d192225f44d58cc1136e30ec51c8b2314ee33dc65e8aa9155a2bec5558af11e123c0c6f48cd51f46326459a8c531ada25f467b8de9134a314c64c8ccf14722c8c7848fa3166a2ab45548b631356330461d89a1136e27a47048beb0b8e2bcc3668e2518c632e45e58a95184a002c4b38e6716a2389c7378f2f09aa2e546ff4d6d997e)) (q (ReplayFast.packedGroup 6 0x30ba76fcf6d1a1e3a346488edd15ee39845788aa7155208245428a7f15022a0c5188edf1dc62d4c005833d1cda38d40228e9315da0cec6704edf8412231c76f8a691f5e31925f7c47d0c4e2bdc7308af1154e2aa453b8a2d153a2fbc5428a7f15022a0c5188bc917ce2ba40c18edb0d120d2c63f8c4d1c3e38d447b896715ca3a4c75789651b0e2c14408863719cd3c762818ae51e3a31da589ca6b1e2a32643aa8e0719823b847478ed71dba29fc5668a8115062b1c61d8a7515522a9c5318af115ee28b46918d571ef639840a38eeb1f2a314c52a8a9716263b5c61d8e0719823c5464c87551aae3b747bd8a9718a629545a18d6f1bda33dc5c8890d028e3b8453f8acd15062b1c23e8a371dba3dec629847d152e29545c888b30e4a051c1048ee114fe2a045418c3f13d633445728c891cda2a4464b800b0182088c36b809d18222c7c5ae8a971d1a324476e8f7b13a22f8c23e8beb03061e2c7718511052a36346718bf9113e366c60380851b560dc47bf49d193a23ab4749892715de134477180851ba233825aeca6918ca2d746f38beb03063dc47714de79d5a249c7718dd11ee128de63189e71d763a1c6078db31926334415e8ae51efe39241668c6d18321ea475f8dd11dc52c4e7978f6d1626343c6688ae51912325c11186d717c602746088b1f03b2215c7738a369d1b3b747468c3294eb3c547038edd168632fc77a8a751f3e33da61fcaaf1dc23bac59e8a7f159a2a0c5638ebb1d0e303c6d98c9319a20af461f4e8d9d1a26946f34ce79d4a1a245538dad19ce18ac48e8e1e9b0327c45958b33139e3602747ca6b1e2a32643aa89551e0e26dc7474ed7936629ac76b4a3781ae1c945a3871718353b5e78a8c990eaa3b5c7038cc11dc228dc5188b351dba349c5a18a3b187618241cf8a631aae3c1c35981470fda2bf44cd8d0f1ac62d6467b8ded1ade287465e8eeb14ea3ddc7728d6f197a330450e8eeb1eee2ae44cd8c990eaa3b8476e8a81150618241cf8bd518a62a5455d89f119a23bec6298be3105e346418a85a7157e39c41e24abb9ade32f453a899b143a2ae46608eeb1eee2f5454a8c5315763b7464c87551dc22b345638609073e29c45938993105e2fac6108d191dc61edc6aa8cd1141230a454a8bcb1f3530a67978c291d92362465f8c1913b53b966a589ed1dca372c5938993105e09040b78c531e3e34647978cd11c1232fa5accd631c0e3b5c78a8c990eaa298c6878c3b146e28c459a8a3b1e0e2bf44cd8d571166051c3598cc11dc23b745a18a2d1ade37b47308c531dd63e545ac8cc11cc23bac7ca8c5319321d547838d2315e22a9c5548a2d17d2260451b8a31166a28ec57e8ee11dba2a1453f8a83158e2f2c5d789e313d227c477a8cd115ca2c747308cc117fe21fc1208d12963b2c745f58c21184a3b8c005867912ce347c3c88ced1cda11e45868d6b071a345c0f984331b1e388258ecc5315ca2f2c4cd8c990eaa330476e8b1d03ca20bc5348b1f18ca0c542d38fab1a7e3cbc60c892715de3b8c47a8f54975f2f2c6298aa915022a0c5188a95175e2fac612800b1cca399c63e4baf979633047308eeb1f2a2aa44cd8b27175e2ffc43f816f1a252d666318f1713da372c5938993105e09040b78f1f163e3cbc6688e091de92f565e58cc11dc22ffc43f824102de3b8c7978bd519a138265728faa98fb1b5c111864d1d51344e7978ee3112a2f2c5578ee114fe2a0c5548e611dd63b8c7ca877b19a22a8c6898ae5184a0e3463e4d639c0e3b5c78a8c990eaa298c6878a3714622cd451d8f0715fa355c76e8d27168630ec7bd8c531ac633dc6f68d6f197a29d470489e9197e2d6454a8ba91792042c0058aa91b452d664f68d4a9ac7381c5a18c3b1ac62d6476e8d6313c627a477a8ba91792042c0058aa91b452d664f68c631bda28b46b74e0993361acc7048a6916b23192687cedd1a1e29a463289a713521a92687c9ad135e1a926b1c99b0d66358c5acc5c716ba38140dd8b269e2b381c5a18de919ee37b45168d6e9ac737a464c87551ac63b746328f1514d238243524d579c0e33047708c1f1dd63c4459e4e0989e607946e54b5797c237da76bced71bda28b46b74ed794d63b5a7bec9ed133e2d8c1df8f7c9df72c745f58c211aaa3b8a76bce07168633dc76b8a311df6381c5a18cf71bd232643aa89551c5229dc65e8cc11dba30ec6298aa914c62d5c7308d231dd63c447ca8e091de230bc5d888b30d66314c6f48c990eaa267c6608edd1796355c5b18dfd1e7e2fdc39f8f2f16b22a547028beb18423094771867912ce13bc4268e1918722d446878c9f1b72160c6004d57979630bc6298de919321d544cf8cc11dc23b745408c6514d2355c4f489f11dea33447cb82411f0630847878ee29f07314c5728a9515022a0c58e8be308aa273c1118b1f192e0c542d3833d1a7e2d4c60c8aef1f063b8a6abcbcb185e267c7708ec313822d645ff887f02de355c7714e0998c63c5c4f68d411c123c4a7cbcc2f1e5e2d6414589190a0605146734d41921a1acc4f68b97133e35047cb89ed084e3d8a728c9ed172e314c4cf8b6b12f22e2c72889c11b9613dc4e68e791d693df67be8dfc9f572f3c7d54d5799a213bc6894ed798a63b5c6f68a2d1add3b5e5358e07168633dc5188efb1c0e2d0c67b8de919321d545af8be91876) (q (ReplayFast.packedGroup 6 0x29dc6994f1799623c5a59ecb3d198933fe5678c2707be2c0a64acb8b13ce3aea58dce61198a2c6c74f82ff1dd2347459e8f85167e33e45c589e7184e3aec0a38f109637331474f82ff15962c6c7308ee91a3a2cf47c28cf9184e325477b8cff144634d461d8d51173a3a1c6494cff998a3ba464a8ef7167a33fc6138ee914be263c5658c3b1aa22e6c5ce89ff1c2533fe5848cff010e334269accc51612289c69a4d51947e354277bccc5167a2bbc6688ef71601325660c8c951426281c6a487ed1e8630ea6a4ccc5198227ac6138ee9167a306456584b319fe0f242e78ca91a9212bc7c48d711b11325666289eb1dd22cf460c8c9514463dd46628ee9167a30642b58d350fda2b8a7bacf750fda01f42598cd91f1235227bacf43187532566628c7516792c6e6358acf193a3eb458d8cc3192a3bdc7ba8b02963731ac6628cc11f5a2cf478880d7193a2b2c68e8cf91f2a309c58d8c6b198a3eb459e8f110fda327460c8f4318752c6e668892715de32a42e68c3b1636354274fce9f183e3eb40a38f8514fe2e445358a2094ff343453f4c1f998a307c7748f11167928be6628fad167a3c440a38b3f1a1a2e2c53f4a2199622cbc5318f7a9af3331459e8acf1eea330c6884f759eea35e2688ca7f172634445108af71efd34465788d109af319bc58481471af22c0450a8a19145d29fe7c28bbd14fd3a7e74f8e611a393a7e7308e9e9f0b31ac64e8a6b14c63e1274fcc5314d633146588ee91f2a33445728a55154a3d1c5f58b2f14c63dec6e88f4515522ab45538aab15ee3d8459f89271d5a3d1c5f58e9f154a2acc5658ab71466002c4b3833d1886357c63c8e631cda396472a8a511c72212c6e98c6d1bca2e9c5dc863d06e2071471a8dbb1d663b346028c0a9eb72cfc7b0ccb11e8e3d845974ef392d23bca6a8ce8719253c764f689970d66271c59389611875357644a8e9a9dc736c442a8bd8958f33b47524e7395ca39ca53acb9d057a0d645a04ee186b230ea571cf4318753cfe61d899f1e7e2df451f4bdf97be2b8c63d4f5f8d9a3d7a703cb111c0d348e69682491d0d31ce5af8dfc951f2a944f98a8f18e53bb62fc8eec9d1f2e8c50287e31dd7045c5a04f2f8cfa3be261bc5610ea636ac61b89f295072f3c7514a8197a2351a56acdd314822cda6bfcd7f15aa3692566c9eb08a23aea53fc9eb1d75371e77f896506ce371a76bc25f17622b463648da893bf2d044ef8dfc947f063c6784cf3952e08642bf8c769a6327e46984ef9940a2e7477c4e9b979a18cc5944d77985a35da79ecd331986159a649ccc11a5a28b45628c92998b0e446628ac919823cf45168e871a5933166608f3d145a33146964deb92aa32c64dc8c6b196133066608f599eb237ac0cd81cb0fdd37ae6f580d9093a1fba6f5c4df0c0a066a7accf591bd6137c16e819a9bd703643d587ee9eb3066c28087ee9ef33de45164c6b930a0e7c6578c6b1eb2398468e4f5993663d62635c9fd18d637aa4c2ce610ace26cc53b8d32930326044bd8937130a3a6a4fec9fb131e28b469689fd19e634345608567191d33ce4fe8d0d1d0d26e64dc8cf3147d26e651f8ad11371340e51f8ad1198528fe51f8d0314593c5651c8b231af5355e5608cfa945b26cc5164e07976238824d0c9a116c63cfa516cc53145a381c6608af71cc22a9c5548d57028e3c5476b8a7f159a2a045418a551e5e3b5c52a8a2d1c0e330457b8e611dd63e547478d2315e22a9c6ab890d1e2a3b8453f8a81150630ec17f847d14ea0bfc7308eeb1f2a24340a38ee1159a2b1c5c589e71dc635745528cd11b663b1a6aec9e7171629547308eeb1f2a2a9c0a38ee114fe2b345418ac715b225ac70f8ae519a236cc7634a7594ea2a745e78d5d1e3a35443448cd117d6387c4f78e1b0c563d6a797cf2f1dce29d454e8d5d0d120d2c70f8c971c762b946b74f13853208747894ee7959a2b1c5c589e71dce3aea7adc5fd1eb535be11186d7013a2b82771c9e7171639845f585991d7e26447714a2d9c0e28b46b78ded1d1e348c5548d570fda051c78a8ed717ca2d0c5408c3b18c6359c12f8bcb184a002c33c8d1f19da11e46ae8a7518a6357c6608af71cc23bac7ca8af1154e3b8453f8a8314aa36b47368b3715ca011417f8cd11e5e27ac7a18f8918322cac7bf8ee305b236d278aca6b1e2936560ec88571b293c5678a8c990eaa25547038edd14ca381c5a18b1319ee37b45168d6e9627381c5318edd1e2a32643aa8d570e4a035c4868b1319823b847478ed7168630ec5168d6f15522a9c5788af71a4637b47308eeb1f2a314c52a8a851dae314c52a8e0714c63a346488edd1e2a32643aa8cc11cc23bac7ca8a2d1ade37b47478d23154e355c486820916262a747708b431876189c5f78c63171a3c7476f4a859e5e3db45428d0f18c62e3476f8c5314aa2a7453f8a8115062b946448e1f192e1a2411186d71ad62f8c04e8c111efe2c7c1e381d910ae306c38b8d9094cb3dec7148a651f3d26364f7898d1f4e3afa76fccd119163d864018f60991727bc4c68c8b1d7d3c7653f8a8115063c72542cf6d1a1e2f247468c911dba2bdc7308af1154e2aa41048a9d150a29fc5668a81150628c45638edf17d637446128ee300160cf468f82ed19da39a47368e3508f23a8457280451d263e846228aed17120cec6da8f370d32) (ReplayFast.packedGroup 6 0x32447854b0782f2330a79cc24919852b0e57e8b349aaf2b0c6ab4f659eca28b2561ca2d15862c1c79c4a3b8cde27e459e4a319aee30cc7838a3114762bf46154b6f9a5a051c58489f91e5926660a28a0093f328b44fc8f6595863ce665b8f391985286e5c980851ab129de53b8a17942e286c7b24e5f880624fc72f4a0393d20af45c98eba9c5b15847164b658e1a2d946924bbb9ab636942218bbb1b4d339e5da8aad19cd283e5bb8a0f14053d5e5ce818f1ead3d7e4cc8f5e983b2f3c54e8c1c942328445b74cc39a5a330c7434cb79986159a4fecaaf13fa261465b4a4d82a6293261bca97186d3ca65188f2897f72fa45fd4bdf89762f7a69fcaa31a7d354e6a98c3a995b01946564e07976e381a695ca991a5535066a08c3a97e32f1c5f84e9195423a4279dc1d51e753d7e5b28f5e9e3b159478e4f3195263cc279fc5eb1e7d271e4cb89c69e173a347854a3f8bd628fa619cf811865355e5118d5716892b0e5168ac315923d3277acde91dea32fc76e8f0c94a734b45168a53179e2a4c58c8d2d110639847434b1996321a246768c7f0f5e26a416c8c6914a6296c52389b898d331a452c89b915e22bec57b8e61130a28c449b8d31073e3e547968b3d1efe314c6fd8ac11d0d37ee5578a2d0ace0b345498dfb191e3c8c6628d230f2234aa791cf2f1df206ac79149a994a62c5452d8a4713732abc4dc8e1c9a5b34b4516caaf145931462818b6c975b2eb470f4aaf98a62abc6288ae51352376c52a8a2f153a2ed47a38beb165e2ab45538a6314d6398470f8d1d12d62cfc59b8f610f423dea557cc5115ca376c52a8a2f153a2ed47a38beb155e298c59287a114d637447d689271ede002c5568e6c964b2abc6288ae51bb629545178a9d176a3d1c5f58b2512d62ab470f4c5198a22b3c5818cc51dd23e524d4cddb0c2a26a27d6cfad159634326edca6b1bb534366868ca893533eb46288f95198931466288e611dd131467308d1d18a226a47a289a7145e2a4c62987a1131606bc6218f4717d6304c55a80111cae2b145658c4d1506311474d8b3f13de33e46068c3b14122acc59e8a7d1e221fb46c449a79cc2347455a8cf9181a26a47a28c5318a20bb452a8c3b156628bc5498a63134e3de459e89af1e8e2fac5978a3d156e2ac45198a6b1ef63d847888b3f01ae3db45e48d971aea3d242778aa9184a002c33c8d5f18723bbc64f8d9519b52ad673089a91e8a314c62882ed14aa28bc5498a631a3a3d1c5f58ab515622b143138b611ed62b641cb846d12d600440d78d5f1766312c6278ed314d628bc5da8b2f1ef62a9c5558f611a162f2459f4c5194d6376a559cc3b17fe28bc5498c531cc226a47a28a631a3a3de47a38beb165e2acc51e8ab518a228cc0b786e7102e2bf467c8cdb013a29546cf86271a863dac34081af188e310c6ec812302063dec7b78f5a934f2cbc4d389ad18ca29ac53449a9935229ac6ed49a994c626a46298a55187628bc54e8e611a3a2cf43d08d291ae615ec50489ef0e8e36243f68f109ae72cfc5548e91013a336c2bd8a091cc22cf45658d731e221fb463880531d0e31d47768c92935329ac6e84d29945e1e845e78a9d1a3a303c6068d2919f137467a38b2f1ba23dea776cba11dd92db648c8a8293632db44d849af935e2cba7b5ca2f153a3d1c5f58f6a935f26bc4d48a6314d63a7a517ca2f14d6376a7c2c16f1b1128be5178e611a3928be5178f851cc233045de8ee919823d3c58d8cff08fa314a67fccff19f12c6e7748f1116793d3e7ca8cc4977b3ba45de8f951989330630a8c52945f28bc52a8c52945f28bc6608f4f1f0a279c5c58b1b184e3d1c5f58aa5166e004466b8ab315622d3460789e717163eb459e8f11028e3b1a613ccf91f5a343459e8c271c7e3c42517cacf145e33145818ee91f2928be6608f4f1f0a2fd45174e9f94d231927a7cf4f1a1a3472660ccc11d3e2c6c7a38beb154a2aa45318a6b1cc23ab40058d5f164a314a74fcb3f1cc2347253aca0b14e93ab67a38beb165e2b2c6128ead1796249c7bd8dd1195133065678cc11d3e3e12660ccc516063ba47ca4e9f9cc23ba459e8f111d3e27ac5628acb1982051c75d8b810fda347459f8aa116363d1c5f58e6b1a9e15ec61d4d4f828e347459f8aa11dd22c6c7a38beb1e8a314c52a8d4f08da35e2735cc3b18a6282452a8ad91b1206bc60c8c4316513a7e74f8e611a3a33e467f8ee91e222cf267fc9eb1596051c75d8b77187628fc7438c9296372a5c58d4e9f9d3e33fc7c24e9f99f2398468e4b1b9f0a2c6c7308d1c96372c6c74f82ff1e8e2fac67c8aa9155a29ac57b8e611dd2309c59e8f951e22051c7358e611dd22cf45318a6b1e22035c0a38f951d3e0bfc67c8c2716363d1c5f58b2f15962b147898b3f190e002c33c8c791cd230e461d8c5307b232cc7a48d451a22261c74a8cc49cd73d1464a8b3f190e002c6af8ee9167a3c447a38beb18a629546e9809d028e309c5658e671cd62b8461d8c531e8e2fac5658d0509de3d247798e8719252b866628ae113d63b2436b4d95980e3652764cbed1d9129de53b89f91a6633ec5648f731e7936ce53b8f3c9e2732c47894dd199623742783ccb11e0d33066d98cc0995332a46604deb9bd638a27a4ca771e913dee6588f7a968b29dc5a24cc599a23312534ccb114d131ae6358c9c9447)))) (q (q (ReplayFast.packedGroup 6 0x2aa45e88f011f462cd43de8ea11a0629cc5378f011f462cd46f48c991b6626141cf8caf15ee2bc45548bd10016093c5958ceb1a063ac45788af7165628145398a6f1e023e8c59a8aa7155a2aa408b84af1b1227c46a98d7699d7329c6758a9b16aa30941a58beb192e29cc5378fa3166a1ef45538aad15522ccc6a98d769d43331454f8ea10696325c20186d6966739fc5568aa913e2265c3288b3317c6088a6cccb091a06364c7b28ac9196e1a1c1278d991b26340c5848f6513f62b2465b8c0711321a6416c89f7141e33dc6f48f011a36326478a8b5f1dea3b845c88c731ab236744de8cf49b3336647ac8bb517a22f7453b8aa714c629ac55589fd15a20e7c7858caf1922356c60c87a90c6633146758ded194e3bac7478cdf16ee2df45c18cd31bd2370c6fb8c9908861d645d88b391b8e3a4a7accf59170a1ea43198cc513fa36cc78d8c9918d637a46a58b6f07be32525c2cf591e36340c5c28b090d0e208c1448cb50bd626141cf8c3b18a628fc7798b831776334a5c2cded1e123c52675cf3b1a0629ac5318f0b19222aac5378aa714e62ab45548bd113f633dc7848c631bd23e8c4f78c99166a1ef46758e93170a3afc6a98af31aed33ae3ac8cea9ab71a1c6cc8bd117ba29ac5318f0b192229dc1cf8caf15a227ec0058d5b1afe110c3ac8ad715be2e0c5878be11b4a29ac5318aad1552150c19486250016042c3d78a9f16a63a84344834b18fe288c64b82cd1bc239cc38f86b11d3a302c2b48dbd1482291c6db8dc89b4b33147758ca719ee3a4c79d8d0314e629bc7848fa3166a27ec67b8de9193229ac5318aad15522a4c7988b530696318c64b8b85191615a457987531aed3bae5848a050cfa3baa5eecbdd044a3692568c93714461a246964f1b9a0629cc53789851ad20e7c7d18caf194e3c2265acc6b1b67340c5398a6314d629bc6b48c331f453d666818b090d0e27ec3d78f591bda36cc6358ef5130a0e7c6578cb5194e3c6c5e98a7314c629ac5378c331f462cd466f8d7f161e2f846698ed11aee3cb45684f1b96123cec6818f591b6626141cf8caf194e19f44fd8cb51dea31ac78d8c190f5218cc6628d4b140a045c4f78a6314d62d0477f8b771386316c75f4f1b9a062c247ac86871b6626141cf8caf194e31ac6f688230512356c2218b3914c629ac77f8f6d06ce3a2c5078be11775337e7588c190f5218cc6628d4b140a045c4f78d890dce30ea5ddc4ef177536ce5848f3f194e32bc4c2839e9eb3340c58489fb15923d6467b8db31dea0e7c7708f3f19be3c6c79d8eb1161227ec60c87a90c6633146318a0513d611445c58eb7169229845148c749e373c6c68d897f18e53c6e5848bd30d0e35fc5f08cd31de230ea507cac9158237b45078f1b1612355c6818ded06b227cc6658ca71e7e31ac74b89b31b660e7c6698ba316ca298c5984f1b9e3626141cf4f1b9612355c6818ded195e334c6538ef312d22e8c5b285eb18d629cc5318a6f1ad23c6c7d14a0f941e32ec6658e8b194e2dfc6ab8b0916ce2e8c7478d25198a30244bb879115ca14a470b8c4b17b61a344d18dfc96ff334c4c2839e941f2c246f68937136636cc1cf8caf19a63a2c6538e8f198a25dc511852893e72c241ac8f6d1996329a77aca6b1de927de5e88f310d12288c5e88f31189a004463f82cd05b21a6444c8c071eca2b2465b8937152627ec61d8c5306b225dc6628ccb13ee33dc4fa8a55043227ca511cd0314e629bc70e4ccb99962d9c51149f59a062c247808d1b138e35da4fbcb0913ce37b46538e8f13ee334c6d9839e9447355c6578ccb073e2e8c51189f51a49284652a89f38ea60bb44f94eb18fda2c227aec8b31611355e1408b0893cf10545844f3b921a2c226e6c61716112d1e0a38b089b2708245844e7f8d662c2273ec47d1c5939ee73d8e7d1cfe364c5a38b6716be1da46e64e2d94aa38b24bec97d13ce3cea5a2c57f168929de53b8d569f0b18cc7bf4e2f93da38ba768cb67132e3b42594cbcb165128265048f8492ef2a647394f2d90763cb277bc3c10a6e1b42681cf951a05285e50b8b3c94ef29dc59e4c8b99162cf26c0cb3d0e7619446c04a3b94763bda4c6c98d1679394651d8e509c37386c59e4b9f973e2cf27bfcf7f167931d663a8b3c9323264459e4b2b96562cf2577caef16793e5651d8f949f5f01ec7d74e9f94c629ac74f4a1f947600740bb8a1e967b28ec59e497d97222d7c5b5897d12f625dc5cb8b6f13ce3d7475888dd1422283c5bf4d0182a6340250ac7531b9d28664cd887f164d34fe5728d3e947728ec50c8a1518e93a963de8ea49387270c75f4e1997a604d46d249c393863ada61ccc391c32369c60084851b812ca612f8b289b33144c1538d5a98573a4c5358c2a938b3cfc7b24e2f970a07547174d839b0627146cc4b2995422ca26f0cde11512378a796c59911e228c2696cbd11e61369e70c8c391b4d28b65e48d4a955f1a2460e4cb9955e32e2784caaf1e1131265578c489bd72abc6f54e47955e391a72dcaaf1cb533f65578cfc9d0b3a145164cb5955e32d2569caaf15a537ce5578df2991f323c5164ba5955e2e9270ecaaf1c393bf677e8d2c99ef2abc67b4c63955e318a584cd2d161227e47964f4d8b16330a61ac2190492315461a8cf2968b122c63b4f818c2a34aa746c88b19853a1e0a28d2a9857) (ReplayFast.packedGroup 6 0x298c5358f071f2a27f457b8af114de2bec5398a23166a0b6c26d8fa315fa30cc78082ff18d6352c5c58ebb19863d946078b5708a23dfc77e8bd317c2103c6e18add1b552c1e5318a6b1e0e3e545378afb14e62c1c5848d0315e22bdc5e88d03179e2ed45d88aab14de2a9c5398be11bf237dc67e8ced13752f467bf8919179e210457d8f95196e29ac5318bd11622330c64782bb1a8e0d646768c7f1df21ebc0858c491dfa34dc65c89091b412f465e78bb517622aac5538df719da26ea583ca23166a1a2457e8b07183926865848ded1a0626141cf8ef119a62bdc5788aab14de2a9c53989a114da2dd45e88b091f2a3d5c7b24bd19efe2f445848f951e7e3d925e8cf2d17a233b44dd8ba49e5b340c79d8be1026a2f4c5318a6b15f63e5465b89fd14de29cc77a8c6b1a9630cc67a8ccd1f46270c7428b3518323cb478b8f41062239d46bf8cc29e2f29ac53186c910be2f8e6358a30942f318c5848985073e32bc5788af7142e3e544fe8a6f14e62f8c6a589ed18763c5c6818f3b13da2bc457b8af31c362f4c6298afb1f2a32dc5378a6b14c629cc5698f3b13da2bc457b8af31c3617f4629899b142e24dc0a9897912f62dac7be8f191db2380c5848d41126d3c665848afb1f2a32dc78c89b11dfa26646474ad3944637cc59a86890a522b4c7d18cc318663cc46358b8b1d7e322c4bb8b3d13da32c47b3497798323bf44bb8e849e2f329c5938f17077e123c2138981185a3e8c4da8b351ad228044cd824109aa27ec60b8e7b181e37b45e98985073e3e545558aa715f627146358cc310be2f443de8ac694033dfc7ab8f64964f39fc120899b164d3df67be8b0895e7340c5848f3b18a6266c4f68a6314d62bec7ca8cb713fa155c5788af7142e29bc5398beb1e2e2bcc1df848f084e26046168fa319323a147018b351ad21dec4268ed902a62dac5008e0d17e23dfc5068a67171e287c63a850d1d6d2fc65558aa90c422fc469d8b1495a7340c2c5865d15a528066f68b0914e629bc7d18b3502a62bec7ca8cb7130a0e7c5e98a011986323c2c58bfb19a62d9c0d58dfc97c7340c5378a731bd23c047d18b3517c63b0c6ab8ef493f739fc68189fb1b65355e6f68b0918c6355c42f8c991b6626141cf8caf15f63e5465b8af715e22ab45548c3b152615fc4dd8689069633b464b87af0446389c52989a919de3a145b48bb119a63b440068469173e329a761cb091bda318c73f8d031bd232646d98985073e32bc4f48c3b1de2334c6298ec31a062d1c5d889e91e0229cc5378fa3166a298c7ca8af715e2054c6808c2b170e3aec7b28c0f16ae2b347bf8efd17a605145fd4ec3994e27ee4fd8ec319e934065558aa917e234ec68049c596123e544e24be39bda340c73f8beb14e629bc7808fa3166a26141cf8aad155230ec5f18d031cfe318c6f68b091bd2314c61d8c991b66265c5398a6f1e023e8c59a8985073e32bc57d8f95196e27a47788b27143226ac669816f02123a1465381f31dfa34640a98ae5195a330a5f1cef5152615fc4dd834b192e088c5f1823d1a3204246184ded9bda318a666cd031e76298c5358991199a3afa78ccb09172e27bc78c4c639a063cec6318deb164628e45548aad154e298c5358f091e0e3e8c78a8989166a33dc6f48c9912fa26446668d531dea2e2c744497d9a0625f468d86c91f2a2bec65b8aad15523a143a98a9718a628443408c97044624fc661497d9a0637a464c8aa7155a2aa44be8cf518a62c246f48c9918b62d7c4ce8e05161230ec39f8c7292fb2d7c6a9897d1de9316e681880318b5318e6818b471bd62c8c51c8aa9155a2a9c5318a6b1f2a3c247838fa31e2a262459a8cf718c61d4c6f48c991d22314c30a8d031612364c5358de91932298c6e9825f1dfe2d7c7ca8afb196e060c7428beb18262bdc5788aa7155a2aa454b8c3b1aa6267c7d78ef518e633d45c88ee11ab2345450d8c8f180e30ac51d8f7f178a2f7a748cefd18a6354c52a8ef51d223bfc5c88acd1ec93a463648e909ba71d4c5538aad15522a5c6298a550c2a2b946e9896b035e387c6218bb918492d5e7ca82bd1ec937ae6818b471bd62c8c51c8aa9155a2bec5318a6b15563e547848f0b1e0e3e8c6bb8989166a33dc6f48c9916ae2fac5798c63152a2f2c612800b12ce33b47338aff146a2fc44f48c2b170e3ae475d8f6519862fb422886d708063bf25abcf951eca340c5848a6314d63c1c4c48cf71bd232647848f151aee265c61d835916ae340c5a38e7f1876314c57d8f951986298c5358f07131233dc7848f151aee265c57b8af1155237ac5018d031e7628e45918f091f462cd449f8a6314d63c1c4c48cf71e16324478a8afb1f2a32dc5568aa917d22f3c54989bb069633b469c8c9700163ca436b8e2f0806318c77e8b5316663a12501cef513d2280c5938e5113e23dfc5ff8c631dfa28ec5e984031a7d2d5e67a8b631bf937ae5848d0314d63c246f58f151aee271c5ab835918752d5e7ca8f6493833cec4f685651c353e165548af115ee3e1475549f19cfe27c40b789c093f726845844ac99eca2b2465b8d9913f63a125e8cb0917a22ed45368ef116d22d5c66949fb930a0e7c65789fb1d4233dc6538af715e22ab45548bd115263cc4441834b192e30467588c3b0dae0f646088403198a2cac08b8c709d43340c5378a73155a)) (q (ReplayFast.packedGroup 6 0x32bc7ca8af715e229bc5358a6315f629cc5548e0718663bcc6698bb718d62ed45e78e1919862b0c6818bcf176a2ec45558a6f154e29cc5f0888b1a1637dc6f98ced1e2e3a92561cf7f1eae329c4208ac302f22abc1ac8b071df22a6c77e8b6d0d1233b463f8e1d0f5e002c20087bd1dae3abc6838ce709262eb270ccf951ec92ede7ca8f651bda318c5848985073e32bc5db8ca715863bcc66988411c322ec47ca8af715e22bec5058cc31a6e0d6453a8b411efe2dec5c18ba117a6162c63a8ecf057632845d8858b10822f4c76782bb15f63e5465b8aab154e27ac4d08a4d1c422a1c6c48bff0af636ac74284011a3e3572526ceb10b162f4c0b283eb05b61eec26d8a4d1afe2ffc7994ca19dfa32846648dab028a314a69bcded18c6340c5058985073e32bc5db8ca715863bcc66988411c3229ac5318e071e022bec7ca8cb71e0e2bdc5788a6f14e624dc6b48a23174a2bf40b2867905b61aa42358d3716122bec7ca8cc31082103c37a8daf19422fdc6a64d379dfa27ac69b8eb1132237c269bce850b32034c69b8bcb17a633946da84ef18a536267588d89144a32125dbcded1612340c7588f3b130a0e7c7798cd31762381c7808afb1f2a32dc4fe8af715e22aac5378aa714e62edc51f8f571e7e330c5c18ba11efe24dc63a8bd3026a288c67e867909b637e46bf8a871832337c7a18e8514762fac7d28d4a976f3e547b24e1998c626141cf8caf1f2a38646f68985073e3bcc6698af115ee2d5c7bf8be1026a2f4c6078bb115f63e5465b8bb71986323c2288efd15863b3c15d8ca1199236ac0a28c529c33329c2f58f6499432ec45788af71efe2f4c09a8afb1f2a2f846618ecf194229ac53187af02161a1c69b8e1915de1ea46d04ac394c629ac7838a6f14e62b0a779cd031612381c5358a6318663c1c7ca8a6f15f629cc6618f651de62e8c6018bb517722efc5e08c6b15862c245788af716ae3dfc2fe8c0f1d9e3bc449b4c039612340c7ca8f651de6303c4b48afb19862b046018a6b14c6381c6198af715e229bc5398c1d1612340c7ca8f651de6303c57d8cc31582300c5358a631c0e30cc7838af715e229bc5398bd91de22c225ecc9371ad2288c67e8afd0d120b6c17b840f154a0bfc5b68c6b16ae3dfc2fe8daf17b22b945944c1d9dfa3be42288f7f18d617f448c8c1d0d120d2c6768c7f1c2e387469c8e3d0f5e1a1c20082bb1dc6293260eca6314d63c1c5378a73150230725d1cd0318c62c247ca8f651de6303c5d18a6b14c6381c6198985073e32bc6538a3f18d63bc4557ca6314d63c1c5378a73126e35a45118aaf15f92ca66818a6314d63c1c5378aa714e62ab449b8d691cb62bf45528a551be92b0e17f81531585307660e8ac2932327f460c89911652352a5f5cd031e0227f45358a6315522fac7898d4b179630925d6ca63154e2ab45d64e079f2a381c7b24da99a963bd2703ca7314de3e8c6b48b351aee2aa47038da9108230dc584835913fa278c5508a9d154a268477e8b7b172e33c46a584511de930de61b825f179630946638ed6986f35dc5398a6f1f462cd46b48e071b5230dc5848eb110822ec457d8f951986282c65b8af715e229d47bf8bd31e82162c7428ca11dfa27ac2288b2b1be130de57d8f9519862c1c15d884113fa3bd46a58b97134227bc6298efd08fa295437a8c369b53318c5848a7314de3e8c6b48985073e32bc4fe8ca71e7e36a44f18aa1153a268477a8b971a9536a66318b0914e629bc7d18b3515e22bdc4c2839f195e329c7ab8f7f17c204d45e98bb10d9236a44b5801116a236dc48a8c3918a536a66318b0915f63e545398a6f1f462cd45788af7130a0e7c6578ca71eae3dfc7a08be1026a2f4c5d88cc30d9236a412f8c5516122bec7ca8cb71d0a2bc457b8f571efe2f8409a8bd319862ab455487af0622399c73a8e771afe36141f18dc315be304262acdb7148e24546298c3909b611ac6bf8c551b0936a65e986c915562a9c6d481651c422a2c3a98dce9e832f845e98bb10d922aac55385991e821ebc0b28d5f1c422a1c5458a149c0f37b45848a7314de3e8c6b48985073e3bc466949a1942e2682767ca6b14461bdc0b284db1b6e370c22187591d9d2ede6818bb1155629bc5538a73176e381c67e8df8934337b46318b09130a0e7c6578f951de2334c4d08ca7160e2e2c5c08bc717a63d945848d031e7637345788af71efe267c5318a6b13fa155c785835914ea2e746fe8ef5197e31ac6788b7116c6352c5338cf51c3607544e189bf0882326a5c5cc631bda2c244c2839f1de2334c65789a1194e2c1c57d8f95196e2bdc5788a6b14c62e2c5888be11986323c7bf8f2d14ea2f8a5c5cded18c6340c5848b471e7626141cf8caf1342329c7788cd3160e2e2c0a98841133e2bec7ca8cb713fa2bdc5788a6b14c6381c6618c8f05763cb41ac8d77146237f47808c6b16ea2d8c6a58ebb14ea2b3474f8c0f1efe3bf44e18c1913223864742868712123972703c15310822ec45558aa7176e22e47038df91a16059471b810f1b6e29746e04f2d98c637b45848b47130a0e7c7788cd3195e26846538b07171621045d8899f15f63e5465b8af715e22b0464783591bfa2df45ba8b6319e2303c6508efd159a209c7968f7e99430aec0a9840f1b5610040608ca1188232946db8a47151d2e2e6818b471082) (q (ReplayFast.packedGroup 6 0x5cc5498f9515f6330c6818f3f14c629ac6f68eff18d629cc5378f7b1f462cd42458bb5154e2ab463b4d69926e35a465a8a231f462bf43448f7b13823a346968cc298ff2a8c6f68a6b14c60efc2138a69166131de15d817918ee1a2463f8c4d1b5a10045a6891d0c5637d2551cf3f13fa2a8c77a8d4b152a2bec7ca8cc31a062c246318a7314de29ac5318f3f154631ac6198fa3166a37b477f8cb5130a0e7c6578afb1f2a32dc5568aa91582323c4e38a311876314c7b68753127e329c1118d611cf9271e6818b0914c629ac6f68f3f154631ac77f8cb5138e0d6461d4aa398c62c245518efd1bda26141cf8caf15f63e5465b89fd15ee2bc45358a631552304c780893715262a6c5608c8f13ea352c5e48a43189a2d546a38e8d194e3cbc7bf49f595f63e5465b8ac1191e24dc6f689f506b230ea54dcafb1f2a330a780cd03182637b44fe8a6f14d6298c5398aa91cb62cd47d18f011a962f2454d8a429827340c5518afb1f2a2bc457b89fd14de29cc5548a9d1826288c5d28b350d1219e42358fa31e02352c5e48eaf16a6361c7468ea30c4e2b246614c13954e2ab45548d5295473e5457d8aad15522a8c6618c131e72100c4418f311bd233cc3a98a489bd3318c4c2839f195e37a47458afb1f2a304c79c8aa31eca37b45318a6b13fa2aa449b835913ea352c5e48e2a9e63340c57d8f9518263ce466189fd14de29cc5118b350d123e8c7988a2d1e0137a66818c6315f63e546098f3915463d946618ded130a0e7c65789fd14de29cc5728de91a062ed46f68a6f14d6298c5538a73155a2aa45e48a751bda29ac5318aa7155a2aa470f4a7596aa29d26f4cd4b1bd23c0464c8fa31b662cd461a89f50cfa329c5a28c5f1d0d30d63a98c3498273e545518f6515f6330c6098f3f13fa2bdc5788ef51a962bbc6298c631a0629ac5318f3f18d626141cf8caf196a37b477f8b5f194e2e746078d7d1a06318c4c2839f195e3cfc5318a6b196a37b46358eff16be329c0a28a7314de30cc7d18b3505762e746078aad15522fdc49f84031d0e0b3441c8e4119ae15a45208b4c9afb340c584814514e629bc5358a631e7e31ac6198fa3166a32d46f68eff138e35f45184aef9efe2bbc5e683e31476002c63c8c5315ca100c6ef4e2d828a35f67438d7d1c592d7e5848b9d16be19f43b289de981f318c5848b5f181e1bd4653867d13bd2a8e79f89fd15462a7c6d44a759cb629d46fa4e2b9c5631ba70fc689189a387c53aca5514853cfe79f8937144614a424b806115f63e546618af715e229ac5568aa918a629d45a38f7f1dfa2a6420183e301063e0469583151d513cfe6318b091f2a3d9457d8cc31bda26141cf8caf14c629ac57b8af114de29cc5568aa91e7e3b846538a751efe3d3461d8c53168e267c77e8c731ef63e8c54c84031d0e2cd4166893f1c821b5a53acb0918c62d1c77e8f951eca2bec6618c53187626141cf8caf1eae29d465389370dea051451185291a552d1e5a38f951eca30ec2288acd1612282c6f68a6f14d6298c5398b7717222d047bd83591af528ee5548efd14762a8c7574ded9bda30ea746cf9515f63a327a6cf9515f63d326f6cded161226141cf8e0717022ec46698eb11de224da758cded1a063ac450b8985073e381c5c08bb119a62bec7ca8cb714de29ac5318a731552288c59a86791f4630cc7c28b091cfe3d745378a73166a3e8c511867913362bdc5788aa910fe3d7c2348e9f1b022a5477e8eaf18322bbc4068d829f0b3a1444a8b531f0a3aac4f18a9b154630646358efd16ae282250bcb091bda26141cf8e0717022ec466989fd142e2e5c6a58de919323bc46d94b81968e27f457b8af117022f3c5e58bd3142e3dfc4ec8b971a963bd45ab8eba97633e5457d8bb11582330a5d8cd0318c62c245d88e07130a0e7c6578afb1f2a32dc4fe8af715e22aac5378aa714e6330c6478b8314462e9459a867909b63e8c7808a6d1a062d1c5378a7317062cd47d18a6b14c630cc511868915f63e5465b8c8f1986381c5788af716da340c4208a6f14e6288c26d8497174a2ec45558aa7155a2aa45f0858b1b8637dc56f8ad7150e1b5a5b6cf7f16da2c241ac8a751df231ac77e8a9f18a12db65b689e3152632d45ab8b931d752db65b68b4715e22bdc7bf89e916ae2e4c75d4b6d996a05e45b64a6d994e3d5c5368f7f026a2f846bf8df719be2ed45438e85196a2fac4f48b269707318c5848afb1f2a32dc6478a0b198626141cf8caf15ee2bc449b835914da329c5c18c0f0b162d045ce8f7e97072e0c6648afb1f2a330c4208153057636c41458c529707318c49b8985073e32bc3d7828910461a1c5c18a8d17823bcc653815313ce37b457d8f95196e323c49b83591416330c5d88e07133626141cf88411b6e24546008dc11b7e0a2c60483c11dee05bc68c8cad1df92e0e5848c630ca61ebc57d8f95196e323c49b835919862ec44c2839f195e2bdc5788aab154e2ab45548df717062f846788f7f104e3d5c77e8ca71082054c15d8db70c42292c5238915182a100c54c8e5f0f4e15a2536cb0915f63e5465b8c8f1c0e2bdc5788aa91eae29b47bf8b7d16f22f847758a171de63bf451d800515463e4a779cb0915f63e5465b8c8f1986381c57b8af11eae29b47bf8b7d16f204d46bf8eeb1476285a703cded18c62c246818985073e) (ReplayFast.packedGroup 4 0x18a62c246318d03154626141cf8caf1f2a2bdc5788a6f15f629cc7838f3b13c627bc61d8efd19863d9477f8f7f1eae329c37a8e2d1f0232946f94eff9f2a2a8c79d89ef1dfa3c1c57d8cc30c2a3bfc6958d0315463cec4f78efd1dfe2bec7ca8f0713c6330c30a8a5517ea37b45318a6b14de29cc1668c79188239147238ad51baa39f46cc4f3b9e762a8c7bd8b8d1e0e295479f8afb1f2a32dc57b8af1154e2ab46358d031e762a8c7bd8b8d1e0e295457b8af114de2a9c5398aad176a2a7472d8f07154e2ab45548d529cb7396c59a8df51f462b9477e898d1006230474f4c6b98d6333462d8e851c36322c75f82ed1dfa30645728aa51dfe39cc1668c791c922ee45e08cc318f611b46cc4eff9f2a2bec1f18cc29ef73c1c6818a7314de29ac6f68a631ef63e8c59a8f3f1dfe31ac5538aad1552354a783cc3b15463cfc6f68a6314d63c1c7ca8af715e229bc57d8a731ad2340c6318f3b1cfe2a8c79f8ded130a0e7c6578a6314d627f42ab8a6f14e632645848c6312f62a8c79f8985073e32bc5318a6b1e0e3e545378aa715f629cc5568f6d1e3a329c5188c6718d62cd45da848b152615fc63b8cc299333bfc7bd8c9918d63e8c6bb8b3513da31fc4d58ca71efa2cc45348e2f14ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000080080000000000000000440000000000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000080080000000000000000440000000000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [8,34,46,58,102,106,175,187,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b51,b53,b87,b93,b121]) rfl
