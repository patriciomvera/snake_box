import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 463107498759)) (leaf 4432411)) (.fork (.fork (leaf 40132468775) (leaf 140202833862863)) (leaf 4571537))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4555249)) (leaf 53332690001951)) (.fork (.fork (leaf 4571549) (leaf 120406926254107)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 17044242358287)) (leaf 35737416605737)) (.fork (.fork (leaf 62125695672361) (leaf 4407755)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 78624276406403)) (leaf 51944013910)) (.fork (.fork (leaf 18143888236565) (leaf 47832447000599)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 124801751228515)) (leaf 51129237069845)) (.fork (.fork (leaf 67626206978075) (leaf 141303419347177)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70926620958809)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4522497) (leaf 56515293)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 131404458745903)) (leaf 4506061)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 1010224360840251973481320742936)) (leaf 4522391))) (.fork (.fork (.fork (leaf 43756789853) (leaf 35736342749209)) (leaf 70927023743073)) (.fork (leaf 83022322917507) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 69825364353055)) (leaf 4424149)) (.fork (.fork (leaf 4588021) (leaf 141303956299993)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 460020114175) (leaf 72019286777859)) (leaf 56171187)) (.fork (.fork (leaf 135804653084887) (leaf 110512261243017)) (leaf 15935667331822084195)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 124808731320451)) (leaf 105015105904807)) (.fork (.fork (leaf 58203051) (leaf 117110136348821)) (leaf 56351433))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1049828770395719859609753681960)) (leaf 4358529)) (.fork (leaf 16079734143533146123) (leaf 124802288148579))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 43354087511)) (leaf 4424165)) (.fork (.fork (leaf 130303739125805) (leaf 58219437)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4563499) (leaf 16084238292916330507)) (leaf 4456961)) (.fork (.fork (leaf 52212482138) (leaf 657)) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1143923699357457876775989264462)) (leaf 129208120270947)) (.fork (.fork (leaf 140204578660475) (leaf 43433863536647)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 450892194535) (leaf 62127843434573)) (leaf 30238650343447)) (.fork (leaf 4587985) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4260119)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 136905372803241) (leaf 107212249784323)) (leaf 4227333))) (.fork (.fork (.fork (leaf 467537224469) (leaf 102814740275227)) (leaf 57088803)) (.fork (.fork (leaf 138001260109979) (leaf 58384705)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 132506252353681)) (leaf 5014110)) (.fork (.fork (leaf 106115691372719) (leaf 137996964618331)) (leaf 57269049))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1109252612881106658073752371264)) (leaf 436126442177)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 841863304062557166928214392852)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 141304358985967)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 120407060602907) (leaf 128107668906181)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53331750363153)) (leaf 140202833862815)) (.fork (.fork (leaf 129207986053219) (leaf 53332287348761)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1208304440340565946931072008296)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 127008828317795) (leaf 124806046703747)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4440523) (leaf 67627415068771)) (leaf 134705544077493)) (.fork (leaf 133605897822307) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 57252663)) (leaf 121509793341517)) (.fork (.fork (leaf 55614063) (leaf 42334217674757)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4506029) (leaf 92919001391241)) (leaf 53331750412361)) (.fork (.fork (leaf 641) (leaf 141303419248833)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 123709890863261)) (leaf 457066963705)) (.fork (.fork (leaf 4571529) (leaf 53332287234073)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 50064736314)) (leaf 114912858317001)) (.fork (leaf 4211023) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 123708011454621)) (leaf 114912724033613)) (.fork (.fork (leaf 623) (leaf 649)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 30239321546759)) (leaf 45631544647683)) (.fork (.fork (leaf 68727597867061) (leaf 103916265447477)) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 66527500738633)) (leaf 98)) (.fork (.fork (leaf 55269957) (leaf 123705863938201)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 127007486189767)) (leaf 1049843277800734667185996464168)) (.fork (leaf 138003407855771) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 54548973)) (leaf 136905372803273)) (.fork (.fork (leaf 4407791) (leaf 123705863954585)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4407683)) (leaf 52822711)) (.fork (.fork (leaf 35737416622125) (leaf 125909316690019)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 47782756376)) (leaf 16516627844052246619)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 46734412161093)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 140203773255855)) (leaf 454248047345)) (.fork (.fork (leaf 4538777) (leaf 4456849)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1242968575345848894931856703606)) (leaf 56531679)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304224686305)) (leaf 4260129))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 140200686117023)) (leaf 43432789811215)) (.fork (.fork (leaf 4456905) (leaf 54499815)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136905775325399)) (leaf 57645927)) (.fork (.fork (leaf 4440475) (leaf 46173003905)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 131403384938543)) (leaf 101717107974313)) (.fork (leaf 30238247673863) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53188935)) (leaf 35737953558581)) (.fork (.fork (leaf 4587973) (leaf 114912724066501)) (leaf 54122937))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 130307497500869)) (leaf 87420906365063)) (.fork (.fork (leaf 53823291506) (leaf 4292941)) (leaf 138001260044443)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 452637237995)) (leaf 62129453998121)) (.fork (.fork (leaf 132506789404841) (leaf 53025075)) (leaf 54335955))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 139105067032699)) (leaf 673482905652376172523805573128)) (.fork (leaf 136901614297269) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4538829)) (leaf 615)) (.fork (.fork (leaf 47834058006599) (leaf 15971647750865510403)) (leaf 4522465))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 101717107974297)) (leaf 16480616639220310139)) (.fork (.fork (leaf 631) (leaf 30239724199943)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4465183)) (leaf 137997233119347)) (.fork (.fork (leaf 50601672770) (leaf 4456841)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4571561) (leaf 76424849481731)) (leaf 990414901474535384244131266576)) (.fork (leaf 4506001) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440469)) (leaf 141302345244833)) (.fork (.fork (leaf 44964896879) (leaf 14844950634499)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 54712833)) (leaf 4588031)) (.fork (.fork (leaf 136905775308983) (leaf 135805726941411)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 58384719)) (leaf 53331750395977)) (.fork (.fork (leaf 70926621024345) (leaf 72018481422339)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 990405230067978467210733617168)) (leaf 39035280089091)) (.fork (leaf 53332287348809) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 54628696190)) (leaf 103915460059181)) (.fork (.fork (leaf 54663675) (leaf 445120127705)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 48934106603545)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 130303739076653) (leaf 136904835899561)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 679)) (leaf 132507192058031)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 693292363247137775041065943048)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 45099130993)) (leaf 52231030431771)) (.fork (leaf 58384761) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 16512123694669062235)) (leaf 57449295)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53221707)) (leaf 4473301))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141303419314385)) (leaf 4555181)) (.fork (.fork (leaf 4588017) (leaf 51129505521691)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 130305886871629)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 136905641205941) (leaf 86322064891931)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 53332690001999)) (leaf 58383297)) (.fork (leaf 861672762837928402911926845516) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 38521659407)) (leaf 468879565591)) (.fork (.fork (leaf 53330676293661) (leaf 123708011454617)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 99517816152117)) (leaf 114912724066449)) (.fork (.fork (leaf 4506031) (leaf 109410601984131)) (leaf 65426781003799)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1084492905179650891422031331382)) (leaf 44535388905541)) (.fork (.fork (leaf 4456839) (leaf 4465183)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4506083) (leaf 43431850270727)) (leaf 95115071070253)) (.fork (leaf 121506572230797) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 792339658304644129070137147424)) (leaf 85214231748619)) (.fork (.fork (leaf 109411004637315) (leaf 1138976170440675999679115264076)) (leaf 599))) (.fork (.fork (.fork (leaf 601) (leaf 4489729)) (leaf 139103322218701)) (.fork (.fork (leaf 131403384741935) (leaf 29139004465157)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 140203907735759)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 4210971) (leaf 56875785)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4506059)) (leaf 131407277777123)) (.fork (.fork (leaf 4260169) (leaf 55531042086981)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 54319569)) (leaf 132507057627309)) (.fork (.fork (leaf 123709622493337) (leaf 469148033815)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 42817151055) (leaf 138004750229731)) (leaf 62129454227497)) (.fork (.fork (leaf 136904298930329) (leaf 1105924)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 141304358969585)) (leaf 138005018599603)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 106115557138605)) (leaf 4555191))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 57072417)) (leaf 136905372803301)) (.fork (leaf 88521223397517) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1178595087880760525202285363292)) (leaf 455456154355)) (.fork (.fork (leaf 4440533) (leaf 72019286745091)) (leaf 671))) (.fork (.fork (.fork (leaf 673) (leaf 96211495690287)) (leaf 4260193)) (.fork (.fork (leaf 127007083520135) (leaf 112713163448397)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 128108474425541)) (leaf 4227353)) (.fork (.fork (leaf 4276505) (leaf 5021876)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 4587983) (leaf 26)) (leaf 4473241)) (.fork (leaf 119307280507029) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 440556167885)) (leaf 24740152582149)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 53332287348821)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 54696447) (leaf 55974555)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 118208171548823) (leaf 980510172086854270676569718796)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 475188568873)) (leaf 54876693)) (.fork (.fork (leaf 4522451) (leaf 66524279119897)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489633)) (leaf 64328209031237)) (.fork (leaf 55530505150469) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 51272843340)) (leaf 4440461)) (.fork (.fork (leaf 136901614280873) (leaf 1218209169838954549289179250796)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 29139004497941)) (leaf 105015105675311)) (.fork (.fork (leaf 113809185431687) (leaf 141304224768237)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4211027)) (leaf 54303183)) (.fork (.fork (leaf 113811198697607) (leaf 1049843277800703140339202981928)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 55531042054213)) (leaf 122608365592731)) (.fork (leaf 58399683) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1124119076801887445271303995462)) (leaf 58384647)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4424089)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 127004935774343)) (leaf 439079592649)) (.fork (.fork (leaf 123709085556881) (leaf 70926889590881)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 460154348287)) (leaf 52229017165851)) (.fork (.fork (leaf 54909465) (leaf 4555261)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4538779) (leaf 88520954912905)) (leaf 99513654485013)) (.fork (leaf 4497955) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 141304224751857)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 42682916941) (leaf 1178586625400023222798062420060)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 4538837) (leaf 67627683438643)) (leaf 4538785)) (.fork (.fork (leaf 128106594902153) (leaf 119311441666201)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 432904823479)) (leaf 4456887)) (.fork (.fork (leaf 4587981) (leaf 62125695688749)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 85222151577731)) (leaf 62128917192777)) (.fork (leaf 473577759523) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440499)) (leaf 132507192074449)) (.fork (.fork (leaf 92918464454791) (leaf 827006209981051255601953849414)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4588005) (leaf 1030033819615609698665949691936)) (leaf 46843117578)) (.fork (.fork (leaf 4407711) (leaf 585)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1005271996146404661023355322390)) (leaf 4440531)) (.fork (.fork (leaf 53332689936415) (leaf 53332555702301)) (leaf 172))) (.fork (.fork (.fork (leaf 49796268086) (leaf 127008828350631)) (leaf 841863303177095435342177665044)) (.fork (leaf 130305886871749) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 95119232573485)) (leaf 458812007165)) (.fork (.fork (leaf 57056031) (leaf 1267728283084220674327277469824)) (leaf 4424093))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 16476112489837125755)) (leaf 121509793849421)) (.fork (.fork (leaf 15940171481205268579) (leaf 132506252353737)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 114909770817673)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 990414902064898750246649167888)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 466060649233)) (leaf 4210999)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 4506065)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 476665144109)) (leaf 4424161)) (.fork (.fork (leaf 16480603444543774819) (leaf 136903762043093)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 54368727)) (leaf 639)) (.fork (.fork (leaf 464449839883) (leaf 7129)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 119311039013063)) (leaf 68725718556749)) (.fork (.fork (leaf 64328477483107) (leaf 113810124972175)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4571523) (leaf 1163730740281207899548793618518)) (leaf 111610833232003)) (.fork (leaf 48856629288) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4334095)) (leaf 437603017411)) (.fork (.fork (leaf 135805190037703) (leaf 4555237)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 42280214599)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 57432909)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 69825498701903)) (leaf 136905372803303)) (.fork (.fork (leaf 4522423) (leaf 130306155323589)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 476933612333) (leaf 688339999733990172990103502854)) (leaf 1188499817268446144018875940960)) (.fork (leaf 112711552868493) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 827006209981051255601953849358)) (leaf 434515632827)) (.fork (.fork (leaf 453979579121) (leaf 4538775)) (leaf 4301323))) (.fork (.fork (.fork (leaf 58384681) (leaf 95118293082253)) (leaf 120407194820635)) (.fork (.fork (leaf 437334549187) (leaf 1030033818471898054197563752480)) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 693292364427837482149534138376)) (leaf 128104447402121)) (.fork (.fork (leaf 134706081079523) (leaf 4440525)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1257824460501553204927940493436)) (leaf 137996964552795)) (.fork (leaf 101716973494325) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 24740957921293)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 442301211343) (leaf 4538849)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 137997233135739)) (leaf 70926620958785)) (.fork (.fork (leaf 58022805) (leaf 455321920243)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 140204578791547)) (leaf 99517413531813)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 48934106112023)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4456857) (leaf 1148880900271092483464258715728)) (leaf 141304224555201)) (.fork (leaf 122609976533143) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 55810695)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 136905775554777) (leaf 1242968575382764907675556167798)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 85214097530899)) (leaf 123705863954577)) (.fork (.fork (leaf 96210556149775) (leaf 106115288703129)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 96216999387271)) (leaf 464718308107)) (.fork (.fork (leaf 58384725) (leaf 66528037642313)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 443375084243)) (leaf 4571547)) (.fork (leaf 4555177) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 1010224359954776731096469012504)) (leaf 123709622493385)) (.fork (.fork (leaf 88521357598865) (leaf 130306155323469)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 648721082183211673325238550535)) (leaf 4587989)) (.fork (.fork (leaf 57613155) (leaf 132507057823917)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4538781)) (leaf 53778831)) (.fork (.fork (leaf 4473267) (leaf 812149115899509319876720754696)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 55941783) (leaf 109411541508227)) (leaf 66526426882133)) (.fork (leaf 101716972740661) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1168690358751333830316596068440)) (leaf 66526426767385)) (.fork (.fork (leaf 469013799703) (leaf 4563499)) (leaf 55433817))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 762606125262424593148619816980)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 123709622509721) (leaf 112705378295877)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 66524816023605)) (leaf 98416693764227)) (.fork (.fork (leaf 53330676293663) (leaf 4506057)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 55220799) (leaf 5218508)) (leaf 4596271)) (.fork (leaf 105015105871919) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 734096635537178628)) (leaf 70926889525345)) (.fork (.fork (leaf 138003407790235) (leaf 438945358537)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 123708011454623)) (leaf 40669405231)) (.fork (.fork (leaf 57105189) (leaf 464584073995)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1134023806189564056888371396682)) (leaf 4538839)) (.fork (.fork (leaf 123709622509781) (leaf 4522395)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 435992208065) (leaf 708149458509379421723259224078)) (leaf 47833655336967)) (.fork (.fork (leaf 16516663028424859803) (leaf 4489665)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 5014111)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 105014032031887)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 136904298930391)) (leaf 127008023060679)) (.fork (.fork (leaf 99509359501333) (leaf 4260113)) (leaf 43432789794823)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 48933972287513)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4530727) (leaf 56302275)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4407775) (leaf 4440477)) (leaf 85214231765019)) (.fork (leaf 4210975) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 41743278143)) (leaf 52883652708)) (.fork (.fork (leaf 4424109) (leaf 58384671)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 4555259)) (leaf 138001394393243)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 437468783299)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 50467438656)) (leaf 141304358985975)) (.fork (.fork (leaf 141304358985951) (leaf 4440501)) (leaf 5218911))) (.fork (.fork (.fork (leaf 54352341) (leaf 58384753)) (leaf 138004616012003)) (.fork (leaf 132506789388457) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1183547452611514839356069363806)) (leaf 55401045)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 105015105904783)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 132506789388489)) (leaf 136904298930377)) (.fork (.fork (leaf 128108608643271) (leaf 33538661785629)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4571553)) (leaf 114909770817677)) (.fork (.fork (leaf 95115071037453) (leaf 643)) (leaf 56859399))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 140204444672215)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4555201) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1119166712108022117865006071876)) (leaf 665)) (.fork (.fork (leaf 56122029) (leaf 4243741)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4276485) (leaf 56695539)) (leaf 4309253)) (.fork (.fork (leaf 45636067449) (leaf 130304812884013)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 137997233119339)) (leaf 96217938911367)) (.fork (.fork (leaf 42686259806) (leaf 1247920940039705221737177874552)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 881482221023039860632889884708)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 100617059360903) (leaf 4473257)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4260121)) (leaf 114912858284177)) (.fork (.fork (leaf 56548065) (leaf 16084304263614980227)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4456951)) (leaf 114912455172233)) (.fork (.fork (leaf 114908697059465) (leaf 1262776220732490710621275799678)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 119307817394313)) (leaf 4497955)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4211031)) (leaf 4522419))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 136904835670185)) (leaf 861672762837928402911926845468)) (.fork (leaf 55073325) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1064700371882249584611865968686)) (leaf 68727329169461)) (.fork (.fork (leaf 17043571204103) (leaf 625)) (leaf 4440493))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53385567)) (leaf 136905775440087)) (.fork (.fork (leaf 31339638497305) (leaf 99517815234611)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4407687)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 55528894341157) (leaf 141304358904033)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4588003)) (leaf 931005867666333555936184696888)) (.fork (leaf 1030033819615609698666218127392) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 472235418401)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 85221748859011)) (leaf 4407803))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1238016210762704572061983604852)) (leaf 4407743)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4243805)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53689057392)) (leaf 140204578857083)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 57629541)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4571585) (leaf 66528037642341)) (leaf 250)) (.fork (leaf 91818818592899) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 58384657)) (leaf 101715094462601)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 67626072694811)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 52828443) (leaf 4424137)) (leaf 35736342749201)) (.fork (.fork (leaf 4407767) (leaf 54843921)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 133606166782051)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4473321) (leaf 133606435217507)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 57285435) (leaf 88521223397525)) (leaf 629)) (.fork (.fork (leaf 56482521) (leaf 55089711)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 125906229502117)) (leaf 80814775779332)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62126769446957)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 53598585) (leaf 1188499817268455151218130681952)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 120406926319643) (leaf 127005338427527)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70926084087873)) (leaf 4407731)) (.fork (.fork (leaf 99515801968661) (leaf 141302345474265)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 66526963769429)) (leaf 653)) (.fork (leaf 4424129) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 53328528777233)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 53017886822) (leaf 43435608825863)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 135805324288227)) (leaf 443509318355)) (.fork (.fork (leaf 4473319) (leaf 1228113899115955198962762645616)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 134702322327605)) (leaf 54494462076)) (.fork (.fork (leaf 457201197817) (leaf 35736342732825)) (leaf 57727649128487))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 119311441764563)) (leaf 140200686117039)) (.fork (leaf 655) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 66528440148023)) (leaf 139103053652125)) (.fork (.fork (leaf 4473317) (leaf 136904835915945)) (leaf 54680061))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 43891023967)) (leaf 4440557)) (.fork (.fork (leaf 110511187435657) (leaf 926053502972490749277473914966)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 122610110881991)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 51132995575877) (leaf 53762445)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4489645)) (leaf 55056939)) (.fork (leaf 55204413) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 55417431)) (leaf 473846227747)) (.fork (.fork (leaf 35738356211743) (leaf 46574649350)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 132506252353741)) (leaf 123710025179351)) (.fork (.fork (leaf 124805644050563) (leaf 118207768879239)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 226)) (leaf 135805189939383)) (.fork (.fork (leaf 44535388905489) (leaf 138005018534011)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 451026428647)) (leaf 4456879)) (.fork (leaf 140204578824383) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 132506789404873)) (leaf 138004481663099)) (.fork (.fork (leaf 123709085573265) (leaf 53331750395921)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 56679153) (leaf 140204578824415)) (leaf 4530727)) (.fork (.fork (leaf 4588027) (leaf 458677773053)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 34638307647519)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 118211393151111)) (leaf 4538755))) (.fork (.fork (.fork (leaf 48453926946) (leaf 123710025179345)) (leaf 131407143362735)) (.fork (leaf 130) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 812149115899473287231209766920)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 4424177) (leaf 53328528744465)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1025081454921766890906921844766)) (leaf 4440573)) (.fork (.fork (leaf 88521223381137) (leaf 1129071441495734758279226654792)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 112706183602245)) (leaf 4505993)) (.fork (.fork (leaf 106113677861009) (leaf 128107668906183)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 40266702889)) (leaf 105015105904687)) (.fork (leaf 583) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 99513654517813)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 577)) (leaf 4506085))) (.fork (.fork (.fork (leaf 42145980485) (leaf 39058595863)) (leaf 4522491)) (.fork (.fork (leaf 141303956250817) (leaf 4292895)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 42951385169)) (leaf 134705812644067)) (.fork (.fork (leaf 53008689) (leaf 18144022454287)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4538769) (leaf 1084509830141125496230477217846)) (leaf 1153833264669796396540917596242)) (.fork (leaf 57039645) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4456929)) (leaf 16079778123998781467)) (.fork (.fork (leaf 112706183635021) (leaf 4489713)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 123709622395033)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 66526426865689) (leaf 47380054034)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407707)) (leaf 68726792233005)) (.fork (.fork (leaf 128107132035269) (leaf 1109271653573455062323789299776)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 51132727140421)) (leaf 87421443301511)) (.fork (.fork (leaf 138004481728715) (leaf 4407779)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 62127843418185)) (leaf 86322065793051)) (.fork (.fork (leaf 107211712913411) (leaf 21442020302851)) (leaf 53582199))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4522393)) (leaf 4407783)) (.fork (.fork (leaf 4432411) (leaf 1188490447982663666200514658400)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 26941189365801)) (leaf 123705863938193)) (.fork (.fork (leaf 140203907735727) (leaf 4366867)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 53926305) (leaf 4243717)) (leaf 55958169)) (.fork (leaf 56908557) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 84122371432583)) (leaf 635)) (.fork (.fork (leaf 69827243728991) (leaf 4440571)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 54139323) (leaf 1158785629216065251710269030484)) (leaf 45501833335)) (.fork (.fork (leaf 66527500738601) (leaf 66528305913909)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 116008879808643)) (leaf 127008023044231)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 121510330736797)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 841863304062557166928214507588)) (leaf 461765157637)) (.fork (leaf 458543538941) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 29140078338053)) (leaf 4522421)) (.fork (.fork (leaf 51407077454) (leaf 70927023808609)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4260137) (leaf 4260111)) (leaf 4325661)) (.fork (.fork (leaf 95117218521101) (leaf 53975463)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571565)) (leaf 132505178546321)) (.fork (.fork (leaf 117111747322053) (leaf 140202699514015)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 122) (leaf 57990033)) (leaf 42336097181701)) (.fork (leaf 4473315) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4440549)) (leaf 4555253)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 87421577420827)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 127008962797667)) (leaf 66526426865737)) (.fork (.fork (leaf 443643552467) (leaf 1158785629363652716749034913876)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1247918824308831417896466317432)) (leaf 4407759)) (.fork (.fork (leaf 444985893593) (leaf 58384737)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4325659) (leaf 133605898084451)) (leaf 469282267927)) (.fork (leaf 96218744217647) (leaf 16512158879041675419))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 66527500509225)) (leaf 72019286728707)) (.fork (.fork (leaf 7194383321030331514884) (leaf 461630923525)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4292893) (leaf 478275953455)) (leaf 4342049)) (.fork (.fork (leaf 136905641238745) (leaf 85218258296859)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 138001528610971)) (leaf 4587977)) (.fork (.fork (leaf 137997233119323) (leaf 135804250415303)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 56154801)) (leaf 4596271)) (.fork (leaf 4424105) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 26941055115281)) (leaf 4538783)) (.fork (.fork (leaf 53565813) (leaf 92919001325703)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53332555735117)) (leaf 58006419)) (.fork (.fork (leaf 123709890896077) (leaf 89619258433539)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 53328528793617)) (leaf 645)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4473303)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4374809) (leaf 55237185)) (leaf 4407799)) (.fork (leaf 99517816021045) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 51132995575837)) (leaf 122606352326811)) (.fork (.fork (leaf 53205321) (leaf 139104664461493)) (leaf 4325655))) (.fork (.fork (.fork (leaf 55450203) (leaf 57809787)) (leaf 4588001)) (.fork (.fork (leaf 57416523) (leaf 138003542139035)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 455858856691)) (leaf 124808194449539)) (.fork (.fork (leaf 139103322218653) (leaf 4588033)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 118209782145159)) (leaf 139105067163771)) (.fork (leaf 1223161534459014884902752075886) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 138004481400955)) (leaf 101716973658265)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 119311307448473)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4489629) (leaf 4489709)) (leaf 4522397)) (.fork (.fork (leaf 56187573) (leaf 137997098901595)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 54893079)) (leaf 139100905971885)) (.fork (.fork (leaf 461496689413) (leaf 55040553)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4407727) (leaf 47830836387863)) (leaf 110512261111943)) (.fork (.fork (leaf 132505178595533) (leaf 140204577906811)) (leaf 4555183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 96218744414351)) (leaf 54532587)) (.fork (.fork (leaf 130307497500845) (leaf 4292891)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 4506097) (leaf 931005867666333557035696324664)) (leaf 35737953542169)) (.fork (.fork (leaf 29138736029701) (leaf 105015105872015)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 62129722662957)) (leaf 99509627953173)) (.fork (.fork (leaf 48051224604) (leaf 443777786579)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 70926621089889)) (leaf 53942691)) (.fork (leaf 46734143692805) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 822053845287203942044074016780)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 118208171532423) (leaf 454113813233)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4522401) (leaf 4440541)) (leaf 70926621139049)) (.fork (.fork (leaf 55761537) (leaf 4571567)) (leaf 54172095)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4972590)) (leaf 4407703)) (.fork (.fork (leaf 647) (leaf 1064700371882249584611597336622)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 124807791796355)) (leaf 445254361817)) (.fork (leaf 53959077) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 139104933028021)) (leaf 35736342732817)) (.fork (.fork (leaf 42334217707533) (leaf 457335431929)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4489723) (leaf 441898509007)) (leaf 464315605771)) (.fork (.fork (leaf 121509793800269) (leaf 473711993635)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 118210990497927)) (leaf 58384717)) (.fork (.fork (leaf 99516339658901) (leaf 138005287166179)) (leaf 55024167))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4522453)) (leaf 4456953)) (.fork (leaf 593) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4555189)) (leaf 139105067245805)) (.fork (.fork (leaf 44535523156041) (leaf 123709085556937)) (leaf 56138415))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 141303956283609)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 4489725) (leaf 633)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4473299)) (leaf 58186665)) (.fork (.fork (leaf 100617059377319) (leaf 125908377215173)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 56367819) (leaf 4473337)) (leaf 123709622509769)) (.fork (leaf 85214097530891) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4473271)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 58384665) (leaf 127005338443943)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 119311441666247)) (leaf 53332555767885)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 871577492225609516479219892256)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 54155709)) (leaf 46732801122309)) (.fork (.fork (leaf 44) (leaf 119311441272983)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1143928535577249675704961974350)) (leaf 56892171)) (.fork (leaf 140204713140347) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56335047)) (leaf 80823433846787)) (.fork (.fork (leaf 57465681) (leaf 67627817787491)) (leaf 5218380))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4489647)) (leaf 69827243532351)) (.fork (.fork (leaf 53332555767837) (leaf 87421711769627)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 467671458581)) (leaf 29140078370853)) (.fork (.fork (leaf 575) (leaf 1208304440598833875863278780520)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 52642485)) (leaf 140204578889919)) (.fork (leaf 4522457) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4505987)) (leaf 141304358772929)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 34636696870927)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4473305)) (leaf 121510330736837)) (.fork (.fork (leaf 76425118900227) (leaf 86322065875085)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1138976170883411369896697168012)) (leaf 55253571)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 140203907735783)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 66524279136309)) (leaf 4555235)) (.fork (leaf 48934106505241) (leaf 102814874558491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a4499836d04ee2c1c0488c590ae936be0858509137e35fc5ca8a1b18a2314c2ba8b070e1a0db44144dad97322e746d5cb451afe286c6d4c8b5137d369e2cb88be9b4b325464e8d9a9b3b12f41d78127108a2d2433580eb151e26dc08085eb1362139464a8c9d02ca01b435488df1b39368e25e8c9f192e36726d0c3291ab20d826cfc9c50d22291445f8d949b3b2d9c01d86cd1b371ba45e182ce9b3311b42ba4d978316144438985971b2b108c67b822a9b271ba46c58c9b164615d413b80909b232a946c64d8f8e0e363642184909b17362c5e18bcb059e32445834d8b8dd2323c64c82cf178a2c1a6c4c4ab187221626c3c4ab1a8e21626c2cd851a9230ec2554d8598320ca26c1ca611b032d341ca4d7f8f46199a6bec7b30be535ee1cd85f29af3256c2f94d778b7e17ca6bac1b10be535ce35b85f29ae30a8c2f94d6f90a217ca6b6c4a30be535ae31b85f29ad3107c2f94d67808217ca6b2cb150be5358e3bd85f29ac3098c2f94d5f8be6203c0f34d5d8be6116c0f34d5b8be601e40f34d598be62a6c0f34d578be61bdc0f34d558be60b840f34d538be622740f34d518be613cc0f34d4f8be603dc0f34d4d8be626a40f34d4b8be617dc0f34d498be607b40f34d478be60f7c0f34d458be6131444d4d438be6034c44d4d418be62bbc44d4d3f8be61d3c44d4d3d8cba1bd269dc24f0de934e63fe86f49a6f111437a4d3580be1bd2699cb3d0de934c644d87990be534be44d83870be534b644d89450be534ae44d85a30be534a64fa889a9a4f08b444d4d258092226a691cb19113534863c0889a9a3f0d8c44d4d1d9256226a68dc5851135346637e889a9a2f0bb444d4d15914a226a689c4fb1135344607e889a9a1f1f8c44d4d0d91360f442784d0b9136265c2784d0991362a2c2784d0791361bac2784d0591360b442784d039136222c2784d01913613842784cff913603a42784cfd91362c242784cfb91361da42784cf991360d442784cf79136245c2784cf58be6080c07a4cf38be60fc407a4cf18be6006c07a4cef8be62ddc07a4ced913622841ed4ceb913613dc1ed4ce9913603ec1ed4ce7913626bc1ed4ce5958a1bd2671c0f50e5217ca670c0f5062217ca66fc0f511ae17ca66ec0f50a4617ca66dc41d0de9336637a803f05bd335e37a8b1305bd335637a877705bd334e37a835905bd334637a826105bd333e37a880d05bd333637a845905bd332e37a807705bd33261ed80b71135331e1ed8ad1113533161ed87331135330e1ed831b113533062ca80f4997f290c07a4cbd8d1e03d265dc47701e932e604a80f4996f1c4407a4cb587f203d2659cb7f01e932c63ec80f4995f0f1407a4cad931603d2655c4db01e932a607a80e11349329e07a8b011349329607a87611349328e07a834b1349328607a89111349327e07a856d1349327607a81591349326e07a8a171349326607a865f1349325e07a82511349325607a87ff1349324e07a84471349324607a80611349323e07a8b3f1349323607a88a707b5322e07a84fd07b5322607a80ff07b5321e07a89b507b532163e286f499070eb437a4c8192da1bd263fc3db0b9a03d263ec3db038a03d263dc3db14e603d263cc3db0d9603d263bc10907b531d64de83da98e718241ed4c71840a0f6a637c3f307b531b600e83da98d72de41ed4c698faa0f6a633c3c107b531964c083da98c70f6c0aa800098c30f6c508800098bf0f6c32a800098bb0f6c123800098b70f6c3fb800098b30f6c21f800098af0f6c02d800098ab0f6c59b800098a70f6c3c9800098a30f6c1bf8000989f14fc0f34c4d844e079a625c1e7171e17ca624c1e70fce17ca623c1e70bda17ca622c1e7152217ca621c1e705ae17ca620c1e7112617ca61fc1e709d217ca61ec1e7161e17ca61dc1e70ee217ca61cc1e7123a17ca61bc1e7126a13c261ac1e7031213c2619c1e7147e13c2618c48705bd30be05082de985b1c7c16f4c2b919e0b7a614c4f1023a079a613c4f113a2079a612c4f10c32079a611c5e509e1308637384f0983f0b342784c1d89e2057c44d4c1b89e2199444d4c1989e21e8444d4c1789e2210444d4c1583ce282c4d24c1383ce19444d24c1183ce09044d24c0f96c60b7a606c19305bd302e52582de98131a6416f4c0785020b7a602c83705bd300e24082de98032ad416f4bff8e320b7a5fec30905bd2fee46382de97f30b7c03d86f497ef0b7c17186f497eb0b7c2fc86f497e70b7c0f786f497e30b7c00386f497df12fc16f4bed8bb226925f5c1cf13492fa653f89a497cf1b744d24be5910226925f1c4d513492f8657d89a497bf11044d24bdd967226925edc79513492f661c089a497af269404f80f497ab269455c80f497a71c744d24bd1934a046c07a4bcf934a185c07a4bcd934a101407a4bcb934a00a407a4bc9934a2d5c07a4bc7934a0e7c07a4bc5934a257407a4bc3934a170c07a4bc1934a15c40004bbf934a28640004bbd934a198c0004bbb85be0d9c37a4bb982f20b7a5dbca3105bd2ed633f82de976709bc16f4bb1903a0b7a5d7c46505bd2eb6000870313492eae2cc8000975306340004ba7948e00025d2c69300012e8e00089e907b52e86000863107b52e7e000892107b52e760008a2507b52e6e000867107b52e66000845707b52e5e000807507b52e560008a9907b5) (ReplayFast.packedGroup 6 0x1d0c4364be19cce30a46138e8317c204343058be3008e1d9c17b859d1902363c2d68e9904b63b7e43682669b1f201c50e8af914fa270c1f1820b1c8e1b9276ec75d1db70f540084ed19112075c7338ea11da2228c76d8be1021a182c5f180470ece0bdc2ce8c8111da3a0c7508889191e381c70c8e0d1dba363c4a1837d017e2b944444edd8dca02fc0fa858107961f7c2b1834715f201fc25780c91386160c196820b127a18d471f8e851d5e27ea76dcea10e793b663728ed787d2156c0054ed597263b4e1ea8b829da3270470883229b83318462e8b07173e2f2c6d685751b8211b46c58a390f8e3b343c44ecf9d8e118c025881b136e17ac272816500da1aa421282e918ae31746308c631b6e076c13b83171b9e0ebc2958845169219ac0758a8f020226c464a8c9d1b8a0b3c4328dc10c8e2f2c5918b069b8b2f0c5e286e9160e1f1c6e24ecd95d6191a763cec5092a1e9c12c8b0b0dde07f454780eb0cd62d2442281270c0626c464a8c9d1942329476582cf1b4a2f1475a87c7160e14ac57581db0c8e31547634ecb824e0ebc6d588650b9e1f1c323852b0dd2076c5e58c551d932c1c763cdb71b632c8c13b4ec58c523b144ee81c71b613b166e781db04ee3b0e62a8c5b1b6d36866d08ec3113609342784ec39d8617cc2b481e69d8713c439081e69b43368476184f1061a079a761c5f3121a079a6d0c89b0cb213c26cbcd971b423614264823f1b2e3b0475b8ec29b4330646238da09d8708c4062896513ae20fc5a08913150a305c61d8c4706c2353425586b30a6e2dbc57984391b3e177c3b184490d4214843dd885d02820ba467e8d05084608ac52281109d83310462388591aaa0d826c2c7cd0a6e30646208dd9063a106c6c283290d66354475e4ebf89560ca46c0831d08353af675b88589b2f08c4062896513ae20fc5a08b030bbe305c6cb83c709ba112435085210f7621740a082e919fa34146d34ebb8a6e1acc2554eb9978a2f0c64f8ca3194e32a43748b071b6e26c413b8b230c8e2bac3e38127062e21140ed8b4918c619ac17480eb0c762a3c40d81009d6f2d343d74d819b0206b26c1cd8301713ad64b78db09b57033c6d54daf940636ba6c6c2931b193ace0578ac89d631cac1894eaf91b2149a756c12513b13aae31282189d53104c01b4ea796c21f02752c3ab12d53a8e2e581c09d4329c43634e9f855e218274ec4b701953a6e57187449d330cc447d4e978a9a051274ac42700993a4e58f87849d230da44964e8f8b1605ea746ca330d013a2e13888229d1311a40454e87820a26ea742c60504013a0e1f780169d032dd43e84e7f877625ea73eca7b0dad39ee15f88789b2317446c84e798392364273bca771b2139d63678d909ce70ae46c84e7190de3642737c7a30cf139b63d182649cd71e8c4094e698f46117a733cd91091e1bd2732cd9101561bd2672cce51b21398e3108d909cc308546c84e5f881e364272ec0331b21396e5ae8d909cb31ef46c84e578752364272ac9691b21394e2e48d909ca306fc6c84e4f85e63642726cd911156363a725cd910206363a724cd9103fe363a723cd9107da363a722cd910026363a721cd9116e2363a720cd910f9e363a71fcd91076e363a71ecd9112f2363a71dcd9110961bd271ccd91093a1bd271bc7a3010538d65508d909c671bfc6c84e3185de3642717c7a316c938b63d186449c571e8c2154e298f4615941ed4e278fe2363a712c4331b1d388e5938d8e9c431e2c6c74e1f86e2363a70ecd8f00720b7a607cc0f1b1d386e6c787c305bd38665728d8e9c2f1d1c6c74e158666363a709c8fd1b1d38462a78d8e9c1f27fc6c74e0d8c82363a705c4291b1d38266c887d31b1d381e6c883bd1b1d38164be8d8e9c07363c2ea8d909c03363c43d8d909bff36442678d8e9bfb363c1a18d909bf7363c5998d909bf3363c15982de9bef363c43382de97df2fbc6c74df59b1e0b2c6c84df389be363a6f8c0e51b1d37be5828d8e9bdb1d946c74deb869e363a6f4c9151b1d379e3d1820e9bcb2b8c3a280ee9bc736446c7872b099e1754189886b0f5537863a085c70c3e20fc14789d702e6259450784b100fd377e6ce814a9bbb10b40a584bd075e0c5c0ed4ddb9986331c66d4dd99b022d3415087af035a30ec6208d869baf3644498840f13321c940088dd587aa16926e0c3af18c2317462b8dbd10ca2c1c3238b9f1b5a1e246e085749ba728cc6c88ce50d022a1a6e8cb610b960cc43e08c29184a1e944a581c111f60cdc40a8bb904f5373e6d88dab0b9e25bc57580cf0c8e2c8c6c54da78846369c1154dc7938a34146e34dcd855e21846748ced1399372e4e28dc7948a08aa6e4cdab17a22f3c5e48dc9179e2f246de82cf191e324c6e386e89b932c1c6488c99059e1ba43e380ce9b8f36dc3e382771b8b2bac6e1c6471645370651c846c9b7f186c5fd83cc9b7b36ac1d780cf10ca1f1c32386e91646326c6ddc2771b6d36e653d86d705a536de5548db7172a2e5c50d8575012214226dbcd7f137e042c45a809114362e6c2ba4d939b6236ac6da85cf15d6191c4b780cf1b162c8c13b80911b2615d45e18c93059d364e3a585cf15d6191c067896f1b2536d66d58db112de173c0678bc7179a36ce1678c8f0dd136c63a58dab846e36be4998277155236b46d78b97173636aa6d7cdaf05f6)) (q (ReplayFast.packedGroup 6 0x32147188bcd179633ac6738e671852309c6128ee1190a38c47338f1f1dca34f46758ce71852309c28782c3098223fc79080471e4a0e3c7944ee584161d4460488a29dc31d9c19d820b0a1e0b0c26088ff1d320d542bc87a9008e01fc13382f514ea3b8413482570b022edc2f385930abe05cc0ca8ee49def3bdc26082c30a1e082c3a8833b114630243b34f1d907e3b3c3a085c70c3e0a3c2778f1117e63c7441f89d71d9e1d041d388151c6233b46738e670b8e187c147812112ca12c46148c251cfa320419d820b1386043c57c84d3171218e4789868d04f60bac78d4f1d9e3a1d9a7b5cbcd17961bcc44c84ef04be202c22a8c29184a22247b5888919da339c7338ed11bea37b40b9808d1cf215f431c84d3021e0344776820b19d6339c7418eef01aa3bcc4514eef8ece08cc7778d8d17fe22ba768c88903ae318462b8ed117c227047088ad897c3075c6768ce711462f847848cad196221c40238ee315b21cf403f8e071c32385408a80bf079a05cc738869713a63b9c3be4f0997c2075c7338ad90e7a381c70c8e0d1c2a02fc0fa83cd1ce21a5c3728b8309a6267c16c80f10632274c2c083ff00fd3dae12b8f6b1d46023423581731e1220527b5c25f101601cc7b58e9d1c6a33b46738e790afa18e4269831f01a2043c7338c3b1dda082c77d8e191c2202fc451869701aa27b43b38d351df13bee7418ceb19ce3bec06a8ef311453bee6f5876717fe2b644578be51dde36327b5c17317e637dc7768deb1ed637ac6fb8de7001a3bec31f80d51b1a228c5fe88ae9ed71d9c5ff8de7115e00347824f6984ce3d847a6804704b6051c3768f0f11c13d9e69e8e671d9e1d042e3861f051e20fc4eb8965096230ec6148c2512620dac1e6807f0932164c6018c071512228c79788f302e61f7c0c88e790e122be47b2c53b13d93d8e6758ce9113213bc3378ecf0e82171c0908f6319062bd47b08bb9181e2f546768ce71cce1cb478c89991e862e241248af9044a3d127b1cf551e993d8611e855d11123d7e7ac80469e331cb46418bb9178e2f146758ce71cce275c4b28ecf096230a46128f41008e2bd47ac888912620dac1e6807f0932164c6018c070bce3cbc479825707c61dbc78c8f5d94fa07ea7a0cc8306aa3d047adcf0115193d666f48bb9181e2f5457a809304913d565dc8bc7178a33b467384ef04be275c4b28ecf096227f46c688af17f60f344988787111201fc6f48f571d462f7457a8877008e05cc2ae8f4f1cf222247aa8b17044a2be440385ad0b3a2ff44514f579852309441784f904f53d5675087f5026e386405f4f53930e13e403f87f904963aa47508563087a167c48380bf02e616044448e191c460e446f881eb0ef223b27a8c1731cf22c5c75087f5048a02fc4448e19026d3d3e44c84ef13ae259476784b11852309474c80ed0d1a3c5c03f85e704ad3d363968bb9181e2f546148c2515ea09ec74c862d0d5a099c47986e10a5a125c1a387e50dda3a0c11e82491e9737a44444f49990615741aa8f411e020b4a79fcc83181e2f547338ecf0e82171c30f828f107e04846148c271e8e2be45c487df197e09246f48889047a26646dc8acd1d323cfa65fce8304f2024c4cc88a3111232fc72d89909e8f320c6078bd51cce08947a28f4304913d166fa8df102e639e4384857c9e871cb474182790126266444481fb1e063cba7a0cc831a7a14141aa88fe9e7f0adc1334f3d99063a8c57a80470aba0d541698f0111fd2fc66f78bff115e36344fe8bf11772303c5ea866f00e6048c12488bb1bcd3b7e73e8c29184e16a4741882b008e141448d838d1d4a051c76f4f3b9d3204ac59586e104cd3ce676a85f09e6f0f545c94f358c7e20546c68d3d115e2ffc31f8d8d115e1d9c3968bfd1802228c47981510ede3cce6418ceb19ce2a347808a049e6323a45764f2f9146396c796c1a113213cae60088f29e47399c237882b11461b942ce80469de33c8c7784f2984ce1524793c2f510d93c9660688f29e4739c405f4f21923630344794f1f9c62399c74c8a5b0536069c023807f11e62bc44838a490416270c57c88070b593c764fe8d8d17fe22ba78dc1731cf215f278bcecf0e82171c09089d712ca12c46148c2701da096c78b4f199d9e1d042e3812113ae25942588c29184e0b4c546836b01623c5e03f82671e2b28ac15b4f139d320b4c546836b016201fc10f82669e2333ac6748ea305ee02342358cb1196a011c0b98bf313ae3b3c3a083a7102a171c0908965096230a4612882f04f62a2474c8a5b0c5a1ab403f876704ce23cc1b580b10dc236e42968f0f8fca3c3620084969e1730a46128f09801a2edc4174f07932216ec66d4f058c7e363276cc59d1db13c0e53e83e29dff33ac6738d3d0af23bfc47f4f0195da23a45c44eff856a36e477ec5d70c013bee73e8e67079e003403f863f102a3bdc2bc8d8d1a7a2bb42608869115e2be41618a7d1712143c29c8a8d04160e5c7258cda9df330344794ef799d6339c40a8ef59a7a08e2779cbfd181622bc4798d8d1a6a27f43b788fe9de3399c75988cb13da34d44794eef99d6339c31f89fd176634f42d48e9911fd3bb66428c8113fa1d9c5ff8eeb915e3632774c8e904493b9e078822511d217ba772cced19ce399c0b98e35011a1df4105863907aa043a771cab10e793b866148c271d2e) (ReplayFast.packedGroup 6 0x2e241a38af9110e270c78f8ed111123c4c78d4f5f83be2a3441380d5039622247af82ce9e871d9c6c98509021626fc6bf8b95143638ec4518bfd1806302c45783cd11e6363446e82750d620e8c7704ef39a9e26c441f89d712ca03147638ec51b4230747b582771eaa0ba431d881b04da040454780eb0cd62d2442282970a56364c6da810b0a1226fc6bf8b951de6353c4d8883f13ae259406282771eaa0ba431d881b02022a3c075866b169221142958d93021626fc6bf85cf15d636bc6d58db51d8a0a5c763826d09de01cc76787410b8e187c14781210962368460e8f431a9e26c413b8f5505d218ec40d8101151e03ac3358b49108a14ac75a8ec5052e2f0c3748bc704ee19bc6a789b11cce3b1c6d08c1d193636dc2ba8c5518ae1c3468782e90d122e1c31d8347103609b43f283cb02022a3c075866b1692211429585cf15d636bc79d88af17fe2fec5fe8767079a228c7b081a11cb2264279dcd8d13fa3cec6028c0d18120f3447988a30322068472c85e29e772d146f78df7177219bc03987670a523d8464189990d0e3d8a7a1c2cf192636dc2ba8c550e1a343c3448b87068e1f9430683d7079608ec7a185cf1b560b3c6c9810b137e35fc75a8c8f0dd2173c5758daf04be202c73e8bb71cce30146068c09079a23cc4518e390d6234d40c88e591e762684372858f146e3a0c438807f111216a40238ab11bd62f9439e4f438ece32047a188891e3203544518bfd1806302c45783cd11e6363446e82751e9227f2779ca1b0c7e314462a8d8d0aea343c457870d170e1a241a383d717f62ffc5fe83cd0ece228c71c82751cb23d32777ce8d1cce30045fd83cd11e639640c886e49ddb054406a8d9a9e57320c6298c5103f6075478f8a8d0ede3caa768ce671a9e3cbc3748cab17863d0a78dcdf71bd6379a789ce3b1d1e179c040807f005a258c1e68c0711e53c965db8df70d0e209c03f88890bce37ac6f34ee59906314c62881fb03aa3c7c54689991d320d542bc876f04ea209c023807f11e60f344448ab10952179c55e4f1f82a203546554ee193fa078c77bcc830ede3c761ee8f5d03bd3d4679b8a069dff376c319813115f20b0c3ef87371dfd3d4e2ce81a11206374c1c68f1187c6058450e4f4f938623a43ef4eff8a0a34f47338e8d0b3a21c43728e4913d932fe6c68bff115d3cfe718833b1e812ef672f89a09e8f33146618e071c2617c410880be9b5b2ff44514cc18aba1cb47338d47151a1f945c483e9068e2be4161818f041218cc3348ddb1ad6359469a838d198e33146138c1d1982051c1fb86949e2f3b3c3a085c702423a6412d8f1715c2099a6cccb9f1b3236b26c5c3af0f1210b43238aeb10ca1f1c6c54f2d9d1a05447964f3d915e353c4d88965018a318c174863b1036040454780eb0cd62d2442281271d8a0a5c763826d18be316c7338ecf09622fcc5fe8c0117f6228c47983cd1a6a064472c8f3d1e8e0ebc6628cc318be316c62a83cb0fbe2e0c1a38af909a6221c3198b931bb617c44d08c810c36084449882cf195601fc05f886517ae36bc6de8889160e386423e8bbd177e23b27a3c6e502a2035476582ce9e7b3b1c4b280c518c60ba431d826d1146396440d8d9d18aa316c6db8277198a330c62f8ecf0e820e9c2588bc51b8a2c1c0a88b230dca15543ef8b8315f2134c3198b931bb617c44d08c830c360844498881500fe02fc4448f571c3211f46f48bdd026d3d3635889a09e931dbc0ef4f199bd632045db8df71d9e1d042e3861f051e20fc4eb896509623c647a08e3502e600346f34f19976e30a461288dd151a266474c85531e6a1a327a1cc811cce38c419d8f4104163a8c0468f0b02e53d164fe8d8c9e83399c642846b04153d5662b8c5d1b6d3d8e6f38f358bce01fa7b5c67d1a9e26c445485eb09ca059403686a9062e0ebc25e814b09de19bc41f8ecf0e82275c1d38965018a373c295884514b22d2433580eb151e266c080881b145e18ec1748c5718ba31846738ceb19da36dc6e0842d1646060c323855515d621943e38f6b1b8a3cd47b18bb9178e2f146758ce91132202c733883f1d9e1d042e3812117fe30146068c09115e0f3447988a31b1a34d40c881a11cb2178c4fe83cb00160f8c1a382c314fa125c0a78a1d1e763d5476f8e7b13f2099c1c786e10a593d5612b8bf11dbd3d8e3b38f631cf63d546078bb91ec22f547338ecf0e82171c30f828f19063d040238af51eb222247b3899917122be41128f451e8609227aac9fd1b1a0d744574f63907e275c7678741074e3cd43b3866f1ec233ac673889909de171c30f828f1ec6011c7aa8f191e913d5641f8ecf0e82171c30f828f1eaa2ee45e38bc519da33ac6748ce707b20b7444c84ef0cde097c76787410b8e187c147883f0242275c4b284b1185230947a68bb9181e2f545e38bc519da33ac6738e671d9e1d042e3861f051e20fc09089d712ca12c469e8c831e7a3d240238f471e7e2be45c487df197e09246f88def1bd205cc12b88890e1208f477f899900fe2b3451582669e9b1cb47a680470aba3d3c3768b8900222be426982250eba3c447a9882f1d462f745ef88771ea13c465dc8c29184a1a3413d82eb1d462f745ef8f509ed722642778e671d9e1d042e3861f051e20fc09089d7074e259425882cf191e1ba47b58e311e223c746428ef71a7a))) (q (q (ReplayFast.packedGroup 6 0x353c4d8883f13ae25940628d0505d218ec40d8101151e03ac3358b49108a14ac6c98509021626fc6bf8b95143637dc2e78aeb1b5e36ac75a8ec5052e3b1c13684ef01e619bc12f80731d9e1d042e3861f051e12c46148c25115e363431f89fd176e34f47728f231a0e076c6a789b1107e275c4b280c51a0a0ba431d881b02022a3c075866b169221142958d93021626fc6bf8bb70a122e5450d8df71d8a0a5c0398ecf096237ac79e8de700fe3a3c1928c05181a0f3447981bb02d2163c6608a7d1ea53c8e4448f2317be2edc6fb81811e8239e40b9800d1be6379a7a0cbb71bee330453e81351dfe05cc0068df31bcd2f7e03f829b0bce164c6f38df517be0b3c6028c0d0ea23d041e688f31386064415484d915f2193421a4ee5976e2d2c7468c5318a237dc5ca8d4f0ece3bb446e8f2519063b944cc8a7d0fca2e2400883dd07c60d1c57c84d31166221c4e1875d1da222246f58f3d00fe0c942bc85071cfe3d1c70a8de711da3a3c750824a9dc3228c604876717fa300c60588af079a23cc6c68b4b11ba38e413a82a91dc13c8e751846b0a0a0b3c0238c0f1bde20ac1244eff9d3a0b9c5078e3302e13d4e06f87f899830f746028f47879a38e472c81bb05b53cf66f58bb71bee179c6f34ef3934613bc079866f00e6353c4d88ecf0e82171c30f80a900c62d04147883f13ae259425880c51d8e3b1477988991016353c4d88b41107e3b3c3a085c70242275c4b280c51d8e3b1462a8c5b18be318c6628cc71b6e0ba413b863b103609b46ce810102962a3c075866b1692211414b8127075e362c51c8d99160e2c8c323855510ca3cf47a3863f13fa2ecc6608c5518b636dc13b8c5f160e2c8c32383af10ca3a6452d812b008e099c2828f5314b6011c69e8e671876321477f8c0911453d4e1678dc5028e3d4c60488a2998330244518cc11a7a321473e8cc5198631547338c05181a376c1e688f30c6639640c88af915d21fac3ef89a10be21b9430d87511c5933061678dc519822ecc741870f105622240238e5b0b3a30340918f2311e63c4476f4cc19cfa399c5ff8c05181a0f3447981a11cb206442f183cb068e063c13f8e7b0b513d1e6c68bff115d3cf662a8c5b1b6e2d0441f89d712ca031463182e90c76206c6ce814b1a9e26c40808a8f01d619ac5a48845024e362c0c187671e7a2d0441f8a97113213bc588866f1d9e1d042e3861f051e18fc4fe8f4713fa320c69e8d4f13622d0441f89d712ca031463182e90c76206c0808a8f01d619ac5a48845024e0ebc62a8c5b1b6e09dc62f8d9d0296362c51c8d99160e2c8c32388651d8e09b47338c3b1d4e14141aa8cc11bb6371409882cf0586131c28787371e8239344f6859d1492228c60588f29e8f3d1c0238c831a7a353c4d889d712ca031463182e90c76206c0808a8f01d619ac5a48845024e315462d8db704ee317c6ce814b1b1628e46cc8b071646191c57587c7075e21942aa8ec5052e3b1c1368cc519862a5c16e825f1cce30ec6ed863302622be416187eb0a1e1cdc79f866f1eb22fec44483cd12622ef279fc2cf191e1ba479f88891b5a04342358d3d1cce39346fa8e3513da05cc759855f022a10443df8be716fa0c8c7008b909b5b3d0406a8dac9e8f011c6418d3d1a9e26c441f89d712ca031463182e90c76206c0808a8f01d619ac5a48845024e0ebc62a8c5b1b6e09dc62f8d9d0296362c51c8d99160e2c8c32388650aaa3b1414b8ec704da399c6ed863315f22e247a38c8f0e5a0b3c5dc8f6115ea3d644cc8f6711113d1e69e8e6719063b146a789b1107e275c4b280c518c60ba431d881b02022a3c0758ddb02620b0c39b850f04460d1c0c788870cd62d24422812718aa316c6db827718be36740a58d8b147236645838b230c8e2bac3e38555052e3b1c1368ecf0e82171c30f828f024230ec6e286e9195611ac7a38cc7198a30a46138e8b17da2fa413f80b104ce18b44364f479e8e03541058e4d1c6a38c44f6817311123acc0c8855f022a043447986ad0f7d3d1e2358d3d1cce320c6ed813105861cdc3198af90fd6228c70d82fd1e8e14747784f47900a300c60583cd1e8e23ca79ecd8d168220fc4eb84ef04be3cf2779c1db1ed63bcc67e82e90c76206c1368101151e03ac3358b49108a0a5c29585cf1b6a364c75a8aeb1b56042c2848daf137e35fc5ca8a1b18a215d438686891e863d7c7898d930a12042c4df8d7f172a286c2e78dab1a7238ec5f88e99180a30341e688f30d6239640c883a306e63d442f84bf198762fc47418e8d1c76399c6028c0d079a23cc3588e5903220e8c79c86e497e32ebc73e8e771a7238ec4058e670b522ffc6028c0d115e0f344798d8d0d6239640c883a30c7e17c45f887eb059e2be42358f649e2727f46c68bff115d3d7e60488a29e871d9c7a18f5f03b6353c4d88965018a33f4174863b1036040454780eb0cd62d24422852b1d6a173c6d58eed1b26142408589bf1afe2e5450d8aeb1b5e3b1414b8e771a723b3c3a083a7096230a46128c171dde1f7c00583e315f20b0c53e881707d223747958815176e3c943768e991e261a327afc8af1e8a320c7468c5318a239dc69c8d4f182e22bc6c688dd0c7e2edc7728a7d07c628b456a8f5f1cee34e471d8e671876309c6128c171d3211c43b7868b010223cc4f68ea91d660bfa7afcf5f0fca) (ReplayFast.packedGroup 6 0x2164808c957093d403e2ac8cd902993dee3018f7a9ef307847bc4fbb9f76007a762c2971d893ee67dc87129b0b36142cb4d979b0a365a806cf5105b5402e118867d1b4a2e646d785551da2206c31d82e918c22f9c7aa4ff19fe2279a804caf316de0ca276cc2310cfa13fc1e9888f1232113c2d78ed91f4a0c5c40d86470c760ba47aa8db11b813fde7fb8b3aa00f0ba4802c63b1035400e69f8d4306bd40061ea86389fff397c53c872513423ff64a38ffb8ab6000a7fccf7b18b631546db827718be07f43018a8f136203ac64e866b1b8a2d2442281269fef135c7b68a949feb2dbc5794da79b0a33fc6838da69fe725942584ff190b2255c4264fef81be3fb60b083dc9fd73c344854fe98e4a32dc0534fe79c663644053835f16363f9674d8f989db33b144db85eb09ca3b627f1c5030d4608d27f0c3d50eb9361e29b849f0d66255c6c34fdf965a09f41154ef99c763be27eec3d5156d38be63c8e2e9fb721cc4794fd9861e23dc01886c29faf0c5c3e34fd582e601fc2d382ab0a421eea7e9c8e9100d3f467c685e29f5f1eec7d74f2b9d8a26dc2f584e502ca01b47688daf1e5622227e7c2c315f93ae66e28dba9f13328c6538f891d723f3662a81da9e8f3d1c5474fcb9cce27b27e4c8e90c993cae5de8f2b07992ef671c8bbc9f8f27342268fc588020c2a7e1c31702ca01b43544fc182ca01b452c4fbf9d3e04ca7decb0316813eee1818fb99b0a062a7dbc5551111369627f83d3111e246422781a3159e2d9c6d24fab818a25947d589d69f6b1eec42e4da5897a1b341d7803b062e36947d1cfa30d513ece2248fb18d4214826e5cdcb131a011a7d7c2ab00fd360e20d8d83017d3eb653e89009f571a8452b852102e61eec7d382ab05ce01fa7d4c5d70f353e9e58b8e4d0ef93e9657585cf0a5613fc1e9888f1232113c2d78317075e1f1c52c88651b4a3e8e03689b102ca22a42f584e49f4313940b2806c9f3f10040c74f9d9d8a26dc6c985eb0d6213941e68ed982ca0a5c0368ed89f37399c67282429f3332346768cf31a8607c27cbc11115093e565e18c9f19521ba44d88eb5020214ac7c9ca8f1f232114075866b16913e3e45f85de9b0b08fc6c284c89f1b063c7c5c40107953e265e18c9f19521ba47b989b09df3020459d8ef9102d3e1e21c8d8510e53e1667e8cff05d2076c31d881b1b253e0e69683f69f0304447bfc43914893df604283eb1ef71bbc7bccb0b04b21e9c24a8ec49eef2d1450d4f759b4230641944f739d6a14ac4228b490cd603ac5478101103608c431d867d09fe22a41e985eb111e139448c8165089e01b40d186a9159e0c5c01d87c7097a2bac0a586471b1628e46cc8b07164609dc7aa82e89ee305cc03f8a5709623dbe4eb89649edb175c0f44ef991d20d22780cc8319ea33bc7804efb9816300c4798ee507993b9e1ea8a069e33156c0a74ef797fa302c60188af11e60f346c682a91c7227f477b8f189e93320c7a44ee39e621932780c76f0c963c040ef4f0998022fec47982a907992f8671c81e29e33078c1e64f3b9a9e355c25588591d6e1aca78dc81f02c204d278fccdf05223b264d881f51152266a6c9cf6717322e547688647143614246c9852b108a2d2433580eb151e04044d88ca1194a3b227b2cc4908b93ce65fa82fe97e338ec67f8cfd07961f7c1a38af9121218cc7148c7918fa336a6decdab1b7a1f1c5838c990dd13c4e31f8b7d13f93d7e2f88c6905b53d0e1e686b10be13bc66728da1183a0f5c5c9834709a619cc5c18d610b5626427b3ced10c8e36740a589b70bd613940b2806d0d520c5c6c58a39168a35fc4df810b1b2614ac4228b490cd603ac5478101136232846528d991d912f9e6d88b069b5b320c5db8c29184a3a6434583550af2011c03f85e70b26157c57a8173059e38d41054f3f990626640ef82bb0af23b8276fce5917f60f32768c9b70bd613940b2806d0d520c5c1d78aeb10ca173c3e3852b1b4a3d0642289b1169204043358a8f01d53c1e7468ce517120fa457c82c30c66002c7834bdf972e2e544db85eb09ca059403686a9062e2f7c5cc8b97075e325464e8ca1194a2c1c2ba870d19821a225efc9b102022a3c075866b169221142958d931b9e14243448a1b0e1a3d4e628857499832c8c6e28f238c8e21941674eef8b9e3ad46d58da49e570a5c76cca59169214ac33585cf1d6a03ac6d58a8f1b4a3d1e08089b09dcb237413a86b1190638ec1d1876f1e3a078a770c8891e7a01fa76dcedb172536d676787410b8e187c0548063168220fc4eb8965018a3b1c7628c191b420ca46ec8c4118763614264823f1b2e2bcc4398b6f0a6e1cd424f86b30956351c6a788591362255c7798d051a0e0ba40ed863b1ed6206c1368101151e03ac3358b49108a0a5c2958db51b26042c28489bf1afe2e5450d8c510aea1c343448ee11a0e076c6a789b1107e275c4b280c51a0a0ba431d881b02022a3c075866b169221142958d930a12042c4df8d7f172a286c2e78aeb1b5e36ac75a8ec5052e13bc0398ecf09623b947a38e8d1cce20fc4eb8ecf0e820e9c4b284b11852309476c8d4f17fe1d9c77688dd1e5629f41f18eee9db320545db85e71e7a2ffc34688890ece3a6424c8e5b1dda237479286ed1db2011a7a3c07f17fe1d9c77686871dde2e0c2698b9317f63d1a772cd0703b6)) (q (ReplayFast.packedGroup 6 0x3d74376509980fe4264787863f1b1a22bc7978ea317ba426a797cbf30c7e36344578c0f1d9e1d042e3812104923a0c5ff8767190641fc3968a8d17122be48488e830c7e36344578e7d1e2e1cb47998d37180223ca858d0b11be2303c7978df119d6339c7518bdd10ee18fc6c688af20da18fc6c6909b115d41b603f908917fe1d9a797cf2f20f641b46f88ceb1e223a0c6e8907f115e3634787863e9ba333ac787863f1dd639f43968f331a6e30044794f11981e2fcc124506d8ece2ec41248e8310561c3c23780471112228c2a88e5f08fe41b47888dd09e5f303c03f8f2f181e2ec41248e8310561c3c23780471112228c2a88a1f1cb611fc829906c9e5f1d9c2bc8c831e5e3a0c8388787079a417c5fd90349e5f09245dc863f1b1a422445750b1902a426443b8bb920be01fc13d8249079a3a647b48e83008e15447f590870ecd374e12b8bb51ba642c47ad8d8d0c7e2ed46f78df7001a379a858c81510ee3c2a6e9c1731ba62ed46fb8def1eb6363431f90b11176379a858cc0f176a3d6c6c6863f20be0f346f7824921622ed47ad8d8d0c7e30a46128c831e5e3a642bc8f350b253cbe73e8e830a061cb48428a8d04f2024c1f488a311120b0c672800b1e5d42c63b3870f08de30344158889114623cc0238e5f1a6e246c8304dd393fa20546c6905f115e0f345ff8c0117fa019c3b388f311463d8404e82c71ba6002c1f182c314fa053c50e90b11d462bd4023855111220e32858cf5704f601fc74c861b0f1942be743893106764272856c8ed0df204da855c00d02e542a673e88a31dda39645468ed7205d429e73e8c8504ce429c73e8e8d1dda3964817800b05860fa40588a8ca14f228c60588f30162262469b852d092e0d1c3f2874d151a32c447f4f279852309c74b8f26a14b30a461383550f52011c7938266a1473ab469b82c7013a2caa850cead1a6e0b1c5598b2aa13f03545fe88a2a13b38e44d08edb1b713e2e2d58e8d0d5a2784023826708fe2804058898902522a1c7c584969e2b01fc10f8f149eb722bc5fd8bff18022ff41e6876711e6228c69b876f1cb24182838d0711dba36e284dd09b0c7e36344578e7d190641f483f872d1eb6053284dcbff0ecd3e067c088f29e1f37c46078c29184a21dc5dc8a890492164c7418e990536211c24c821f0ece23cc0238267190615444428acd02523c3c5465099902a21dc5dc8f569ed327f4277866f1eb232fc31688890ece0dac3968f68a12f3a8448385630b3e222405f85811c321f7447650959906424e1f18f5d1b7142466758ce715da24bc342900ea11f42347038e151c3238441e680bf114638e43c389d31dda3bc416d508d9d0204da844d08917f60f32845c63f1b1a22bc5ff8766a11339f43c3857919061cb474990711dba077a843c7870e5a41c476e86ec9fd73a647498ceb19d2339c0d3812b11e6099c30d82c70d4e04a47f586569fa73a746768ce71f4e2d1c7e98224a10b22bc6c689fd19061cb40338ceb19ce011c1aa85510c0e2a343f28b8907d20d1c57c82c3031e2bb433488ff071a33446b78098a1073a1c71c88891262397c71989991bae0044750819509a616045c9858305b63aa40514f45915e3d12840ce7d181a302447988a31a6e3964830891b071e011c133882b13f216a283fcc29184e3a643d4826715c23c5283ec55d047a0544023888911462ac47088136a0f70f3482f863f1b1a2fec4574f819a6e418282fcbfb115e30146018c071b1a019c3b388a311e627f47b08d37013a0b1c3b7905f1ba53cee76787410b8e187c054879d183236841948c47188230ec6548f3b06c214dc1a68b6f150a2bcc7c04d95982e365283cca2f114541de1508734a0eb06ec4aa8a94a05f3394372815d132141ce8398a95205e01746948d0ea0e706ec687907199ce33a4125506f868e2e1c687506d99ca11fc4a481d8a0d739fc47a506983462b3a833ce8d19ca264420c85e2a0cb0f544cf4ee79dce267a831c40106e9408e0d09030a03f29e47468ce51662407c81150619d1a33942d5809d058e178c82fcb2b20bb3c64005505b8a563ad43744f1b9e36393a82ccdd51705415e01686fb167540867468ce50b3a141481050559932326c0d0903107962e0c1a384d312122e4c71486b1177940560dd90149f8313947e083cca0a73c444a5505191521eec33e885d0281413e20080c8a09b38cc5078724a097106c150831ca093283c7d54da7982e369a823ce251721411667288f3013a34dc1638cdb030e2caa820cc5118ba4102821cc5318c241068038d929feb14dc7fa84389b1314dc24f86b312ae362281fca09120e2b0281ec83f024140ee1188a2f04da364c31d8c5705d1367e6cf85dea07327142ef50379e7614da81ac63f1dd540c66729030a06734b46988694a0633a343278990a05f339c67487f89f0b0f3471c8f8507463d0c7a88054a01b01bc8064ef98df63be2816ce9d172140ae5b780d6a053175c0f9500d9c721b8430d900d00a9371e6e385dea04f3abc42450258d4223541335023966229e42d650218b5a407e78886e4a03b26c445485ea9b0302fc2558d810e693dd621c8af316de3dd280dc06b08322d1a77cce730f723be280cc81f1c9d405e35085210f760aac03f80c516b620544b289d714ae3eac0b9863905ce134c068900ea02b0c9402e50138a6e) (ReplayFast.packedGroup 6 0x1f7c5c18edf15f2134c3198b9319b617c44d08d370c3624c47708814a15722bc6c6863f13fa42ac19d80d51112228c79e8c0b180601fc47983cd0af20b1c69b861b1bb601547e48632a15722bc6c689fd0c7e2fcc6408cc7198a42ac8428af90b3619347a788f3058e1dbc69b9088a10b331c6618e6517aa270c3198cdb1a6e014c479820b1816391c81788a2a11320cc6b98b2a9e9f302c60388a3205e39641e650ab990237dc6638cc31cca2f543ef8af9138618cc66d8053041637d471a90ab1bcd3fd660c8da10652311c61d8d85117e177c4898b03150a0d8476081111a9a3adc52284ab0d663fd26decdab0b9e049c2958d8b03b628e462a8c5b18be36647658bd71b7942a6033872d04fd3b8e5fe88a31dbe40ba853c5291cfa18fc4fe8f611e4a320c4cc4fd19cb202741638fd110653cce73e8cc519861bb4794cedb13413c864988bbca16313ac7248a929ba739f44578d8d00ce1cb431f827f1ec21e3c7ae8a8c9ed72a240b94f89983236841948c41187635346aa84ab10b23adc359853716de2bcc21c8a4502222a144898b41107e275c4b280c51f1137066cb867d1e7626c445485eb09ca059403686a918c2318c7aa81db04ee0c5c1d78dc11646191c4328f6b192e327c6e282ce9ed7318c0ed8d970cfa3cec4d888a90bd613940b2806d0d520c5c7aa82771b822c8c3238aeb0f8e0ebc4328da50aaa31740a58d8b147236640c18dcf0a56296462b8d93145e3b3c3a085c70c3e02a43ce8c191b420ca46ec8c471882361445f85df06c22c0c1a68b4100c62a144c6883f051e04444eb8121148a259421c8f8709622bcc6da8b6f0b723adc39a84ef11323dac42c8dd3191e1ba48588f211cca3d6c6c6863f1e52323c3748bcd1cca33ac6748ce7185230947998c851d32429c4f0821f0c5a23cc03f80471a6e2acc30d88b111fe3b8c1b94f339e6642a43b787a911e6099c60587431146095c7768e591b5a3d3c81750a99cf62fcc6428c8f0dd22f346758ce919ce429c3a180c704ae42a460588f31a6e42241638e7d0e9a2bb41a38af9031e2e2432681df165601546b984ed155d422647f8ea3154e42ac2c94f33990a323c3748e6517aa30a461390a5214e3a5c4368f271d4a011c26388b11e66302c4798d3721423b8c47f4f33914611fc6c7838c9e530f346018c07114623cc77685ab0ede428c04e905d150d3c8644c8c29184e1d9c6028c0d18120f3447988a31cb23e0474c8f21071e3ca402350b1913213bc4fe8d8d115e42c44fe8d8d115e3b3c3a089d7074e205464786e91cca2f54640909f1e663a8c5fd8c0117fa0f3447988a31cb2027416385ab1322363c3ef8b8300162be426982c3138625fc1f4814f041638d471881730abe011c448838d1b7216b43c6851b0f0e3a8410884d09e673b3c3a089d7074e20544b284b10b8e04846148c251e663a645f9827a9e6727f46c688af1e6627f46c688af179a42244fe8d8d0b563a3473e88af1852309c756809d058e2a1c00582c307d2053c6dc8a8d0f1a39ec0588267210a2edc12b8dbf1e2942164fe8d8d115e3d5c03f878717f60f32844cc0111e53cce5fe88a2a1632ffc3b34dd389de19bc0398ecf0bbe311c1b08b03168220fc4eb896509621d041d385c70c3e0a3c054879d069a26347aa82771b822c8c3238aeb0f8e0ebc4328c61185230941678bc71b8a374c1678c0f113213bc337825f1bb230646d0832915e62dbc39a8ecf0bbe311c1b08b03168220fc4eb896509621d041d385c70242187c14780a90f3a0d344c6806319d633a46148c252162226427780f30cde097c4058ecf0bbe311c1b08b03168220fc4eb8741074e171c090861f01521e741a6898d00c63a747998e932112417c1e690851d4e3d6457a88891cbe283c7198b211fd238e47498e9d19da339c6318da1183a29540ce8947068e2be41618b87044a24bc0018afd1f4e41cc3458272a10b2ee47498c29184a011c2a8843d210a3a8c303827b1d323fac3b38f61210d4216023843d1d3a33b46738fa708420d1c1859085008e10f47b080ed1fa542163b390851d0628244818cb71112228c6e68de91c2216043ee8ad8a10b10f47e98b0d181a23ca844c81521123a846f0843d0ca61a6c4448047017e16046f480931c321f7419150898c7e3634457908917fe1d9a799cecf13ae25942588741074e171c090807f20f63ccc5dc908517720a6c5ff90811e8942163b38f61210a3d2c5dc8af51eae08d435185029e97011c2a88f171e963a8c3038f569e973f4c75082450fea0a0c44480bf0b0237a470c87dd11d942167b088af1b1a1cb44fe8c83210a3d6424c90829e6718fc40a8d8d115e2ffc31f8d8d115e1d9c396907f1e6618fc6c688af1a6e30044794f339e663a0c11e8f4b20f942c60b98df121620b3c6f8889909de19bc12f8dd9183236841948af316de1cd476789d712ca12c43a083a70b8e04846758ce721320b3c6f88c0f09de19bc6758ce9185230947b482cf1be2303c337825f212e011c19f908b1772417c7ac8249079a222474182791056397c59088a30ece252481885792129422e75082cf1be2097c753833f211639f42bc8c830e5a424457c8b8903be2a344698e83211e22227b4c81510ee2ee482f827b04920f3474c8e831ed2011c483888915561c3c45187671cb240bc3c3872d07c6)))) (q (q (q (ReplayFast.packedGroup 6 0x16e475b80730cde22647608859069a2a144c68111148a3e1c7bf8d0505d218ec40d8d0703b63d9c5ef8ed11b5e26c46c9904120863dcc76c8ec720762f0c3748edf1a0e076c68282e90c76206c7b38df7176a37bc76c8ec7207630245ff8c05181a379c45188af079a23cc6c68e590c7e27f46e08f809dbf1d9c76f8bfd18063e7403381d31eb93b7e5e186e911463bb44a48d551a8e074c5a58f5d1dbe2fec7848ef1079a38e47a14f7f859e3dfc64786e911ba3c9484f90a51dae3b8a792c8dd1696074c73e88af1b1a18fc4fe8f251dee228c2d58f3f1f922aba7bfc7671812228c7938b8309a62e4c6028c0d079a23cc71c8e5905523d7a7cacdb5192e3e541674db59fea3b3c3a085c70c3e02a43ce8c471b0a22fc1b0834d150a26340888db51efd3c9e3b38c091cca3c9a7c5c00b05860fa47c54fc99f3e1f92853c55b07d13d7629488af155e36343c78f5d214d37062f3816900fd307679d89b11d9e1d042e3861f01521e7460c8da106523b1c6ec8c47188230746c288bf1b2e37041748ff5168220fc14789d7024225941d380c5096218ec40d826d1b3a04040a58a8f01d619ac5a488451d8a36f47e48c8f1922324c64b8e6506c20d34542898d0222291421c8f8715e636d45b785b91d6e1cd403988991de6216475c889909de097c6488c9305d2275c4b280c50c76206c6ce814b1362040454780eb0cd62d2442281271b1628e46cc8b07191e36f47628ec704da3b3c2588741074e171c0908c551b6e09dc0c18b230c8e155457587c70dd22f346ee8cc7198a01cc73290ab0ece30244518bff180a30341e68f3d11e537764018ddd17e6320464786e9198a330c7328c9717aa376c84f8c0117f62ff428188f3079a228c7ad809d0b56396440a85e31de226842f887df12621e1c1088af9111201fc05f89c303ae3d5c23e8e191d4623b46fa820a9bb7331c6628cc31bb6302c60388a3079a3bb42d58e591e9e3bc44d083cb208a0d1c73d818f04fd376e4578d8d13fa331c66288f3058e34dc3b78ddb044618cc1a38af9031e19348444ddd9cca1d9c6638cc517fe30146068c09079a23cc79e88a29d73076c6878d931ee63b447b38b870dd236bc5ef83470fca0f2c7c5876718123c9c4514fc99b820ba46cb867d1e7626c445485eb09ca059403686a91d9e1d042e3861f01521e746238c411b0a22fc2ef82cf17863e241b08b03069a2d040318a85131a20fc147811113ae29144b283a708723e1c06284b11b6a18ec2dc8eb7103601cc33784ef10b23674080814b151e3de4075866b1692211476281271b163f2475c82e90c76206c6ce8ec704da2f1464c8c9b160e37748058c55198633146638db704ee060c59185551fa20d1c0c790a91ba62ed46fb8bfd11463b7c60088f31bde417c7b083cd1dc62e0c2698b930be2186c7b14dd38c7e20547ad8d8c9fa318341e58fd119063d6c6c6863f1ec23b8c6e98dad0ede33944798c0b11453f464fe88151b1a3d8477188aea0173b1c174863b04da206c6d08c1d03b6343c6c9900b17be2e1c1a387e507ae429c6c688af1eb62fec5fe8815079a3e744518f251c723b7c4d04ddd9b4230746ee8c9b18aa33146638db703061d9c6048bff180a303445183cd11e633944a48fd09bbb076c6878d9317be003c3b38af918122ffc6028c0d0b36228c1e688f31292124c35882c7155d3ae63748eb50a56076c62a8c5b18be3ae27e4c2cf1036367444c84ef01e619bc763826d1d9e275c4b284b1018a1d041d385c702422f1c5e28b451ece3f245a28bc51bba316c62f8c631b6e2c1c17481830c7610b440d8dde9bbb35fc4df810b05f61a245e28bc31bba316464d8b070dd22c8c0ed8647062e1f1c5754ddd968a2f145e18db703061e243238aeb1bba2c1c64c86e90f8e0c5c0ed4fc983b6316c62f88031b6e2c1c13b8dc5164615547e48ecf13ae25942588741074e171c0908c29184a2ec474c8f17190639f46148c251d320d542bc804700fe41ec83f88af1b1a1cb431f8bb91ec22bd47ac859321063daa78bc9fd102a36345dc827b115e2bd478b80469763331c6628bb11906374c033872d1e661f941a3818f0d2a0b1c60088f29e6739f4546815117fa228a5d8c8151772417c7b083cd00ce1cb45d88ce51cb23cb479983cb07c624c43c3834714fa222403f818f143a3d647ab8695008e3a8c6b78d7907192ec64fe8d8d115e2ff44514fc99f921d9c40d8d9d059e2f147b381db18be2c1c5a28c5b1b6e09dc5918555178e200c6628cc30cde097c763826d20be0f345d88e990536069c0958a5b00fe23cc13380471566186c442878d140e134c5c985f11c0e397c729888903ea37a438783c915b12ec61678bb110362f147b381db178e200c4058ec704da32fc84089fc9f9318fc40a8f5b1b193c9e6028c0d079a23cc2d58e59013a178a7c5ce7d11ba42944578d8d0c7e27f47928f491e7e23cc60588a2a14b320473e909f151a266474c8f25214a2052822c5ab115e36344fe863f07961f7c00583e3068e2be41618a7d031e18cc0a78a1d106609fc66d9045131235bc6bc83531172014c1338f8b1e4e0e340234f3d8b563f42852d0a50f52031c1334ee19cca2f5402388b108fe082c80785ad1c6a3a3c0cc8e6aa15732046638cc5198639948558c811cca427c5fd8c0117fa3b8c1e688f31146) (ReplayFast.packedGroup 6 0x38c7db83c69ff33df438089b09ef73dec0fe8a8f01d619ac5a48845024e0ebc25e8ff89ef7076c0fe8a8f01d619ac5a488451ef614ac7774dbd824e0ebc25e814b1b7942967db909f878e13727c9cdc91f2636ea6e4cca913613fd61bb80971fea183c6e484791b2936ce6d980b30e5e068c2278919111e0f4c27f867d1b4e076a792c79d1e8702a4778c61f1e13171c6e7c74117472e8c2318dcf0096206c6ce8ff982963fe26d9c94d10121db416a8b8b05e23df67ec81769b930fec7fac6e31fea056c3ce80a90c3e171c3a08dcf18aa2e8c23181fd151e03ac3358b49108a049c6e44ff582b61e74054861f0b8e1d045d1846303fa2a3c075866b169221146dd836102b61e74054861f0b8e1d04025881b1fea3df419781bd04262b0c2b7838a9efb2c747be4dcf83b62e8c23181fd151e03ac3358b49108a14ac6e782771eaa3bbc7bd842508c52e8e025881b084a3fd2630d005103618ec63082e8a00b40146298d92a00b317c0ed4ff59fea0ba2777ceef13613d567aa82e89aff35fc8028c5a9aff31741744c5b98b631446c94c5b98b6076a6d4cda91afd3d766d886471eba2e8c6d94db19eba36c45d18b971f013d765cf8fcd160d3e065a28db698c7318c1744ff598c63fd27eccf7f1f6e0f1c0718253033e3f6276fcdd9063a106c6d08c1906513dfe68282e8a077341c0ed4fcd9f9a40ec07a8a5307b540ee81d89a512c203d281dc00114d20f6a7e6cfcd2076000435e83daa07726941d080f49f9b03d40cd83da9e4f3c9c81d8fcc9e9f3ac416c4d999eaa09dc6308c5d0f122c8c51c8d99160d3b067548abe9f173a343724cfd9d2e18aa682cd0519fa3b1a6cdc8dd0d623ca27dbc5111f7236146ca4f299d0e38e473e8f291331371673e8011140e1bb418280549d971c041e94dab9b560b3a6c5cc7b18fa1a52795ce810519315e62b82e90c76206c7408c5503b63b647958a3707993ad609383af097a052c6de8eb5075e12f40a58d8b1472315462d8c5f1d96316c62a8db704ee317c5e28b0716460ebc6e284bd0c9e3eda765cdb71b322c1c167827716461d447db4eb583b614ac2e78eb515d61ba46d78bc311121d441674dbb824e0ebc25e814b194e36ec62a81db194e328c64f8c970a563b2c75a8d9a9b77370c6dd4f9d843a1ba27bcc1011ef13e6674d89ab1f313bb66418d370ede077c1b9905f9f5a07ea6e0cbd504913e166778cf511fd363641e8e47158133061d784bd0296362c77582fb0d12060c6db8c591926326c6608b069df731746308f891ea941463b1806d0892059435084e50a4241442f54f8796461a2267fce890d05341e6838cff1d8f305c2118ec704553ade4898b409b6b20fc4eb4d839b060ca27b7c0c5107e3dba7b9c76308921a8429087bb10ba355c6aa8ba105d205040ed867d1b26206c31d80c512ca275c41f8b4116060d846e48f73136130762a08dff0e793c867438f209b6726dc2f584e502ca01b43548bc7179a36cc0938845169219ac0758a8f020226c464a8c9d059e30743744f8980a216440c18d99085a2c1a775c10b0a1226fc50d8b951afd369e63182e9028221743dd85210d4211243b18da70bbd3c4e7898eea9e4f08c45178d931b3a076c0a58c631ff20ba47b3c63b04d93b461d78c9f192e2bac43287c71b353dce4548317208317ac7d0cfa10d51410e7498b3b18d6195a6d9c3af15d621943e38db2983b36ac3e388df062e00ec4328647164609dc6db8c5503b53e566728e8d13213fd662b8d9303b53b3e6728e8d02a22a1a7fccff91d9d370e6538ca3193e325c1d78d8b1b8a28e41678d9910ca370c5834f3b80e238044a74f9382023e4a767c1fd1ef62a3c4d880eb192a19ac1678b49108a36f2763cd85117e31046238ec71d9e1d042e3861f01521e7479d89b11b2e3fd433e8b41107e275c0908965074e03142588f95183a33f467f82e903b618ec6d29043208240ec76c881b02963dcc0808d931da23d9c5478daf17be03ac3358b49108a36f47938d970cfa3e5460e8cff03b636940a58f3b13623fd45a0883f13ae25940628cfd05d218ec40d8101151e03ac3358b49108a36f47b38bdf1da236bc6c9904120863dcc76c8ec7207638ec45485eb09ca059403686a91d9e12c43a085c70c3e02a43ce8c471882361445f8bc31f121ba41b08db5069a16e475b8a85131a01cc3378859022229147c38efb19fe076c67e82e90c76206c7b38df7176a37bc76c8ec7207630245ff8c05181a379c45188af079a23cc6c68e591a660b1c31f89fd1b823e1277dc7671df6417c5fd90349df73bec7768e8d1b260f3413a8e59205e2e0c2698b931f3a268277dcefb11453c9e1678c9706c236d41a685b91d6e2a144c68073113221640888a451f0e3c9c64786e91cca3e2c7608e8d1dda3d3c47985ab013a2a1a760c8a31cfa3bea793c7671812228c7938b8309a62e4c71d8c05181a0f344798e5907463d7a77dcbfd1df63d127cacff5168220fc4eb8965018a365c33e8f3b1362341468382e903b636940a5863b1036040454780eb0cd62d244228dbd1f2a341c0ed8f3b136234141748ff5168220fc4eb8965018a18ec40d8101151e03ac3358b49108a365c33e8da5029636f47b38bdf1da236bc6c9904120863dcc76c8ec720763b3c2588741074e171c090861f01521e746208d85117e)) (q (ReplayFast.packedGroup 6 0x4da770ce810645331e75382169bbb3a9c3114eb99d4e1042855ceb10f553c9e74980a297bf3a4c24550059d262af262dce9305113e9670489729b2f3a5c2614fc79d6610ea80dceb300ad330e7598a0c9da33acc3f94cc19d4e1efa6decea700693bbe749869e9e7f3a4c41d50519836264a77dcbd713053dfe73e85a89b473a644ce50a59c7602027c4ce930ff1369675680549f6f39f40ef4ed998962d4a831ccef1d4628d2811cbd70b0e396c24981a10c9e408c49d906307953e2e6728f8a9e0b33c475288629b83303c6e050319cb640c2817ce8d205d3e6e7598f9a977b3a1c5de50039d3a400a7d3ce9d1f4d42c675890b09ecb3a046c64e37990e38da6f3cdf71bcd387670e8f649e773ac479d4c1d9d0230726cece9d134e380c2fa4f399d5a3ce2796cce51e593c4e72d90229f9b3f342254ff99ff23c4c07a83830be53c4e78981e7091217ca789c9a5080e03d27fccff91e26269401580f49e27079c41c85f29ff303d43cb85f29fb3339472d8f8a9de73ab41b94fc382e6295c4eb4dc39d522342820ce8911f13d563b78c831b71318e744854a9b9339f423a83050dd93e4e7c9881b1b9208c431d867d18c63d5482088a904ee052c2f58dc309ca3f0c0ed4f4d9c723a1c13a8f4c9ea72f3c12f80731bd63d4c77990ad12b20c1c4618fd91ff23c4c6ce8ba31e0a22bc76c8fb70fb53b665818b41107e275c4b280c509623b6403f878717f60f326cecd0703b53c4e7898d9d1036341c0ed8da5018a25944eb883f16822c0c7db87da9b4b08c46bf8c610c7619f47aa8da502963e227fccfb706c21f6c6538ca91f261d8c7fc881b08920f4c8528d070d42223c0ed852112321eec22782ab034601fc5678da302963dfc7758ca91ff20f4c4478919089e068c5678da302961a2477d905105d13dfe78986871b6e09dc8288f7e9fb33bac7ec8f3f1dde3c144578bfd1bd6097c8568ea11732011c6de8f130d12341c0ed8cc11946329c6778cf119e632a46e48b071ff22c8c1e98647111e3b4448c8317089e1aa40d1806d159e05946d184e5029617ac77d8f8911520ba46db867d0b1231ac63381411986228c42e807f0f76103429088150d42287c330901b1f8e1602660cdeb04be42b47508f05115e2ff46de8f131a0e076c5e78b9906c233040a58da51b2e19f2660cefb1b2e19f46608eeb03b61a245cc8c53160e2c8c3238fa51b3a206c174863b1f6e0f1c26e84490d4214843dd82ab00fe163c5fd83cca0a337246e183171f6e1aa43ed90509da73b4c4cf4cc199820c5c354806d02ca13942f588a9136232946508f891b6d41066e48da31152410446f4d9d9b3a316c8028bdf0296076c7c48ec29b7b011c78288af178636f47938dcf179e325c1b08047098e39945e190ab1d1a011c2638c81192232547328c93192e39f478288af06aa22c475c8ddd19ce331c3258d2b1a7a3b844748b890fbe201c54685ad11ba145423f89911c8e082c28788bd0ab6058443f89231c5234346b04ee19e0a011c263835511623ae46408cc70c9634f44948d2b1d1e339c7468c91192a39946498c970eb6270c3bf8a271cd61a1c7148d0d1ac211fc6c78ee09bbb3c14263835511623ae47468c81192a39946498c971cfa05343f78ceb1a5e3a5469e8ddd11d2270c0e88a270416220c72380b1151a0fa42ad800b205e36846b050ab902a0e9c4eb883f21562e8c2588b5b0a421a8422484dd1f6e0f1a855c07f0d0e42ac5a08b030bbe3dd46ec8734a15702fc72e87911f1634148554f27914634147bd8f27179e325c1b08ddb05d22f3c64b83610d0e364c26e8fb7078d364e22486a10a421eec42e8141145e364c68381da9bb701fc15587bb0a421a8422484dd1f6e0f1a6dec2cf1b7a376c79f8f5b1146072c844807f201633bc6788cf5214a3cf41558b47081a19a440a855b19061304022814d0c96339c74789291cd5402e844807f179e0d8480582ab0f761484350844909ba3edc1e3500b8c763dfa6edc81b136e17ac272816500da29646ed827517f60f32852cdc9046218ec33e8c6305d222a40ed8d990bd6191c2728fc31da142263c386872112365c33e508997860b3c6de8f05115e42248528ca5136222a42f584e502ca01b452c8bfb0799422665089b1115217ac272816500da29645fd83cca08b2e0c81dc3d510bd42966db82771e0a22bc5cc8b071646191c8528fa5207542965fd83cc9eb73dec5e78f271eb60aac3dd85210d4211246618a2f1f2642941b04f5b80fe1a1c6ed8d97145d376e6c9903a99873f2453781411efd3cf679f855306aa01fc40a840d055536562c089d7100220fa7bac9c51eea1a4452288bf1b2942ae6488c9307c6058436d8d071c51331e6738c811cca324c64b8e7d115e34bc74a83f51bba23a44e181d10416220c7238e4b01623c1c5464ddd9d2a34bc6758e8d190239946498c971cfa22bc5c487df151a145405889911106391c3eb820b0bfa0c0275cce8d1902399473e88af15da0ad447485fd17121f7c1808a8d0416145472389909de737dc5db800d1bcd3d4e0868115026d3dde714840112113c4e12f8deb0ece182c56c8be5101601cc6fb8767175e379c2d48bff1e252e6e74b81289dd71c3417d85091dd62e6c5cb8f769dd73d4c7755069911e246422790689f9300c479fc30f1def067c771c2531ddf) (ReplayFast.packedGroup 6 0x46ee5ea860d1e2946e65ea88bd1e2946de5ea810f1e2946d65ea850f1e29363611e8e81104e161c6c650a19236428278ece871cc2320c71c8e7d0f0e15e44e98f1d05b541d671c8e870b1e41d28d9cc891cfe0cb2835cc8920d546c66448e7f027d46be6a08eaf0d5d46b66a08eaf0539409e6a09026a357350475781a8a3533a4467482a6a34f3a4467481b8a34b3a44674885497df2fbc7438450a3473a9467880cc975b2eb473d84b2a343304475185d2a33f304475183b8986b30d47578b6aa33b3a8c6778684977f39fc5df89ac9c37386c7468804a33735047578a5c9d373a6c67985faa33333a474886baa32f3a3467285e2a32b3a346728a869f073a2c66f82549d573aac7c151939d4a33c436451919d4a33c425c518f9c723a1c4d04be19d0e2f827afce871c723d7a8c6ce871c720b6a8c5ce871c7217c27a4ce7d1e9146267518cef04e5461e7518cef02fd46166778ea310493a566758e9519ea220a6f2cceb1d2a33d41624e2f80d215d450d8789216538de6fa88e9103238da5ddcbbb11d210547174bc197823792735ce8f19ce39aa737ce8f19ce39ba734ce8f19ce39a2736ce8f19ce39b2852cc1b02c228b485251839836156c33d90a4a303306c1ea826b214945fe60d88e9102e42928becc1b08c24292765cc1b02ea42927bcc9b11ef207d27bec9b11efa3b2a762c3cd1d8a03ac3354fd783b63f5c374505ba0b6076a834d06903b545ee0ed8317075d45e60ed852b0b9d45de0fa89b7133545d616788890d9a15526d7c2cf111221946d75173859e1b340a5502b865240ac4794ff5865223cc7fa83b50ea5412e8258328a2e30ca41da833ca13f108c02388bf13193ee621183611f72427a7bdc423008e3ee43ed4f8f9f1e108a7cbcf9708453d0e1b085811e862c0c0314fbb86c2011c7dd84dc9e130d84288909e9f7b3ef41b04f259e4a0d341b04ef19de20a3c0b94ef79dee1c9c133503d84ce40f47844fc985d201fc7e48a6f02813d9e17488a31ece3dea7dac2e91f6a05028b7c6e9024e1f1a7cec03b0dd136ce6d98f9c9fe33fc42555011817e216480888e4a0ef41dc05f516d900216028b5c81516b603126e7cdcf074e20527f9c07f1fe62e8a8b4ca45045536166c2822aa2cf011c28887daa2cb011c4e2898c9bcf20b42898de6a2c719b40898de6a2c319b41524d6182c2248c6b04d0f82c217fc687501982c2406266dc1610a72336a8afc1610ead45760b086c4a2b7156c0fc8d0ea2b3156c0988cda9c53156c43f8e28a2af156c5c651558ab626128a9c55b008945462ad8378a29f156c25d514d8ab613028a5c3d5065604f28a4c3d507ce343a727c3d5010e393a5d0c3d50e162e828a3c3d501ba38a28a2c3d50515450e1ea897ea2830f5444f513f81ce06da89ecac70b4144ee2fe88e719b532ae2fe85dd195544e62fe81cd1c5144de2fe88e2a26b17f415851338bfa2cba76cc40100463b62898c4010ce63582897c4010a8e04f26e6c40106ea3732896c401110e32aa895c40111662e82894c4010b6d449e2008208a24b10040e15123880203e2890c4011501447e20087b6a23b10042b9511b880212ba77dc73b07863bea5e9c73b050a2f4a88cc73b0079445e39d8ad2a22b1cec1d851138e762252888c73b0b19381633a80191c09443e33a869d17a5370633a8a131b81443633a89c71bcd442e33a8b72a213222425e8554a20f22245758dae9f0f2c1c3b3842d03053bae58387671f0e3baa882c8e9144e3582881c8e9001e343a880c8e91546393a87fc8e90c66336a87ec8e9059232aa87dc8e90eb638a287cc8e9125d43de47484f4a1eb23a40e850f391d21dfa70ec7ed1c3943c65bd8efaa1df288c77d50ed82ae3702875c5671b8143a63378dc0a1cf293c5e950e5832e2f4a871c6111bcd43860398de6a1bf146476c50dd82de358286dc35b1ac143662bd8d60a1af030409e50d59366343a869c4671c9d43464f58cdaa19f10dc6e650cd83aa32aa865ca83195543260478ba0a18f0be45d050c58db638a2861c97715e543065968830a17f083454250bd92ca031285dc4ff07a542e64db85eaa16f049c1d750b5897a052a762cb491d8936a62c88da8a16728e46d4c46d1b513cd673e890b0eba0d1c2698887002217a42ae84c7195537167568dc49e373a7478d8170a01b3a1c80650219d4e408282bce9320ad40fe740903e9df33a4c60d8d3b1df142b674090aca09b3a0482650479d3a411a838cea110f9414e7568b2a9ba33ab43c64f119d5a10d2836cea707193a5e74b852ca1373a5c4704f2f9d2e277a787ce8115b1423e75082c0a1233a0c3e550959d52147a845ce7d0bd1425e73e8a8c9ed339f437650999cfa26625fccbf9142941f675487229e973a0c2174dcd97ae24ea7e9ce9f0049421e74489fa9fd73a2431e50739d0223b27f4ceb10b6536fe74e857c9e2b399410550859d62225a840ce9d124d32fe74e81709e673a741af50839d4e252a7b5ce8109193d6674080a6a0ff3a9c2d6507b9d4e2d1a78bce9f13992ec674f81169b5b3a4c2214f639d262cea7b0ce930495374e749805ca1533a043924fd19d26195a5d0cba10a0d332666480d89e7b3a240be500b9d661212844ceb10de13d6e75880f09b273a0c5b64ddb9d0625d26ecce8307653dd675086d89b1f3a9c5af4d0d9d02))) (q (q (ReplayFast.packedGroup 6 0x46662e08403139e47aa8c9cbf31efd393e36a8e4e9c4b13347128e1c9c9f37a45dc90e89ad335a475f4cc99fae2f0c91450779b0241dc6b4cc391d79335e5b3917522122f0c7ce51df9986465a8c8cbb915ea43a2673cebd1d7533b67e284209edf3ef47b782309b533e1c5cc8b9d173e36a265ec00d240946b68bd901d1f413b4e72e89e30e2e3d3c7698c5ca25b36147c751a385ea1fec6cb4dd78bce43828e7cdfb239d46168288b89213142be71c8e65190624c419d9051236a42bc5c49159109e4262836c29f2315460e69d807d23053b0670a8beea0ff326c64c90faa37f37b48394ce99cc2462a685cb691e7931762d5919699d7324c6488e28a3a744248e98dae9a87297c8c54cc5988e305c6c28cf71f7147e666c8e5f126236e40088dd523de397c4988cd91b72004479b918d1a223bf42bb9145171243e46cd909d053e47e485387e51e8a27241fe8a5f0c2633146958d4319d631746858ce9237e34446b58d651a6a41fc1a289071d8146fe8df8a410c3641b473e91851c66010c6eb506da0da33c48d18d570aa244b28d1d1251e1a447c8eb91a299d3317472f8f37231a34448a18dd5225233a46aa8d571a8e44b48df8a410422186c8d68f6506ca32f2674cceb1e1a33a474b8d0b19da31746738e5f1e6e46346889065228a450c7f08dd5225244947e2911f223646448ef8d11228a449466b8cd31a56327c64e91311ad234d46648e4f074a37348c98059166a3b028efd1df1e5646648df8211233633b467582110c3646a28c8cf0d1d2e344489491251f8a447c88d8e5f1a563d948548f611c9a464464f8c9d06ca44c48138d651a6a3d3c76051919a2246448d88b9b233608448cc8bf89a87397c79b918d1a2215dc8a18dd521f244947e28f0d223e446c66b8cd31a5643ec8378c7f1936350c69f8d411a9235446a28e4f237e38cc52082110c3646148d191a91eca46c45cd9191073a3a5a8ebcc9f193a44c28d6d129235a38cc1d291d71ee946b67958adf197b32f48d690dea3af1d246e64cc99bf635141ea82bd199146666a68d4f21952e6e5cd9199176146a671983a51eea46a44758e97232146a65cd91991fa5468e83f906d06fa468c8d48e969dcf3d6c7738ef2a49342dc9248c591d9a44248b78aab23ad49268bc905b220e323c5558daaa48f1b84829524584ea28dc8848eeaa4873fcc6da87631f7a11247c992419f623eba91fcf4722ee337c670921b0f06410291ecc95193a48ee7eb8daa9ee3181c50f82e71ec23e9c4778fe49fab45e482d8c8f1b553b8e77181f70fc23f525d1cba3001a179c7b84de19bc22e8a91ccd1d02d62b5c8d552378d62397c51b918f1ffa3caa8f1d17b23c548d69168bbca4673fc48b852319b6a40f409c8ff29d731c1475c522f9c223432916d12b07ad48ae76690b91f4248a46478fd6a45345ec79152279f6242f48b59225240a3f0a912cfb1217a45ac0068fc2a43345ec90c52239cc23d7a910cc9d243f325490ed05b22f22f0c6d5521ba1723e848bd8c9d192a48666d7920f220d485e7308f4ca2e742d45b38f9d178645ca90acb99173a484e5a28e2ea41b48347758b991689484685c8fa122f6327464a8ecd1e46483e5e18fd6a41b32946db8ca11bbe48345cc8f86a41b32946db8ca11eba377c6d48b9d1f0d3c9675b8f251b6a42f47c9520b93e637e2904d0b91d9a3b147e08f47216e325464e8f23178645ba903ce271bf148165db8df321c1480e43b8bb908e5480605890969b1316e46c451ff9b0a459a8fecc95216e47ee7a38f9098b331546d88c5917322e7471751f9802237543f2911b23ef38c464791e59e56477c8f950c39e8a014c81a4e9b9a863a6a622c8ef1e2d361e6c38c45188630f486190091a9235447f851f59b2201f43038cbea3c7441c6d78c8f1fad2f465e88bcf23c647d45e48c8f1b5632645e8917923c647928facc5920b547ce71890a89b33366462c9102a3d3412c8f48ebe9b4f2f246d58da71ff22f445e78f9d1e46366462c8fb51fae19f47d151f19b4e2f3c7ce8ff9220e44247eb8d9923cf3e847da91e6a3df321c6448f2aa3db310c61e91eba0ee36048f4cd471d79316662f91e4a3b347647eb4eeb9dd631643b38789030531666298c591b6d369e7fc8f7d11be41a47d08da723cf19f480e50af9c6232145de90af0fd61a2c82851e597ce3b0a8f1cecd179e2f2485b91d722dd478672c918ea3bf2b7c8d851dd9cb20a7c14891dba31e3b547ca51d9a2f6475e6478f229b0f310c61e85b91b0d47568ea8bd1179e2f248bd8fd7193632646478f811e462f9a8eacbd117923b346d591d3992632445f38f809fcf3a747408fe69fef3a4c71c8ff69fff3a1c71c8ffe9baf3a046eb509d9d0e42728e8cead2019407e753901ea0ab3a1c72c90549dcb39f47438ee4a16701a42ba8a1b160e10b48594da980d215d450d876700a236a2857ce5f215d41867569060a02b163c74990149e0339f469b8f009f9731240b08ad51f953e9669f8161082e3e9278acbd50bfa0c0478a51cf9a8a10042658cc8a39b3124474853b1f95472e69f88e90f923e925fccd2b11d215ac5fc51c99a8a23a443a8cc8a0a32f5447489c31e2937e66fc81e520a1471e62480bb1f95471662487371f95470e69f82211f494706695890f17f146fe695875f17f146f66a286d31991) (ReplayFast.packedGroup 6 0x353c64e8cdd1abe338c66f92f904be12948b0911122322ffc9568c8311ba09d47a68d9b0fd60f5c7b68f371fda072c87f911b1f3e449c57b8011170634ec69b86951f6e465c8818cc30bb64bbc758903d20d6031c74f90f105ea20848b28c3525da30dc67f4e0597fa3d9a988ce590d6238e46ad8ce1193a325466e8d5f19c6337c9888e590d62338466f812f1c0a2792988d3111cb21ac46708cdf001638145c15311a4be320c46e8f4d0fd60f5c87f8f9f209e34ec34a8c631a46440a92fd25f1f2938167fd903b23c2319c95e52ed98824bb2619cc33186e3812977c88d0ede1ea497790c8a6074c0c6839310a513320c2bc878725123eda97bce0d07923c3a984ce5926114c466e790071e8e3e448bc8ecd178e31849599311255a320c97b8d7f1b6e124c81a93190d6209d47948bfd1ecd4c668038f47206a2fec762531797fa40d2794c1511e514c565da8a050c963a3c75190eaa5772d2c95d5313990615e434388ef212e3b7676e8f60a6232ffc81a530f96b23d7c7b68ecaa607401c68393029a1738341e48d0aa61b22c42639282a6134c248f0530ba31e4c2619a918aa60f3d448c552839b7242749418b88a60b34dc87f51b398c6410406191b2a6073d7496d93031afe31847ae92db256636dc81a930517fa40d2982cf67260a09d45fd92d0a60b47ec06a8d7f18c23d7496d92b31b6e23746e78c852132004479b930517f640d2982d2d10d624782981d2ad17fe40d27b8c43d1ee14c0613a8e591b354bfe69b8cc2a5fb190c7db927120f53ca672c8f28a45b490c918858f245a478297dc9ef197e26ac6df52f99c1a178478752df990a38d45539050974315e44778fb71742004295fd2bf23fa4b7c97c90071a0e4bdc66f8bc718c235fc6e79035242248349598c831b6e209c46e92f317fa3d9a97cd2bf23fa4b7c68390071eba31846bf8dcf25f2396c97d8cdf242248349598c83057636dc7ca882711ba49ea97dcf5d1f2631846bf903523f64b6c9598db725c22fec96852f9a06a2ff47b352f385764bcc84c52f797864b4c7a38c591f2245bc76652f599060d543688db8a5e7429c72d800b1f294bc62bc8db8a4f749ec00552ef9a4a3aaa976cd5b1aae353c860917118763fc2975cd3b0df6429266bc61d18ea374a8fed107200e42e47d088df23fa2f0c5ea8fd719ae31628fed2d918b244248fe9174a5b3441c90d92d8a5d33d9463a8f60a5cf319c7b552d39786401c9694e899f821ac462b523f9c663d7490a8e5b19ca38e43588a3725aa1fac1eb8f6d1e6e3fec7cf904f22522bdc5c18947247e419c8cb8e892202364473a8d9919860aa426c869518da31c47ac912f032a46ba972ce5b05221e0c7ca92e3a0b23caa970c751190a38c472d8ce51c721ac496a87eb1e6e3fec85b905117063514235902f21b14b7e5ff9034a39337ec8e44d459a7e3514869528f9a6e4a3a96ec139052a44aa8fdd1fb256d4b6e76692d9a3f645e296bca370d622ef296aca3717794b4e7a0905aa5a33d1c76252cf879e438285bcd311a5643fa95fd2bf216d4b3659091e0a147428c7ed52cb968a42ca964ce33048a42a2963cfe51b7d4b161e7910ca58734dc1c78ef2a583305c84f52bf97fe40d295ec3932081415662a8a3720a94a1651b85870d624a147b250b7a562401c64e92af1e8e3e4485b92bd200e32747a38f911b9e320c7ae8c611afe40d411e8d0722f23b349598db7256a2fec76252bda20e442462c9178a13f4594348916919ee427a95dc32522554ae68ba8c5923c54ade6d590b722f23c8c62c52b5904e397c6cd52b3a42a2f9a958d0071bbd4abe64e8c611afe401c7ae92ad255e3b345e28f471f0e3e446db8c5522f14abe8038f5d255a323c79190b725523e42956d2151dd54aae7a08bd09b9f1d8c2248fb11b9e45ac6da8f931f7a2f447c892a9200e369c64a8f46a55332748038f46a0c7013c7268e3320c6471a953c46b20a148160069204a54b1b8481252a391e24a866178df8a53f0cfc874529d8e5a3c4c76b9096a53724c48c65207985e481a7d4cfa92099424e7ec836b21254a067289280a53338641ec825f15ba11f47f48e031a194a5e85391c4a52b026c68652939bde179c875cde721d54a4682887eaa51f05a430d8ef2a51b1c545338d8ea517417477951b9a3723f626e4c26918b537162928cc0a0bf3d5482f8ef2a3f324c48fc8dc51b92463a944cedb231d37264e4861320a6417c7b44dc59eda3cdc19c80111b8a37248295287a2c23b82942cffd17794a0e7239050a5030a447ca527fa0961c5c34b8d68a4fb22b475e52579f62495c85e527ba14e426293ccdd523e549de69a8e71239949d66e683caa4e73c5429e51b99e0646e270ec2f5198d387e3aa8c3116aa387c70e52719dfa15da937d26f209549765dc925ca4df29245598d68a4db3b5c7c55269a4d2412a935d0291e2a391c7c5526988fe16746b452679cb23e2a932cbfb1f81498e2bc8fb6a4c302740c8837b20ed3dbe85d8f7d0cfa32a47b7525fa0ce364a923cd37248d49766f8887721d1496e2af902ca4b3304c6088cc697f3202c12f8bf8a4af40942988faea4ab37a48c85253a32e3b548365251a31a493e7f78f88a08b41147f5524d9bd6492e5db8dd69a83075c60e4bf9a3262f9460e4b9b82a2369a8d4c0b11f6d466e7ac8e4d1eb5)) (q (ReplayFast.packedGroup 6 0x3a7c7ef8bc91f7a405c6538ca3172e2f0c2248fb11f6a19f480e8fa1193e3f5c76692b31b6e23746dd8f911aba35646aa8d4d19ea33bc6419315248645c47538c0f1c0e384470a8e0d20f23f047648f1f0d6209d47a68f0107ae3db479b8af700222e0c7db91971d321ea47598cc3204a3fc473f89f7183a45b489f89b9015a363a607cdbb19ea33cc6778bb5181e320c6f58df71b6a3adc81a8d0d04be1ae44298de71b8230cc9628e8f0fc2036c7e190c11f2e34ec6c88239056a03447b690011b7e391c7a68bfb1f8145c67d88fb5206a45c46778cf51ab235745e18fb11f6a19f480e8fa1193e3f5c7668ca719462e5c9598db7262a23746dd8f911aaa35345da8c831bd62ec47038e151c1a3f047648f1f0d6209d49808f4d1e02072c1eb8f6d1e6e2bdc0088b831f6e465c74c87a9198640948078deb172a0f3c962838510a6204462d8c1d04d22efa807cfc3201e293498b500fa01e39fc60e88532216370461d919e97632ed46f58d0d10a6442c6e092c51876467a8b8cbfd20f13f767668fdd17922f0c80e8fbd1f42327c7eb4ff1a09e3fac18c900ea18335346aa8d5921823fc48b8500fa23e413c8958feb1a4e469a98ac8dd176a320c6f58b990af21a1c7db87e517123cc498a900f1a763a3c6cc910d2576214c73f8c1ca02f329c6518b97178611247d88fb50cfa40747d08c9f1fae3b349598db71aba356467a8cf319e233bc5cc90bd1b6a3a8480b83ff118645b47e193171d062aac5d89078a62f19f498b8ca719462e5c5e1901d1f42327c7eb8ecd256636dc6dd8bb522ba38348b288dd19e633bc6f58e590d6209d47a687eb1fda3ba498c8fa7094e3a3c864910d1cfe214c7875165a2ca3f0298bd31720f13f7e6e78e9f0ec611247d88fb50cfa381485e8db526063f747ef91151d06320c2248fb11f6a19f45cb9035192e327c6518ca71b7636ac959901d1b6e3e847eb89c120f24c045fd8fc0a22b311c7de4fdf8ec611247d88fb51c0a42f46da93031fbe41e45fe9034a3bf23741c98ba18d0e320c4fb8ba0976311247d88fb50cfa40746dd8c8326023f045fd90349fbb3f747de8bcf203a3e848ec4fdd992e3e8c9144fdf988e373c74f8c830ec611247d88fb50cfa2e645cb8e05217a36d481a8fbd192e327c6518ca719de33d46ac8d5d1b7636ac959901d1b6e3e8446e8fd71fbe329c5cb8ca3256636dc46e84491f623ed433e901d1b7635746ac8d551a9a33d46798cf119de33946418b99217a36d481a8ea1202e0ffc461916d1f862fec7e08e391cb21ac413a918f1fba3c046cd87eb07ae00445c1890503963ba498c8fc51f6e3e9c2538aad1762434429985bb23bd3f7e7ef88dd203a320c81a86870af23edc5c480111e623cdc3258d3b1b322d2c8f08bfb1f813f7e9218fdf17f640d27efcfc11cb21ac413a918f1e02366c3f583d71eda3cdc0e5904f15ee00445c18fb71d321ea48128fdf206a031c4c7808904d2307425291151df606cc6cb4fdfa2da2fcc0638ee91b763e446ac8d551a9a33cc6778deb1b6a3adc7ef8e8b1e3e178497c825f094a1ae46c48efb1bce0bd43f0909f087230648044fdfa32e330c6f58fdf0d72214c6f392c51d1e3f0c5268fa6986f320c1aa8c370fca425a635cc9319224acc6db4f178d624c227efd2f9183a3b2473f83191fd53fc66208ff0a17f42fc8608fdf19ee3e5a8aec8dd1b763e446aa8d4d19e633c47648f1f072639444fb915d263212d43ef871b0ac23fac83391971e2e0c646358f0119854c666ae8d5919e633bc774910300fa3e9a8aec9f7094e126c78b8feb22ba120a80bcea111ba320c85e8db508923ec47d786870af23edc80b87e5171200444ac8fc51e623f848b6864b11de34ec5d88dd31a3a366274fc76308923ec47da867d172e381485e8db5206a3a7c5e48bc3203a3ef47d08c9f1fae3b345ff92ac9fbb3cdc7ee91e118d6319c78b4e9f8ec611247d88fb50cfa381485e9035188e3a7a82bc58f20ae40546cc52eda5be3f0a95fce59193632640d092b31f2a36dc00586b11ff64c2274fcb971b6a3ef464b901d1f4248a45ff92aca3b347647664c37845e190c6e64c358c8649d6481927520cd4c0e9558fbd1e8236ea702ce0516ce237c7d090072171444685c8c611afe48849088fc125664ab48888db69c0b38145e3930318c235fc61a8d07206a30dc9819007244242e481a8e9f1cb22fec7e04e9f9d3e35fc6308e05178e4c0c8039211256636dc46e92211f2242e45da8df71b9e320c5e48f25257e37a46078d5719ba338c66f8e8125da2fec81a52ed9f8238e413a91110d624c447a68d9b248645dc3f583d71e6e3fb47418e0d21fe3e7c89380111a761a547db92ef1cfe3c3c12f86b910a6379c61987e125da3e5a61bcbfd1ecd30d67c092b31a0e44628b2cbfb20693a7e68390071c0a2f1c981903524222ffc9565119a00e484292fc9e51706497a8d1c7312345444671c85791906356c66e8d5f19c6315446e86b11f6e2e2400890ff1e6e34ec5f081bb220538166839303200e3d7495f8f9318c235fc81a921125663e046db8e05242242e47d0923d192a4adc7c8876308923ec464e8da71f7a3c947ae8e811b9e40d48888bfb206944467e08e59262245dc8888e830c164ab464182751b35444646d85e11c1a3a049888e590d6238e46f58d5b1aae) (q (ReplayFast.packedGroup 6 0x46ac7f54e9fa63a3a7c7a28c4718663ef46da90bd25a6401c96d8f5d23f631ac6408bfd1ece03549808bfb25a1472e8828cf923953a7e74f8d57215d3a7e98d90afa63a3d146238c331f7a36d485e900725b63d745ff92aca63b311c6198fbd1b6a42f46308d7f263a42bc6ab90071eba3d1c7c891791d9a4acc6db915d1d3e37849568c83104e14a411e92b500ce3b149798c031ecd37866238c331f7a36d485e8f91191e4adc6bf8db71bc23e0274fcc4718663ef46da90bd1afe31848578d57200e3d1c7c891791d9a4acc6db8f5d263a4b4c6d58c851d3e4b4494b8c4718663ef46da90bd215e355c8038e9f25a23d1c7c8917925a636ac6bf8c611d9a4acc6db931d25c230247b35297a55a0cec95a4e9f988e30cc7de8db5217a42bc6ab90071e8e3e448bc92d31b564c747028d7f18c23b349598db71eba30149568827263e300c7b3531f867638c498f8f289cab395474f4f299cb640ba98fcc8500161f7c85390510d1636e28aed15d1a8e16e461d8ebaa15f4c6c8b8931d188e30cc7de8db5217a31846bf90071eba3d1c7c891791d9a4acc7c08db7215e323c95b8de1255a320c11e931f188e30cc7de8db5217a08f44138c83092642640fd8f031e26300c7b3531fa56a3b12857cc4718663ef46da90bd200e3d1c7c8917925a636ac642931d1c6239947028d7f18c23b349598db71eba42bc6428e31188e30cc7de8db5217a35fc63092b31b6e3e048b88c05255a209c46e833b230a2a9c9028ef0a15f4b4471c8e5f0d624b8462b8f670fd63fec85b8d45220a34f423590af18124ab26f0cdef1c0a2edc6238c331f7a36d485e920521c2375c45d92431bc243a40c08e8308de41647b353198676209c71891b520a2429c0ce908b214731b4795521598e63caa74fc7831e5545c621c8c41202645c298ece05188e30cc7de8db5217a35fc630931d1aae401c7a38f9122f23b349598f811b6e441c74f8f5d1aa645746a88d47087230ec60c8ebb1d7e16e49269243242a323c2498067256e44549568c830d0e15e47db87e5002207ec7cf8f371f5a428c76286b1155e2f840e9802d1d8d45966398aaea147300c60390a31ecd485612f8db5217a35fc63091791d9a4acc7c08deb1b6e401c7ae921525a6416c6d58c8522ca4b44358858f26324ab446e85791f6e4a245c480111c0e39647298fe11ece3de482b89c10bc23a84770531da636311c6198fbd1b6a42f48038f471f2245e47669107263a4c7c6238c331f7a36d485e90071f22323c95b8d7f18c24acc6db84931c0a3e047ae8439188230646d08df71d7a404c825924d24863ca469e8db5217a35fc63092b31b6e3e048038f5d1806301c60292051ece3f6c9568ef10ede064464186871f6e1c2473c92969e533b14358858f222a4ab464185791f6e3ca40088f671e6e302c6cb531f988e30cc7de8db5217a401c7a38f9122f24b4c6d58c8520b635fc6308ecd256636dc7c08f5d087238146208c191b4237dc75e90131a7a11ac8258b11249a490c98f8c4718663ef46da90bd1afe31847a38f9122f23b349598f81249a490c12f880b08d6321482d8deb176e36dc7ae8e15240a43848568ef11d1e2df47508e791c6a32fc29e8f151d064be47808f0f1ef23d0c5f291df23264ab298fd2d10d62163c98f825f101637ac5db860b21c24be45be8f791efe303472985491fb6403481e531fa55a23742bc92891f6e4a0c7248e071cb2394c5c48e831ece3de48e6821b1d66386a98ed17108714c6e6a78df722b93e666df8f99197d365e5f0861b1fb544566f58bb70e1e438445d90e8a633163c926825f101637ac5db860b21c24be47478b7d1ef22fe47bf8e531d4215248c7903d24623db42d884d71ec145966428db5217a35fc63092b31f0236dc8038f5d240a3bc45538e35180a4ab446e8687230a03546018f66a2bb45c421c4dcf9cb23d7a8b8cc191b42402274fcfe31c0b341c70290bd1b6a303c74f90350ec611247d891711b763ed433e901d1b9e397c5fd8fc0a01f403c829519f867608f46d3500fa0ba465a6e7d171194e328c70290bd1b6a303c3b184491f623ed433e8fdd256636dc74f93031b9e40d48078c83233e209c80e8dbb0576366c932519f97fa41e2807ce05217a36d4607876308923ec47da867d1fba47545cb900f2559442e13c82fd24754c5e285846f2475403e5ff9034976334dc26c8da49f2f38cc74082451ffd43067be9068a58b35646aa8d4d182e30ec6209233a46642fa619cd591aaa353421c8c19201237de61d8c4119cd303e3b184491f6232a464a8c9d1b4e3ef274fcd071c0a42f46da91d50ec611247d88e9f22e23ed464b8c9f181d46ce7648f1f2236413c8d9513f9a7a43fa8dfc8c3237d2e6e06a8b9a9e03343454e8f0e981f19f47d19218a2e3381485e8db5188e3ef2799cfe51e654c567508db508920e6430a916d1f862c6c7198f58a4f332144589278a02f1ac48c750598b0e3c4c82c8f64a4f338c493c91b6a3ab1d8c2248fb123aa3ef46518ca71f024acc7ee8fb50cf93f7e7da867ca5674acc5cf8be6a3ab47547d0901d1f6a19f274fc76308923ec47da867d172e381485e8db52606373c81a8e9f19063f7c5e48bc3203a3ef47d08c9f1946329c6dd8fd71d9a4acc6db90171d062aac83c930117f63f0280bc7631b9e381485e8db52606) (ReplayFast.packedGroup 6 0x305c919523f9e6e00446d9c8dd1f6d48367a188ef2029444e6818dcaa22f1d8c2248fb11f6a19f485d906916ce47f480390b91f4235fc63091a1256636dc96c91171d06444c66f923d244227047b38bfb1f8239647ca800b1ff63d32889c76308923ec47da867d217641a45b391fd222e401c6bf8c6123424acc6db92d9222647ec6408e8317f64c0496851139ece27049248f471f212f0646e8f689f7f06ac729930aa22f401c85c8fa11afe31848d092b31b6e2f3c7c992d9222e48f47df92211f223c9460c8ce119be37ac85c8e05176e4c745fd8fc104ea39645e08e591e4a357c6a78c1924423e446ad8ce119be37ac7028bb7263a41d4156800b20ce4b04889917725f21ae46f383e524652f0692185e7221a214c97c9177035647841eb8f37209e2e0c889906725813efe5fe8f66a22f401c6bf8c6123424acc6db92d923f632045fe8f6701aa2fec98092d0a22706ac8208c631cfe27dc7578f4316a2140460e84a510a6444c88b900d17823efa998d00723f64cc464080d526022fec968533197fa3d9a93dc8dd24f64a0296cd2d926624b6490690bd1b6a2f247de8f2518324b12906d2d91786416c7c88bc917aa4c747028d7f18c23e4c96990071f7a337c6718d5f19c2353c6ad9119241a42e49598fa11b6e36cc96c900725a644645ff920c9b6730147e086b11b66397c62b83d71e6e3e7c5c1827f1cf60a5481e812b247e3a0c98b9324a47f3a046bf8c61256636dc8038bb91efe30245a18f67201a48fc7784db38d62338c66f8bc31b662f247928e0517722f548fe870f18123d9c72c932324be490c79b9293231e2bd463292c104fe3e348335331a66242f46da8c0f23a94cc66bf8c6125a63e0488c92b29f533ea429e532f8272426a996c13919f94cae0c089071ec94c8e72c93091e6e497a875cdef1772081c5be90eaa5b3311c96c90bd1b6a3adc7de8c19258943068608b669d13302483c532996363112993c50114ca331a824d0bd1f863ec48248faea5b338146bf8c611f2646849598f811b6e2e5c5db92d9255a401c85c8bcf1f7a4c9c66f8ce31abe32546708d4f1ab648847c88bff26520a6c2f38c051f82397c35892d507ae3cdc7cf8b8304fe39ec6368e890d624b547fd89471e6e279451b8e5f1d022edc806910d1de237d491f8f591e5609146ec4e8996863dfc6048e8326494ca67c98fbd1e4a381498e9243265235fc63092b31f02401c85c92211abe353c7c88d5b19c2338c66f8e81176e36dc72d8e891cb606046718cdf14b604ac960903d14f2241c833829500162e0c8a88dd504fe31cc7b24e89980a3f0474486b1247e41d41eb8ef100163e7c8068f9504fe2d0c991532998123d9a993cd7f18c246849598f81172e4ab496c93271afe31848d092b31f022e5c5ff92aca64f46846bf8c612566401c6db8f93264e3d148fd92e1180a4b42993cc091ecd4c967ca8f66a6473a0c73d8f7ea02b135c6e990151dff00b486a50759ff641d47af802d22b545267ca800b17063fec83a8f5f005a4522919cc3b1882306491950578d624b547b684d707ae1fac2d892dd005e415a808cd7f18c246849598db7200e3e4c8088c091ecd49ce6428e31154e49cc77f5011a3f63d149708c0525a140365db800d1be6443293ccaf124f13fd683a8dcaa4f3241c93c51a1a232401c96d52d998c235fc5cb900721724b647d08bcf1d3e4acc9568db723422e5c74f8bff255946867a28c0523423e447e08ff5247a182c9888c091ecd3fd680391a11e8e3e42988cc9519be1ac46f58e05176e3964988925f22ee3cdc97c930b0d72490c94bc5e71bcd2efe60e8c5b1a1a09a47068bbea34338148038c051e8a35fc6308e9f256636dc5e78f931bd62edc5cc922120b64adc968860b0d62468471c8c851cca3ef46f58bb71686019488691611d1e179c00692f924863bc47bc858f154e38d4729918f0fd63fec87b8ee9216e35148828e791bc146865fa8c09181a3d9c8d08e591c7232147328fbd17323a3c5be85e7001a464c9218ef10a923c5c5538e35207a1fac7b68f371ff635142d890f71dd242dc26b90dd20ae39e494b51a1a2c6379c59480150d724be47bc91a10522396471c8c851cca163c78b91dd0fd63db479b8ffb195a42dc26b8b831a8a44148cb81910d2e30647fa900d1c32310480851a1a4860a6c8c98be5185230742c98ab1118630ec8d053218fd63cdc7fd90b71a8a4372806c60b215a3c3c7508be520ae3a647bf4de1997e4a5e6df869b1fc93a7e803911925b52f3e85c8fa1179e48f495551df9fc6381298ecc4718663ef46da90bd1afe318498e8f4523be32748038f5d1e8e3e448bc8ecd256636dc74f8bff255a4a5c6cb8bfb1d894a5e6238c331f7a36d485e90071eba3b348ae8bff255a35fc63092b31f0232747a38e05220e49349218bfd17f63d9c94b8ec49d3f311c6198fbd1b6a42f46bf8c611d9a4acc6db8f81200e3d747a291711d3e2ffc9568de117fa3d9a74fd171193a311c6198fbd1b6a42f48038f471afe318476692b31f0238147ae9107249a490c5ff92ad1d3e05445fe8f669d3f2fec76292bf17fa3d9a8efd1df1aae3a7a8efd31b1d3d365e11e858700ce124c72f92b50d623d3466783d71f3e37346bc8694a52f054495f4de1904e08f42c38e051cb63c4c5c18dd51e5638cc9028ef0a15f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32046cd4f85a47e2f3c7c9876308923ec47da930305762ff483c533196b229ac88152d99f261d8c2248fb11f6a19f496c8da71f7a36ec80e8bfb1f814b6633e8c971f7a2f4480e8bfb1f81431e6d58fa31fad3ea674990bd1f863ea48244bcf8ec611247d88fb50cfa3e4c7ee8b9717fe4ab291fcf93247e1d8c2248fb11f264c0c8038e05258a325c7da867d203a3e8490c924d1f5e36ec6ae8d591a9a33cc6778bcf172e3f746518fe317f63f04863933125b148fe6238fbca66338e43438c5319ca3c5c72c91dd0fd60f5c7b68f371ff64724774911b09ae001457b801117062f047c580ed09ce330c4e9933121e638dc869891f1ce639a483783251b594cc685786531cea41ac7d39085153e14cc83750c7972e3e4c3b184491f623ed433e8fdd194640746dd92c51c0a2edc9819007179e325c6778cf31f223e8490c924d1f5e3f8c5fd8fc10d6223743438e8317fa41e478b8e590fd60f5c77490c6a15f3ba435888dd0d0e44ac95d91031b2200b454f917f1f4e33644668fb6a18f44a48278deb04be112487092271d1e3e9c8638ea10d36194c7068c1d1d923c7c73f92bb215d4b665fe9078a18f3c3c6868f011cfe3a848b68fa711de3ba48634bcf8ec611247d88fb50cfa3f745cb8bff25593e4e6da90bd25a6401c6bf8c611d3e4acc6db91fb0ec611247d88fb50cfa42ec8348b671f262f3c8fe8e3125b23204413833b266236d485e900725a647ec6bf8c611d3e4acc6db876308923ec47da867d217641a45b38bcf23fa4b6419d8c81256a2fec96853319e8a237495a9099230a4b443f2801108d637549988e31247d4cc66018f66a21f443c32452d99b6a42f496990070ec611247d88fb50cfa42ec8348b67179e47f46bf8c611d3e4acc6db8b97255a4b646da90bd1d3e2e5c5ff92aca5b34b647a291fb1b6a42f47c992e1180a4b4296ccc091ecd4a9e3f592a726412f3e6da90bd25a6401c5e78f251afe318474f92b31b6e47ec7028b97258a097c98e8deb249a490c96c92ad19021a1c9988f450af223747db87e5171200447cf911d224e3cdc7c280d525be48147784f859ece38447c28db5217a3d9c7088f450af24b4c74f90071afe31849598db70d0e47ec64088dd1f6e004479b8b891dd21f94893911d1f3e37ac7328bcf1e4a097c7418cb1195a131c60192d10d6246ac7df8be11f06186c0dd802d155e372c8818eab25ba39fc7708ea1022a400c7784f85a5be300c77892d10d623efc5f092831f06186c0dd88b1155e372c7558185022a4b7473f8ee0a66336d485e92d31d3e401c5e78e05258a49349218b9725b24ab49698d7f18c23a7c95993311b6d4b666da90bd1afe31849698e9f256636dc80391fb197a3bc496c8bff1e8a301496f92d10fd63c5c6048f66a5b337ac5db90e11d1e4b4c80391fb1c6a39946bf8c611d3e4acc6db8f93196232bc60292d11c7230247b38f999cb23c5c3f5932121ee3ba473c8f98a58b4b1460c92d8a58b37048ea8db5217a35fc63091a1264937066528ca1181e37047c05325a5663e026e0cdb5256642f488c4dc59b82371296cd2d917923c9499292c51f794c9696c8bc91e4a36d485e932525a5476e13a86b11cb2476a96ccc4725b242f46da8c191d6e4b147de4ef991ba320c413909903f6457c7d680111fc237545c48f311dfa35746ac8d4d0af23be46618d5d1ab234dc7c286fb21aa136442d8da49df31d6477c8f6521aa31d435f8dd2a0f7209c483907aa4e343cc6ae8d591a9a33d46788da3198633f463a80bd246e3d946cc8e4d1c661dcc737917ea0f703b483d92711781328e3b184491f6231ac6d38fbd1946329c943d2b31b6d42fe7fe9314a4673edc77fc0111dfa3cdc5f081bb1dfd4a5e6f58bb7252d497e6988d2d013148fe7cf8e5b1e5631cc77d8da122613bee6988d2d08f54b668038bcf25b24c9479252d9a5b23bec7a28d7f18c246849598db7200e48fc92f8c1919064c0496888dd23f62f3c7928c071906305c6208da1246642fc8098d3d08d64a1c815525f9ece48fc96c8d7f18c246849598db7200e3bec46e91fb1cca3d146418f9318064b4413a91ab1b36426472387e5230a11ac6d09130a62f23747a28c831c7209d4358827f0b363e7c87f87e5147a3eda943c1910ede49ac84b91c71712445e7269050a47f4b6480391fb01aa3d9c8d08efb179e35fc63092b31b6e306479292d91e8a300c96886b104ea320c60b8c411b4242fc8098c0b20561dbc772923f222e3b1a8d5cd2d1a6238e435890b70b3611ea916c6b104ea2374641876f1dca3d2491f87e517c20aa4837511785522f8277dd007179e3c9499292d91afe31848d092b31b6e3bec88b52319bea36448804efba00e47ec19d8c81256a2fec96851499cb24522638cf6d1e6e40540088c711f6d48362f08ee0a383138c8e050f19cb2490c83a800b232e1eb415686c11d063ef48788c8302c6138c6f286b10d2a4834631917711b6178477084a51df640f4918922d213646ac80a50f19cb23a0c8e08fb71cb241d41568e7b18da31c4637831520824c2481e91771eda0bd446d85e1202a43c47509286a3571ce48354efb818e0bd477d4c63a082318c63a89f71a46405451091aaa41b3a845a8920ca38338e42bc876b09ce114c7a686b10fd60f5c79b90ff1f3e449c8e0869519ee3aaa992cd5b1a9e) (ReplayFast.packedGroup 6 0x4b2458d8c751d42427c8b6909b093237248124c9788923a643d48471204a3e9c750819518b609a48b64e418ec611247d88fb50cfa3e4c7ee8b971f564ab4651923f1c0a4b1498190071d1230546dd901d11ba33cc6778f451906209c85e931d057641e4720876308923ec47da8f9326063a2433e8fdd172e3eac95682bb20f2328c91f8e05258a401c60a8dbb203a23747a28c83104e15e47db80111e6e300c7e086b11e4139067d78c031f82397c3588f4d0fd60f5c79b8fed1dd23e7c827911d223e449c0088fb70f5211c48128e411d321b447418c971d6e2a5c92e90c7258218542af8e1c9c833f0c7198fa71b7e00bc0ca8e4122564bbc8d38aaf1a4e421c7c14c159e8a320c5cb8fdd1946209c85e8bb705ba1d8c2248fb11f7a30546088da7233e38c446e9099230a0044345836f154e37547f08fc3001a37cc6ce8dd71d424ba47d74fab9d1248fc7a28f932606401c85e8b970ec611247d88fb50cfa3f746518e05176e4b14079931d1f564ca451b8e5f254e33c467a8d4d0d622ef41eb8f6d1e6e3fec7868af71706251c6228e05258a1d8c2248fb11f6a19f47c99303200e48fc744931d1f564ca45cb8fdd19464a9c51b8cf319de397c7a292051f5131167d7829b0bce375c9028df51f8648dc8548153048a2c6c6368c751d4245b462d8c0904d241e48128f8b21360e3c66152a79cbe28dc71c8f450ec611247d88fbd1b4e39947188c850d624a9c5de5329988e3ef46dd901d180a3f02939d2df033a06049398e4920993eae7a290bd172e19f47ee8ca326063adc5db80f310161d8c2248fb11d063eac51b8e5f2652325c6778cf119e633d4358918f0fd60f5c7fd8fed1dd23c344a38c451f56397c5cb867d1fba328c51b86b1231e0f5c7e287eb1dd235746ac8cf319e233bc64b8e83217a4c0c75b8b99152e1d8c2248e9320ae4124812925d0256431c604907914f24c9c9604c459f5e0a6c2f38dd71efe48146f78e7b1f86302486390790a9229e481292c1262a316c74890c9213600bc2388fa6a6534c0c3b184491f623ef46d38751181241e2993c2f50abe4c9c663916d1d424ca27d5c67d1f5619f45e8901d180a3f027d5cfbd1b7640746028fc09d1348fc7a28b971f261d8c2248fb11f6a19f47ee8ca32606401c962931d1c0a3a246418fab247e3d1470292c50ec611247d88fb51f264c0c8038e8919062e5c33e8fdd1946311413a928304ea3d146418b991b4e47c4732924d1f5e2374358857923563edc5c480111e6e2f840dd802d1b423662941cfbd192e35646ae901d1f42486446e86b1249a48cc7d74fab9f5609d49418c971ab2357480e8fa124322374358924d21323bfc7d75283972e3f746518fab04ea3d1464190bd1d6e0b743b184491f623ef460a8c111b4e47c4732924d1f5e2374358857925e246ac94187e511622a9c23591311f86444c00681151b393eae7a28c83172e3f746518bb71732097c3b184491f623eac7a28c83217a3ec46d391f1249a3ebc34392f1240a4bb45c44fab9f7a325c6778cf319ea35646ae8dbb203a3e847e0921911ba38546f5924d240a43847d78e8f0d0e15e497887e517123cc477488ff1f5634ec7508d9920e639fc95d52338af248ca622ce831e8a2e5c33e8fdd19464c0c12f876308923ec4622867d17a22e6c80e907918063f02622cfbd192e33bc6788cf31b7640747d08fc1243238546f5924d240a3c3c7808d0d1f5e39fc8b68ea1188a33b47d54e899e8a2e5c33e8fdd19464c0c12f876308923ec49568e890cfa3f745cb92ad1e8a328c981825f0ec611247d88e831f32325c6dd8f91203a3e8490c8deb249a44547d790c7180a4be46048fc11d924c8c83c4f999e8a42f45cb867d1fba328c981876308923ec47de8bd11b4e47c480e8e65195a3214658924d197a3ebc7e182e7180a30247e090791c723e62744ce891f7a325c6dd8f91203a3e8490c8deb249a44547d790c70c16301497c8c091f823b2483c858f23b93a267a290bd0cfa3ec45e88da723e240749268cbd1f5e3f0c96f87eb180a3f042c786b123c23a22991c6b105224c8a91fc76308923ec47da867d1f263f745cb8ca32606401c85e92c501e648fc5e7882725b2397c7c28dcb1ab235748018f4d0fd63cdc7fd90f30022251c5e08cd5259203b412d8fc3244a39bc7d7902524e2209c72f88dd0d623d343f58fed256a33641eb904f22523fec4a392391e6e00445e08e9917063a048ed8fd911821a943c88fff1eca393458d8c7522da46bc0d782691dde3aa48bf8ca6a4e32ff483c4cd58ec611247d88f9326064b1491f8bcf25b23e145cb8fb50cfa3f746518dcb200633545fe9078a4731e0c72a8f652192393471f90872472349c8bf910299ab209c72f8f4d1e6e00445e08ffb128e2e0c7b68af707c20f5c8948f0d256a335466c87eb0d6223746ae8d591a9a38e46299303200e42f43b184491f623ed433e8fdd1c0a2e6498e91dd23b63f648e488c124e2397c7a68f3717063f6441391dd00222f047fd89471eda2bdc00284d707ae44a43f590f3209a139c66189d30eb23d948548b1b18ea39346d690851cd233dc81352719f5e49c449c837b20564ccc5db84ef0abe3d5a999cfc31c663cac8808b1b18ea36448d78ca6a0574b0475b4ca7a25e41ba801cfe31c09372e72f88270ec611247d88fbd1b4e)) (q (ReplayFast.packedGroup 6 0x1f9400881fb1f3e3cdc6f38c9b19324acc6db85290d0e3d1464185791f6e07ec78187e51f3e3c947028c9d193e06840a8929d1e5a497c76791071c0e4c4c960859d1b4235826f3cf6718063b143588efb17c206ec0168da11a1d4bf67f992fd0bce320c6f78529176e06848b18de70d7243b498852fd9ece300c7628275255e441c9248e11252e4a4c66f86b91d4648bc7808ea11e864b042ae835525f943b664e8f4723b63b140a881a1190614a49558f25193e385487692c106aa30dc84b8f4303f60ffc781907325022e047bc5311a622441a989cdef176e43b4049916122c634347808e8f1d424c4c7a14cdf976e09e457a9292981f3e4c64e90071e8e4ac464d8c991d3e4acc6db8bfd17f63d9c76291db834205448ed50ed81262bd48764da79f2632748038c8f256e3d1c7c85311904e4bca957c23d25694ac67c98c9d1d3e401c64d8c99256636dc95892af1e8e4c446028c091b4e3b12988cf93193a401c9888f471f2245e495892af1bde326c64c8e9f256636dc60784931e8a4c0c6da92ab1e4a38145db8b9517ae323c64f931d19be441c8758c0518123b147b38e5903422eb40d08e59193632649598db70d6237bc2498f25176e2e5c64e8c9f0b1e4afc9848cb712061fac1eb8f371f3e449c95d912b25ba2e0c77d8aaf11de465c7558f431d660644882911315ea2d446e24bad9fe6179c94b9293221a19dc35c8af5070a2d0c4b38f7f175a2efc1ff8f43045e30d49604da7a0aa3d9a988cf93193a401c64792b71e8e3e4288ccf4122f148866f590e0981f3e4c9588bff255d329672c8f9524ea002c6398ffb23c1337e8bc92b70e1e441a7c9cdc11f26337c6528ca1181e48846da90bd2232401c95990b91b6e4c447a28da71ab64c145fd8fc123b62ff47b34d5b9e8a303c6da90bd22322e5c5ff92ac9b4f4c447a28f93181e36d485e9007217232946509119256636dc3b184491f6232546d392211ab6357c66f8fb50cfa42ec8348b67258a38148fe924d24862fec7e091a11f26303c6da90bd26223d148888e8326223e4c6528ca1181e36d485e9119256636dc5cb8e05258a401c85c8fa11e8a1d8c2248fb11f6a19f485d906916ce47f45ff92ad11ba488464a8da717f63f04358924d2486163c6ad8d4f19c233746af8ce319be072c78b8e590fd60f5c7b68f3721f2446c7cf904f225200445c191890d2a465c8e08c63247a3e4c6078db5217a1d8c2248fb11f6a19f485d906916ce47f49108f91200e32946509119256636dc64a8da71c0a4b14926924321724c447a28bfb1f82163c66f8ce11ab63c5c7b68e5907ae413c8948d5f0d62338c5cb8bff255a23747cf86951e6e2e0c8cb8cdd1a9e470463191771c1a004478687eb21ea072c6f58f2519524c7487892c0a47b48f492e8ef1215e44ac80a869b20d544465fe8f66a34345245fe8f669b8337048ea8db5217a35fc6308f8123424aca857d0f718ea23bc7f290aea6233e4c6078db5217a401c85c8ca5194244649598db7244233746718cdf172e3814988911118e23e4c6078db5217a401c85c9221258a4c448888ca5194244649598db719be31bc6078db5217a401c85c9221194a328488c92b31b6e338c66f8e05176e202c7418c051f821ac462b83d71f3e09fc73d8295207a04ac7bf4c6f980a3f0472f86b118ae3cdc5c18f9518123d9a638d2ad104e320c98b88dd25e63f046018f66a22332946508db5217a44649598db7200e42e49108cdf2222320c5fd8fc1260a31c472f88271f2a4bcc0058c6f194531c65fe8f66a60b0aec5fe8f6699473fec79051119b6a42f488c8b9717fe4ab2988cf93194a32846078db5217a44649598db7200e1d8c2248fb1192a369c7928ce319be3ed433e90bb20d22d9c7028bb7172e4b140b6931d23fa37ac9269243262236d485e9007217232946509119256636dc9108b9717fe4ab464191111b6a42f488c8b97200e42e47d08bff255a329465092b31b6e37ac9108f911ab6353c66e8d5f19c6337c7418bfb1f82328c7418579194a328488c92b31b6e1a1c64190071ab633846af8cdf04be2ff47b381cb1cb241d4156800b0682465c9828c6d18de463c8208c7122ee3a8490653059c7215e46418d4f19ba338c7db8f1d17124c146614ca3a47a464492e8ef1194638e42bc86871906072c72c8ff520ea1fac638800b068243fc32992ff232d328e5fe8f66a2232fec7e0930117fa3d9a988d3111cfa320c343857911ba44447db87e5002243847cf8fe11d1e09fc7428c771fba3b02988cc0f1b6a42f480390b924421d8c2248fb11f6a19f485d906916ce47f47d08ca5194244649598db71f2232546d38e05172e4ab488a923d180a182c7e08c0926223d9a7eecea91f114836706920c9f271d8c2248fb11f6a19f47028bb7172e4b140798775263a3e4c9818fdd200e328c85e923f1e8a3a247d592ad104e320c60a8cef19e233cc67a8dbb1f22407446e8e41256a42647e087e5171200440fd8f0d1dd237547818c971d122e5c7c9876308923ec47da867d1fba328c7d592ad104e48fc70292c52606401c60a8dbb203a23747a28c831c8242640fd8f03256a3f046788cef20f63be47ec8c0320f1325e7d785e71bae380c6fa8dfd1bfe37cc72a8fc31d92325c5fa8c0320f2396c7ca8f2b1d1639fc79e86ab1bf23adc2248f2b2152) (ReplayFast.packedGroup 6 0x40047f28fa6a55b36c49564ff99d9a374c7c8917897cf33147844d559cb235548cb4eeba0b645e464d8c991d9a2e747758be723b636da85dcbcd17862f2c8bc92b71d9a3bac9808c6a9953459c6818d84a3f74b4c80391fa9b3f10e46cf4f7d96ce41a668390691efa32a42248fb121763fe47be931b1b8d3fe67be8ff91edd42ee7ef90ba99534c6c3488ff919523c2298dcd5726352e765ce8b99168a2e7c7175037a55630ec6209036a55730646d08d9f201210e26cfcc171a0a367c7b950c19a7633e46428c9321ea3cc43f782390dbe3a526cbcd751e094ace81a8db117fe4ab28b1cd7f18c24c92927c3250b1e4c240dd924ea2bb2fec81a51e7978e2f348f391d89ba73d1c7da90789b5b36b45148dd2a2e345748b850e39ef6459c712ccf71b092ee65dc8def1bad30c66188e24a4fb18b454b8eb324fa49827c0c21f14563c9a6e0cc830aba0d5484b4db589322ac460e8ba91e4d3b9e73a8ee6a4fb387c6c7927d1d754c36640930ca2df3164766916f17864ada7b9cd071ee53ef64838e8116423ffa6aacf8d0d294b3672d92cd16423fec4a3904ca117320c2bc908a9f2735446a982c71b4a258c42d91029ee73dcc7c98d55188e3ef285fd0bf25a93dce7c98f731b6a42f46bf8c611b822f5c7c08f931aae36d485e8e9f200e2e5c87192ad22c63d9c6e08d7f18c24acc6db8d971f26355c6da90bd1d3e401c8608b9721c64ab47a28c8322c63d9c6e080671afe31849598db709264aac7928e0517322f5c6a88d531aaa4c746f58e1118064b8c13a86b124663fcc94b86b921ca2aac66f8f011e864b042ae8c369b2f44646cb8c0325c53e067c092b3200e2d147ae922b178a377c85950e39b6a42f48b18c091ecd458e7c98d571b6a42f474f9007218235fc63092b31b6e37042498f45255638145db8b99172e2f5c98e91631f26355c6da90bd1d3e401c8608dc11afe31849598db71c0a4c748718bd31aae019c85e8d7f18c24acc6db849325563c945db870f180a4b8c72c93031fe64a4c57a92c10aa232925e9d11920aa301497150e39b6a42f46e08c8f256e4aa47c85163a55a320c0a891652132209c34391191fe637ac2f3929722c6438c35c90ed17a545960a8806709261f940fd8f9f1e063b3c6b88d6f22ca3732652c903194a319c93a50c19b6a42f48608bfd1ecd43067c98d571b6a42f474f8b9717fe4ab46bf8c61256636dc8038dc117f6476c971cf471d89446688c91069b8336d485e8dc11f26355c8038e9f172e4b8c95690c1221a4b447a28f931aae401c96991fb1afe318474f92b31b6e4c045fe8f66a56b320495a510da1822fec7a25045a502394482251fd9baa39527bfcc81104e0cec8c250c19b823e4c6ab8db5217a4b4c80391fb1d3e2e5c97192ad190235fc63092b31b6e43046a88d53263a38147bf8f931aae36d485e8dc11d3e2e5c97192ad200e35fc63092b31b6e4b4c8fd90c11c0a47f47028dc11b6a44348ef8ff30bce3e4c6ab90bd1d3e2e5c97192ad200e35fc63092b31b6e4b4c8fd8bb7173237ac94b91630d72300c70a8d571b6a42f480392ab1ece404477888c3215a439a8fed1fd104e4c7c6018f669eff4b447bf8db5190242f46bf8c611d3e4acc6db900711ba09d435892331fe64c047b392ab1e4a37ac94b86b9201a366c84c8e471712414496f88b11de2230c7ee922e9eff47f495ac33b25693f760c292c0a01b3a0c263922f15624b02980cc8101aa4c02808c5ab01aa23746408e35154e4b7c8c2859b0fbe31a45578d6f2329477e7c98d571b6a42f46e08e9f172e4b8c95690071afe31849598db725a647ec8608e050d0e477c7c98d571b6a42f46e08e9f172e4b8c95690071afe31849598db725a647ec7028e1520221a1c46e8c810af23edc0fd8f0300223f843f28f9f171203542d5902f25be46547238ef11ade41448068aaf06de059c7428c771fba2fba808cc031ecd477e8fe931f18063d9a886cfe31c094b8e9718bff1e894b8e7c98d571b6a42f4969900721824b8c8fe8d7f18c23a7c9598db7221a30247b3510d9aae47ec6aa92e1180a4b42971ce051b8236d49718ff30bce42f46bf8c611f26355c74f92b31b6e401c5db8b99172e4b4c6f59297221a2d0c8ef8c0525a2404435886b90536355c95585ab1cb243946ab92ab1aaa182c97c8f7f1ef239ec2a48be5207a30744c483ff155e3d0c49f80b513ee40ec7f5501198123d9a971d2e317fe3d12971cdb5217a3e4c6ab92d32182381497191fd1fc64042971cdb5217a3e4c6ab900725c63d1c7c852e3a0b637046f58db5217a35fc6308f931aae3a7c9598db7200e38145db8fe3180a4b4497186b10c16355c2d58f171cb24c0c1eb8f371cf631b414a904f170640f48cb8d6d02563fac7bf8f7900ca458497c52e398123d9a981c6b10b563c5c72c83d71e6e3e7c5c18aaf1ade465a7c9cf93193a4c0c97190bd23aa36d2971cf931932326c9818f812566327480392da993f393479553039f264c0c85e8db5193e311c7de5031834240c472d92e29b4f39dc8bf52b192363bca981ce05176e3e4c5eb8c99193a326c64f931d200e4aac9818f251b6a3a7c9598db7256214a46d38def1e8e3e448bc8c0f1e8a320c97e92b11f26327474f9007181e3d146418da71e8e3e448bc8c9b19324acc6db852925564c7434385791f6e))) (q (q (ReplayFast.packedGroup 6 0x33ae6828cea9ef73dec7b951479a0a451a7bbcd051eed459e8b38f729f6b34147da50d59a0a4352837cd0520dd440e6829102a2b734148ad4d0f9a0a343a862cd0521893e3e7c78f729c5334147144fc99a0a3f2287dcd0521f5401e68290069ecf34147b351cd9a7a4732873c1a112064652778d02313b64162808ce35020e46128efd1c92201423e13a930ca157272c8554f7f9d9a4ab446e8ecd220e3dfc95652919c624b545789290a46b28dc91a52af99064aba76dc27505523d2476d90389b83320c249903506aa37042ae87e5171207ec6cd91211e1a3cc47218a0519b63a542dd87b1028e373463a8f2e9c9b163c5f04cbb953e45fa6d3cd3d0df6369a76cc1691a6e0b1c6d250dfa1be42c476c9089197615447268e751e56423a968c8910aba2f02995c58726554436684921ca4eb38ec93a5307a06a23041fe93071e214b0669d8e73258141761638c5d20ba3c4293ac7df17e243b66438c8b220132968aa914d04721fbc36f8e94976305a45d852939a0a41fc3ef8f12a3cb323c3a88e5b1c624a048f24bd39a76364476551399a0a44e2952cc9b1b5236da859c76f19064804058909102923d2289ccc93192244e280fc607203d377e68290bd168a377c81a8d8724420f947dc4ddf88923ec460290351f9e45449268c091f5e30346ef858f1d8a374c6d090b31a0a2d147d88fb50cfa182c6f58f45206a202c12f922125f22df478f8ec923260e4c95250b3a3d23f6a6efc60b168a3d1481a880b24423a3c5be8bf923263a842a49025027216c47b052a59cf615249528aaea64b161c8184c479bde09e48c84fb9988e3ee28f4cc19188230ec8f44d879b0e45ca907cf45206a45e47ea8ecd220e44549564f9da2f644248838f9d264a483a6abcdaf221231aa90fcbc51796486a804cc19201145be6828dd29d87341483f86871781317e2ae84c7243947fe8ff8f72a0d334147da4cc9a55a33248348c5518be36a476152db82723d82650cc99192232847d1cfa31991474e3eb81a518fe3a5a6c4cd892555406671d8cfb19f21f940fd91311cce39dc80c521ba3b231ac6d58fd71a13326c64c928698733d1481a88bb16fa36f261fcc3f1872352c6848ebea4772d148ec932518d648ea973cd051c6233ac97391f2a0273b349564fd1a2124ab282fc93120bd4c6e7f0931b0a863f428b8cb45264a31ac90e4d499832305c61d8c411a9245c2992cc9b19324c926a4cd471a92404c8044c3397fe4ab28e5ce17013642b26f2cf5117c137ee5f391bd987a310c6734db38d0e36ca7e6cd3503223bca608d0f51e623a5447f4de193de0b946f04c13982630446ee4cc5982e33126f8c8771be240b2662cf7319ee33147c74d039a02340c26c91051a6a06447885057946e2e7482b4c378aba14a461b51f99e8a397c8fc524f92aa493a822c291208940c632790309ea73a0474e8f529b3709d46cd4eed9cfa3ab47765247871e491a951ce2103ba4a8a94dce5f25354b2e7e692ca99c333846fd91bca39f33848e74e9b991a341474d51c9991633848e44c7f9a5e31fc6f24e959a5e31fc74a4e57956230727f8ce571fe13fde7438ff6a62f4c5c81a4cd78816335a831ce3120c546166409184a0bf1dbc82f530d86aa4c328b4ce7322d13dfe7188f7e9a7f34fc61991caa633320498c50598c9e4162970cc9518664b82978cc8325e1424e15d9092a347031c8d14bf98c162fe294fcdf1253d337e39f8cdea233486c88c5221975e488293bc83524ed3e767ce91d2a423484496d521da2de48727cecf9d1739484e6d892129bef37dc9554c6b9b6231aa62cc73f173d389641590e89993332476650419912322c8204fb99e1238947dc512d9ee633e4680912ca413331478451719ee616e48b88ebb0d22402467d8f8ea17342e49048fc118b2487c9714c4998924adc80e8fc098932f0c80e8fc120b53dce6828f72a4d73dd47b250df93c61d2486f4f9da2122f145e59175191e3e72836ce5320d9471e93591c69b3f0684641872d25e53df65908ff2a0bf34dc82f4d69a096231441a8d689e0330bc7804be798662f9a8b9cc3317cd4c866199320a0d341a48b952b99efa4ae2662cc3319893eee6198c471f753ee66198fb89fb73f6c6cf4d879b0e367a655cc331955432e61990ca9f3b41a47ce4d619866358286ccc3321b1437661990dca1b730cc86d5131986644c2882cc332209433661990cca1fb30cc87e4f0998663c228bacf7d22e940268048d9e9e6b30cc79a4dd7976e375a93fcd9f201249847ed927f1b05353e6a78c49203a355c83b4d4f9b02353c80e4c339a0a30ca903cb85240d48ae53190fe9ebb29e47ef52c18df645fa8c1cd9123054c3e7308e73261d4ac669b92b0a52b386451d9294a03f396c80f4f438522465a780ce21064e0f946fc50e587ca439266fcbfb206a2edc6eb8e03173d43965fd9034a52f37ac8704c2b83963e2a713ce271856265409d8df89fe7397c8c6525b9be6003492d5233a49a3eba92dce231396496a98ec7872319381666786949e4b425c6328db89a3b3d3c68e8f5a973f07749504f698576209c7b44e2fa32e0ff48c551698b8a398c7ad503984ea1ac45f04c3398663dcc81c916918663dcc3488cf7182e3e3a905cc2b1c42482a7efce5d0f223e2a7b7cd3520a5371e73987f523061fa47ad531ba282) (ReplayFast.packedGroup 6 0x19f493252939a0e4a4c6a48a9709263c4c00590a720462e0c6ea8d8d1ed2276c74c8ea11cfa2d145cc8b971d4a2f5c7408e8d1f76304c68392931e262e0c6ea8d8d23da1d6481184930016429c7b489db1f76209c6cf8d49152e193c84c8cd91d323a842c390311cfa41948a1915720520f2c5eb8e5b1d023a34759906321be2f2461e8c4324b246f47a58ae70aae368c89e8ead2015437e75981a11e12124c86f4c139b1e304c671910f1e95437e6c28dfb03a618bc5de90de99c7363c5ee8ddc9be342f47d88fc3244a45ac7118df0a0eb341c6298c511cb241d465fc00b1f16439c65f4ebb9a96354c75e8eba99bb0e5c35a912aa22311cc32d882e98333ed433e4d519a8e354475f4ce79a6e1dbc77952ab99ce4aaa8ded1bd255537ee6fd92aa9ad330646b4527f983249fa6a7cd4f255549f6955809d032249f283bd077255546668cc92aaa4d330649345261a4c24aaa937cc1924dd3afe60c8ebe9b0336049554ebb9d764aaa825cc19209547ae8f592aa9b0730646c15255812649528d0ce711a7a14148e24cbf90e2432a662c697232d3d0e7288f42a157388c8554eb98e0a3ae449b8d8ea10b40f472e8b8320ca42128f6d2ab23da33146c28f0898ab31548bc8ecd197d490e71c90d0a50f1a1c97850bb8af242727b9cf7323fe34048824eeba1763baa63ecc7d18f609fa630caa7236935fe6bf8c611d3e4a1a962cf45154e3dfa5d6ca5b23253ff67fe8bac9abf3db426b8f62a60b01f48bf4d5ba5ae4ad47fd9170986b1d447c54bbf980a4ab26e2ce6302a63d6a840cf871b6d3cce77490f71e663f942bf9080a2273d640a48f6a9fcf465c65c8f8a997f2ffc956500981aa3e2a67dd1791d9a4436635910ca6231c248e652538522494a925d267231a1e1c6c94d459c62209c19d90a89e2b1e0c91b4bbd9a42347c8954fcb85763e2a688cd1124e931b62bc9092a147209c7188c811f16002c5c190a71baa428c63650eb9a6e302c7ed5265a03a4992673c09d0322339a737cdeb01b6024c5da90e8a2d345a43ac81531cdd3ad664d8c991c513e5e63e8c7921fd34662d591949747396498483fd232d45c66288c532195361e6c38fb9254633146c292ab23da3c225cacb9522f23b348b85013a2f2317c80950bfa03a2fec7e04bad98a631448f98f65256e161c6398fc121fa1fac8c75291990a22c49484e7b97fe39ec8b38bd11e1211247d88c55191e2d1482d9179175e325412f880b206a3d146049205175a22c485f91071bd64884305924d25f20f945d18b7d23263ebc7c78bf917ca3d9c8038ea11e1e4b8c7bc8e07052234627ffce5b1c62324464a8e651c721ac451b92d525ca3ffc7cb87eb07ae3fec8e78345001644047c58f291ac634fa7ffce811ffd42fe4588c851f623ed462a8c9515e241448da819d257e42f47e1824525ce397c72d907925c54afe64a92be9cf72f44784844918aa2d148bc8baf192a2ffc81a8f45181248145d68e7b154e2e8c7e19221217a4afc8834e7b98aa323c5a2905b116e202c5ff903514b6464c5f58f45190a30245e88f0922f2325454b8e7b1d6630e46c792211d42441c85f8eb51cb641448da819d25cd42fe2248fb11f6a42fa73dcb45175e2f447848c55191e416c45b880b17fe302481a8a5b23262fac73d8b45206a48147a28449152e34f423590eb21c23a3c61c8ba311763acc73c8e35198e3f2c7508bbc9cf715245f28e7b1e8a32142248fb11f6a45e464a8a971e2a35146428b4517a23c242248fb11f6a31548bc8c951d4225049258deb2621492e7d88b4521c2492c74783e517463ebc7c78f67200e33ec69d8d9125c6402465f8e59261e14f483b902918b9351661c922126213c567a28c85168a40d49028fb11f6a31548bc8c951cca2a5c079825f198e307445d91071e2a46e47b39079217a3ebc9718fc3204a316c8028e390d6246ac72f8a371d223aa496a92350fd60f5c7fd8f6d264243dc8288f9f128e35144c4802f1fce2abc8818d7721ad4afe7b3900725c24b8a5d6cdf51c6a2e8c8705311a20e46e485fcf6720f242f47d792e30d62397c51b90bea373323c75a91b89e2b31548bc9107191e32544f7853d1ff63c5475a907925ae4b8a5dec135197d43ae2358c8508923ec462a8b4522f232546fa8deb220e43ac23584491f621ac472f8a3725c22ef47b387eb1ff642f47d789471f864c5473c93111b1d43ae7628dd30ea2396c82891b5033a1f7c9738f8b1d423acc6c753119d664732989cd2321114a767fd800b232d379e06a921c97a701f45e952fd94f238b27e6ce5918ba3b546a14d359cf234d40b487091f9a3c648e24bf1a302281a68ccd911c763394833800b0fbe3fec7749101197e322c68a8d191ebe2fc28c2c6871c6a035446e91849867209c6194be399822f8c6ee50859eb635b48424c0f8da22bc466451d59ff63faa8fcc89123f1458641388dd190231b619d90989fd739846a1503d9cba3172799d0f71dd23cca917c3a31de53f7615484d91e21403672c8d3507463d7c7fd8f6d00160ce48cb88c11e2132a6740864f1d693dce6548f729dff341477f51e79a0a479a8fdcd0523f5438e8718f729ff334147fc4dd39a0a374a998cd05266148b6682922c9d3f341474f51499a0a452283acd0520e941566829054a5a7341496952a99a0a4aa283fcd0520fd)) (q (ReplayFast.packedGroup 6 0x33bc74450019a0e368495f8f411e8a320c7b38d7f200e237460192e31b36390c8d5922d20013d065fe8f66a4233d9c5fe8da11a0e3d9c95f8d7f200e48446058f451a62300c971922d1d1140067b38c0b1d114c5e7298f4ca423484495f90371afe23748038f67262e459c8008bfd1e8a0d547a050019ece35fc80386b118064b8a64fce49193d3d0673e8f4504fe320c7cf87e51e82470298bd2bf1afe23748038f6718163a2498b8bfd1ecd4c5e7a293171696361298bc27f1f3e1f947a4827518064b8a8fec82722c238c48fe8010a4233d9c5fe8d49257e3d9c81b9211206a311c8038d7f262e399495b8f471f214c5e98b8c0325c53d9e81b90011ecd4bce41392f2a24f449c95d92dd1d5540066839001257e35fc803911923f64c045fd92e2a233476c5fd92e2a0034afc6bf90072002476c9718c63180e3a22800cd491a0e4afc9089035176e401c8fd900122324a5c1f2912d1a0e484480392bf1afe47ec98092e3200244649698f471f223f547a280d519063a7c8538f250ede301c7444e9f9a923c6c6d09035176e4a5c1f2800b25023de492c91c71d3e436423f90e298c736840a88f45190623743b78c631e8a1dbc7228e430a52320c64e8151212e1f945c481fb22ca42dc78181a1226206448ca4c63a12e3b5c7964e9f8b3a438a8e3cda100163d147c58d191c92471c86c5001a63e3d1c7c852bfa57e40046838e9f18124ab2800d0011ecd4afe6838e9f17fe4ab2800cd071e8a40dc8038d7f20023a3495f8d071d3e301495652bfa5c64afc82a91faa00340dc6838e6d1e3648446bf8e9f2002401c95692e322324bfc6f58f471f2230f46318d071a9248448038f471f222f5c5cb920e98c7416c8fd8c55206a3d146048b7d1ece464c6318be51e1e38648a05211a422458a800cd071d3e301495652119a0e401c9084fe59c4a2ffc81a5141987631048f54e2398e2411c8168e2323d53bbe85785e71ddd37ee6a58d531bf53ff651b8e5f1ffa405a94acf1b1bd64a52712cd49175e2bd46f78e24a63f341c6d08f45206a33ec413931f0ea2396c8518e7d22f238c47408c9522c223747bf87e50022429c6b38f9f1baa43647958c731df54b1673c8c3b1b0146de8db8bd1241146de22491b71a0e36847a2875118c233ac8bc92df0fbe396c7408f8b258a303493f51b79a0e35247a28c851c6a2a9c3a891b72282396c63092df033a4b9c0ca8fe519d62d148008e8d1d3a40d478092a320924afa98ccfb91bc7341c6a48ca31b423d143a88c6119d62d142248fb11f6a19f47c88c851c6a2a9c8db91411cb64b7c0ce92e7032a3f9475090010fbe3a7464a9035203a3d1c80392e11f164a0485e90491f823acc7648d951bae301c6f1927e9b7f341c63790bd18d6396c7a28aa7206a38d46428751236e40048a08c6125be067497381951fca36fc2389319255a01f41228ea10fbe2f547ea8c171f723dec6ca88b714b614046c78eb3186933c66a48b45206a0034747924d217a3ec47e18faf1cea4612630cc851c6a31828c2cd071a9245e47668f451faa4adc64a8e35154e46146f08ddf255933be6838da11e8a321473291ab245948ce6a4923322d530565dc8d489f5739cc3dc92ea9aa3354475e4e899b4247a47ed4fa39a0e3e8a85ccd071926324487d52e3a5c6327485c4e379a0e321c71b8c9321f548fe7389088a5ff341c6a49211223248849564ff5990623741aa8fb6a41b35246838b4522f2441c6f590e099470f646a44c5793463522637ca971a9131c616e8d48a0d722646a4501589de3522857c0f31a9143c65888d48a2ef1dd46a4523d82da352278dc25f1a9139b64058d48996b321c6448f58a2b34c0463151538af232ca7a9d2671972465a8e7c1d316962aba8e0cd0722f233ec8098ecd1e4a4ab27eccc5318a240a472d8fd9186a193c6554cb3990636ca6c4c49303422aba726c6b11c99445e2358c851f16471c88b87dea38f34f4642846b238d462672e86971f1531966838ceb01aa002c9404cfb9a0e33ea631cc631b42341c3588b45173239645ea8c91192a38e47cf8c651b422d1472c8c951cca38e43f58ffb001644a48c491051b1242dc6428caf19663d1494091df1cea31547c88f47200e47049134c65a3c2488c9858c651a922d64535906f1a6234ac6a58d5320663bec1488c55239e3e447a39007217a37ec2248fb11f6a3ebc33e91ad1e3e40747d08f531cca42dc6428cb3244e39d48ef4f538fbe3d4c7328e751c6a434c8a99159190a32bc65a8e6d1f161dcc78d4f539f864b3c956924523b238347a94c6387ae488c5ac8a6b1d8d47066fd8448a3133fec0058e650d2e33146568f8aa2531c5c62e4cc59ff6002c3f58e71198a0a448ef511b9c32026c0868ee0a21f2cc46154ce39a0e3ad40058f2ca017341c73089d31e3a463463d90fb0fd544f68ed8d089b47390c8c64f4b9c72186c3c390d117c246f64278fb6a4b337ac08692f898873fec9844c3d9a0e182c3878fd4a59f37cc5d792ce97933014956510d9a0e45e4766910d1952437e72d91f31eca161c90e4fcb9cb63f2a831ca09250947ce3a891f29e2b341c8bc921d1d9a38c478a8c6a9aff341c6bf51578fbe499a714ce29190e42a2714cd07214e38a4818cc7918f64262607ca09181d304e09c86e123a52e5e68391791d9a2ffc95650239f6a) (q (ReplayFast.packedGroup 6 0x2e2460588dd20f633ec7a2915303f63eb40088fe10fca3e7c5c488dd1d563b341c98efb1ec61bec5ce8bb11d1141ee83d8cfb0d0e237495d8cfb18ea39fc5a28ef920363a845fd90351e8a2edc926929722323a3c76e4ef999f62d146f58fb50cfa3b146e98ec913824be283dce41173a1bec7b14ba19dc217844c78ec907262e845d58d949c83354c7c1925e9ec73a842bc8cfb0d0e3b747b183251c82440a659cfb51e8233ec5a28eab220e37ac82d8e15215a32cc5fe907917f64b8a659ccfb168a40d4926911919f63d142bc8b45206a2edc94b8e8f1d42237476e8cb318ee0c943f280111f3e3f8477d904320de301c7204c97a14e3182720c9631d113d067558ecd255a30146048f40a1033aac76692ad19f62d148838c55187a342c81a8f4516fa464a76ec6870af23b748a9501b9bd638548394fc79f8e351c80d4c999fd63f343f58d039eda0ce4681502792a617bc7ad90891192409a64dc2910dc2403a6ddcdbb193632648404dbb9992324c6489080a10b4cc46e74ed79dae48027efce731c76072c7ef800b1ff61f7c72e8ce516b23d34498906d210a477c3fa8e36a27b314c6288e59227a4c047a68fed219933d6739927499e737ac6fcce1908fa42b25fbcbf71bf147067558ecd255a320c8e05049a2f249347e84e9d8cfa458e9698fa0972f2f448b95169800a08a473985c51a6645a47655277895a34dc7798f110d162bfc93b8d98a10b1c5c8425189a05e46248984cbb9b2232ea806c3e5254135ee1d18d331b9e1fac7fd8f6d22ca002c19c91971e2235ec8068d98a2cb064404e8d98a34740a49334d059cce38e47308e7123bd42ae2c792baa02b432c6c490fa9763216c5d84df1981a3322909cc5917f640d28c5c2a923152eae60b8fb897df342c9564fd9a06e3f628e3d037238d3de681b8f78a2e340dc8b8823d17813ff681b8ffca46748cc8004d5ba06e2f5c6ad8bff25593e8e81b8fa2a47b48f45d58beea2373c6c88d52599e3649628bcd2cf1a91408e81b9022972b40046a48d071c662e548bc8ecd24262f4416e8df12412112283ad0371b4241d265fd037197d444680a91109d7331bc75c4be398de2f8a737ce6f1a91328e65190aaa027341c8094f73a06e3dca736d03722e13ad66838eb4a4ab49546a450bfa06e42fa5d6ce6d1759499681b926498e340dc6ad5019a06e4062681d0371a05312681b8d07189132866838ca0a41f3524683920e9d87341c7614d959b2a42f262ccc591a9144e66839138a43f341c90f51cb9e36472a90dcd0724353f566838fd4a477341c91d516fa06e45ba61ccc6f1871311e6238d489bbf400481b8ddf1a9135a66d08d689f3b341c7ce4c319862352294bd2971a91496e638925a99bf337c6a452a1a5423522857cf011a91481e9038d48a5474a8c6a4520ba4163522713ce271a912ee65dc8d489dff36846838efe9dd7341c775527f9b4249fa7c0d0af1f013e4e6838d051f2546b681b8d0723592e7e5cf8d489b6b3c6c8578db49ba740dc6e953319b42341c998510b9a0e442a94fd29f1a9148b66d08d072459415e6d090569a7f40dc69f51499b42341c8a451b3a06e46ca6ebcdd71a914bde78d92f6a64340dc99052199a0e4862685d2211a91445688a8d48a3b3341c8ec5177a2ee342a97ccf1b25f14a6694c8d48a49b49346a451bf9e3646fa934cda124d141fe683907ea0d741ac8d14e1f9c3e35228c8d1911a91497692e8d48a3af36848eb5257a4ae4002937cda124dd3a7e6838cea9d8348f47604d419e3635025fccbf91a9132f665e8d489c9f393c6a44ebf9b423afa8a3cd07228d3dde6838f76a1c343846a45205a40a35226fccdf91a9143a68748d489dc73b8c8004fc39f8642f28b5d16b20014b4e81b901c995740dc65550cba06e432a82dcd0720b535866d090371ac1436681b8da121b143766d0903721b9436e81b8da121b544c66d09037226136666d0903722092e766d08b9d1b3143566d08d0721a941be6838da120dd440e6d08d072205456e6d08d0722b5343e6d08d071a1d433681b90cca18b341c86250efa1de3522812d025217944667d79000a1fb40dc87e50fb9a0e43ea7ebcd071fad3aae6839178a2f7341c8bd4cef9a0e48a28f1cd0723c53b2681b8ec8a097368482550ad9e3642b2901d0152405360e6d08d82a44b48948005227a002489c6a44f47a06e3d1a846cf1b21193cd681b8f34a08f31c48234f0f9e363c3a70dd23d17dd43c68788e1aa0e73c6c8394fe999463fa28fdd01504f5401e80a882e99ff45dc67f4f3b99463cea79ed1771e7940b6638902c9b1f31bc6c74c1d9e363072686cf1b1a193b8678d8ee0998f31bc6634ddd98de3772793d0af1e4d2f7e8578bdea00b42bc8024c5ba15e316a785d0151e1533066378cc09b7b31bc6de4f39a02a11ca79fd0af1e7d315e62b8f38a32739b48c94f57a02a3d5a6bfcc171f7147a66d091e91fb53d9e6838da11a5634cc88152bfa06e368469682c721b93bde80092410c5a126477b8faea48335248008fbb21c6450422492a3248145d66f58def22e943262c38a37219145fe724917e9db7237476d5211a02a2edc5c28c2f0abe30a441752c18f724b027a0d07925c542f685e90009fb334dc7798fd9067140068008d071e82484495f8f67206e35fc80388dd197247ec6058c0325c6) (ReplayFast.packedGroup 6 0x3d3664792b719f6124c7a08fb51d563b345a2910717fa41e47a692891fca4ab27a6cc8f256e024c67d8b451bde124c3588eab1d9a44645588fe51a1a30749568e071c1a386473f827519063d346cd8f7922820f5c79b8cb900223fc43d48fb699673d0467d86b1206a49247da8b451d56416c90e8e65190a32cc7558ecd19f631c47fe92ac9967441c5fe8c55021a41e413a88dd196644645589259183a3de473f931707ae3cdc89580111d223d247db8bab1d121ea4224906b204941ee67d8b451d563b3464792b71c4a495495692af220d4a263588c832512390c659c2750d624cac8a94ffd97fe40d278ad21d1c62397c6428e6520b62f0c7438e3919f62d1478a92731ffa41448ef8fc31d423a8c7048df31965492660b90e2a1cb1dbc6008e88a65738e45c490b71dfd445660a92052232283c7e151fd847a4a125d0d2af18e13d0667d8b451e82323c5eb92b7176a37bc5d091fd222a4cac88a8ea123fa33ec5a28f41191e4adc6f78bb51d564384872924919f62d147a08c8f256e2ed46f790e121ca445483d8cfb168a375c9029119141e3f0c7dc8448a0f72fec81a5249a20e3854686809321c54cae7628dd321c24cac67d8b45191e4adc6238bfd20694cae7dd84492656481445d8fc321d241ec924532b97fa40d283dca0f02a6490288ad115223233ec5a28f41191e4adc6f7907b17423ed47f1932b20f22fec971507b9bae40d288acfb5222a3d045d0907b23fa15e467d86870a522d1464792b71bde2ed475590e11d1e22ec8748e83211600446ea8fe11b1a410c7b091071a3e49548ff5115a06a2ff483c911525c541ee7558ecd20f64ab28fed1fd206a3ed47618bfd20f13b0e5fd92e2a6572ff481a511597f640d28fecba119f62d147a08c8f256e37bc5da8eab1d9a314c62891fd1bae446488a8cfb168a3d0464792b71bde375c88c8ba123fa3aac7668a092656251c0ce90a71d8641ec9565115a20e445494b92ad202648141f285290d0e320c8458f350fca2e248918ee91ee23f0c7dc8448a3fb33ec5a28a1f182a4462997c147265d2e867da8ba117fa3d125d0d07925c62fec7a24f419d563b347a092ad20f73024602907a9e8348747a08e311d02399467d8c531d5639f4640882706762e8446e91611efe47f43f28b89002207ec8538ea319c23e7c88e91211e1a43cc7988dd5228645147d68e9b1e82487467d9161002241946ea8b8921f21f9488e8f9f18a6429c19d91fd19c23a0473e8eab1efe23745d088271c6239947668fe31e16398c7958d4518e6054c1a291871a96351c7388d671f0640648808b9d19961a5468d93129e1745045d0921d1e8233ec413833b11ba3a0473e8eab1efe3f8c78590c3172e11245a28bb722c200447f08ea31dfa30949518c2f07ca446488884e718264092612cb45176e3a8c871925b1f8630946148f5723f6401c88c8e990c5a3a3c50792db20493a6e8b5846b11622a9c74d9047242a44c464f90952262312c74d8f0d22423e7c67d88dd104e2d142bc8bab08923f0c6f98cdd18ea31cc58d8d951f4a31d471d86fb1a263b7430e91de9f4b3e947118f310c3a29448808ccb19a61a545028d7d21ad388e76e8e8f1c4616f48a05095a12a34dc3b790531ae239ac5028e951e5e2b6c63a926a993f3a0467d921d1cfa3aac7bf846b22c21f947328e311902209c19d88dd23fa2e247cf911d0022375490a9131208e07ec74d8aa7193e487467d91610fca3a0473e8eab1efe11ac5538ea3168a44c46258bab08923f0c1e78df31c46145c8a04c9fa23215e464f8fe11d563b3467d8c7518e6335c7c486fb1f4a2e748ef914b199635dc34a4c9fa576327c97591029cd7345473550d79e5e3a5266ed2bb1eca440c55d8cdd1f8948566a990b71f06391490a9032a08f48747328c8119f645843f28b8903f63a0473e8eab1efe11ac74d8aa70022375488e8f9f1d463bf419d91fd11ba209c7188ecd1cc63cac6a28c7518e63a843ac9119208e332c69891df06ae39cc12e90d71739411e90e8e651d563b3467d8b450d2a3e0c6bb8d531f8a2e748a584ad175611247e183cf1be6411c75f8c011fb53a6e69687b12262074c8818fc59c7634ec66d50c399f63f8c7408e7d1d563dfc5e88107218645cc22450c399f6489c5a24f0b9d1233ec5a28bb71d4630b45d58449182e30a478591fb1f861ab480890e2a12b425467b8ea9023d2e8667d8f411f6a2e8446e8f45243a3a0473e8eab1efe22c455390c3206a1a2c8b087e51f3e3f14008914303f63eb48918e9b171211ac19d91fd223a39046cc8da11ec60b1c82988c51ae635b46b88f75155e2b7c63b8fd29ec73d8c7444da19e82487467d916117123d147408e7d1d563dfc235833b23fa1f947cf88dd223a39046cc81fb1f5a00446ea8f0d206a1a2c1b790c30a1a209c6408f6518ea31cc7b18e89058e2abc8298e97206e36846b991051a7a359c6084f639816301c83dcdd31d892e8667d921d06763d142bc8e7d1d023aac46e91611efe47f43f28b8903f611ac8618f9f223a3eb47208d991f263a246059079180e4b8a659c00d20593d0682d8eab1f6a19f467d8b45220e3d046f58cb31d8a374c70889c117fa40d47a2924d11ba44645d08cb31f6a3d047558ecd220e416c7628dd317fa33ec7a28b45206a493488c915300223f843f2911d1f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x330c7828be3215233f492b4f1399f6209c8b984491f623d045a2921d256e367c789932522d6002c7198c2d214e3f0c9128f3924b945ce5e8917297bb2f448b94f399d0633ec5e08e99168a2edc79c906317ba320495b4eff9d323a8c3458f389ab733ec5a28deb11860f3c85690e1176a3f527a0cbd11e823ec48b984489e2b33ec5a28deb1a1a42b40498fd4a0c7237484c52499bde43828c8cdef232142a67188e630eb242a27a0ceab1d9a33ec7a0924920c63d148b58f152232163c6ad910717fe4ab446e8eff1d2600b481c8ffb24223aac76692ad17a23c242248e832026459c92a8fd5256e32046588cad1f6e3a64229902505ea4ad47e18115246948465e0909901da32048b39255256d3a4e67d8f412492418c8b58f1522323aac7668f451ab6441c5ff92ad1dfe23745a2858f176e2f4478484491c723e3c1f28c2f1d263a0c809916724aa48447ea92b71f8639946408cb1195a3edc74c84531e7240943aa82f5018e4aec75489d3050e06ec9508e091c4237846c08d4b22b54aee81c87eb07ae42dc83792bb1cfe24948774e93985e33ec5a283e5176e2f0484c8e9901da320479c916715ea4ada91ac55f198d4ad66c88a9f1bc13bfe2c786b1168a004477f8f3719f2352c6a99039242e3e3c7549077201b38848064d5b9e8a3aac7668cfb1ab6459c5ff92ad256a48d495b4f159d0e3aac7668cfb168a49348838f151d264ad49564f1599f62d1460a92b6a0c73d045e892491e12112467d8b451d56418c8b38f15220e37ac6598eab1e8249248318f15220e2f4478484491d9a33ec5a29289207e4ab45ea8d0b1faa31549598e8f07ca00346ef8f8f1f8638d45538d911bc132ce88c8ab1196609d47378cfb11ba320c13a8b45249a2ac46f586b1089238e47328bd51faa04348568c1d1c0e39fc4c790171b3636543f583d7196242dc8958e9115b6129c92b910318b63a3c8604e6fa56e2ed40498e6f21c243a494f8d0d1d1e1f847518fc31c0e38647c78d91202e34ec77287eb1ff64c3c1a08fc7239a360278ad16717a23c242248e871d563b347da867d25a633ec5a28ba1255a3f9495b8e93223233ec5a28eab1d9a2e849568fe5256e321471c92d70fd6399485b8fd5116e2f5c5ff90351e2a2eb482b854920493a4e67d8e931cf63522831cf4119f61ac45e892491e1211247558ecd168a418c88c908f243a483467d8b451e821ac48319119211e4adc6f78bb5243a492471c924d21c23a3c3f08cb31b8234ec7c7520da20e2e842c38a09255a48dc8bc8e331f85423e67d8b451d564a44883924d206a423c62a50639e8233ec3588bd124923c242248eab1d9a2d1494492ad175e418c5ea92911faa31548409107241a182c81a8ddf17ca0f9400689ef183a3e3c7e18ea11c6a47d2831cf411d5633ec90e903f220e241c831503fa43a2f5c7558ecd19f63d0494492ad168a3a045ff920ea4933d047558cfb249240fc88e903f24923d0471c8cfb168a37ac986903f1e8233ec5de8f4119f6163c924903f143e2d146f58e811f6a3aac7668f791e8233ec2c79249207e287c73e8c5f238242ec4aa8d84a177320c85d8e4326553de69568bff181230f4685920f20f23a3c5be8c0d17f24be47448ea11ef21ac430d8e531fed2ef681a928918a94c3688c924d0d6232cc13a8c5f19063fd446e930d1b361f945c4801103f6487495b8e431c0e398479b8bb5216e450481c90e108fa3a3c8398dc11cfe34ec5de8d0ea23b441c72f8a37223a241c93c921d14124a1288eccfb168a3aac766911d255a2ebc51b8e5f223245e435892d725223fec90e92b7128e28246f792c921c23f0c7718fb9089144765d08cfa996733ec5a2924d206a3aac7668bff25594a2646e9288a07f49247a08eab1d9a33ec5a286b1207e3d147558ecd19663a647a08cfb0d6245ac9248b451d5609d462f88dd17821f940088f9f223a44847868f3718fe4b5481c9317220e48cc77f8bab0c36354c81984491d123e0c4f0932f204932ce5ff92aca07f40fc956901304ea32cc67d8eab1d9a40fc95688dd04ea1ac48b58b4525ae31c46ad8f371fda47f4864911900223a841a28e9125a23bbc8a08add1d1132ce883923301da2f0477f8d011b0940fe5ff8f449ab733ec96b8ffb128e28dc72f8d5b0b0e40fa6adccfb1e8a3aac7668d5b20b549267a08eab1d9a49246598f4522d641ec5ff92ad246a32cc67d8eab1d9a49247a28bff255a3d0483d858f0d624adc7328c81265636cc2738c011d1148d667d88dd0b1e1ac47558bc317aa495482d91070b0e47f496b92351ff63cdc466801122e141ee67d8b4522d63d147558ecd223248cc883907b19f62d145db92b5256e2bd47ab507b97fe4ab2659d2491e8233ec5a28eab196641ec90e92ff256a23749449107249a446297fcf4119f61ac483d905b168a3ed47558ecd255a296c604907925fe33ec96b8f6d18723acc7a683391a6e3f746c24f4d981a3a2261cccfb20f648747188a5b20b622dc7f18b45176e2eb46068e8919f64b5c7fd894707ae28dc72f88b70d622d145f28be917d630e46c790e11d4237f46ff8f5918ea1e0c7bc8cff1d5e361415484d9225d4bfe88392ff249a4a545fc8e8f223245046068ea10b1e39844e98e8902d23fda659d2491e823aac7668cfb168a40d46598c8f256e3d349578fe52559) (ReplayFast.packedGroup 6 0x46dc7a28d91190a2a9c7bd8c3d237136fe6df9000a22b2ffc81a52499e8233ec9438181195249cc72d8b45033a41349135273a50e33ec7558ecd255a2ebc90e8f4119522d1493992051f8542067a0927b1d124a1c72d83891e0630d48409164975f33ec5a28baf1e824a1c6548e5b24f6323c2c392b724922ffc81a8f45182a48141f28bab08923ec488a8fc3223238cc0c08f6b128e06747e790f71dd23dc47bd8e8912c6460a943ccfb168a3aac7669287243a2f5c9079287243a3aac883927b1e8233ec5a28151244249fc74491411cba3e2c00590a71e4a4b4467d8f41250e48740a8927b1d12488493f91411cba3e2c00590a71e4a4adc755910717a249548b58fb124121122968d2d10d0e48cc7d88d7f0891483e9568bff241d488667d9287243a3d040a88eab220e49ec5a28e8924423aac8838e1901363c52910d2d10d0e488479292331f622f742244f2599061dbc79252219e8207ec9628f0303423b3a968ccfb250e48747a081511d56441c96881fb1e064b140d08ecea5a314a45a28bc11e924b442738fbb1f6648ca962cb891e822cc48b290819a0247fa61ed27b24d23d02943ceab220e3b349438bd51faa33ec5a28eab220e37ac73e8c3d1a162ffc840903517ca48149268f0f1c324b145ff8f4123da40046a48cfb168a40d491083e517aa33c47dc8448a58b11247d8911919f63a3c7a092c519e24002962cfc3258a46148005287a55a4a1c6f3927b1e823a2404e81911bed379e67d8b4517aa3f546f38cf31c8e346427391191f622eac2244d1999023d0406a8ce519f63c945c481fb1e063eb480491951c8a42dc68c88c11ede3662723d27b1d114a1e9438bab08914a1e67d8b45206a49345db8f451d563b349568f4101aa3ec488c928717124b7c7e1800d252d49a659892691fb5379e6408f4101aa49ec93f8de724f63d0493f8c8101aa33ec5a28e451c8e39748f68d8308923f6c7d8920319023d0406a8ce5171242dc6b59050a4073c94273876f2465379e804800b214e3a2467d8f25168a139c3b792331f622eac224527b9d563b3493d8c0d255949ee7a0927b02a2379a93dd27b18023d12912cfb122d63f0c9129202a4f733ec93d8687168a392c95b8bb51e8248740d08eab1e26441c46e917308923394641908b0fca2e2400881fb214e448c7f08f031d9e3cb47228e471c92397485b920b1dd22d145da8deb1ee20b9c6f08ea321d2024c86f520b9f8631a49058093253d482e90581f721c531a62ce847f1b3149ee67d8b451c964adc5da921d1d563c4c8838deb1e8239f4775917308923ec47da867d223248cc6038c8321c23b1474787e1079e3f0c93d8cfb168a49347a081a111ba11247d88fb50cfa31a47038e3f001637348a890329b9b11247d88fb50cfa33ec5a2924d1c0e319c6418f41034237ac46e800b0fbe2e0c1e590a7229a455481d8dcd212e1ea474a8d7519f6319c6348f410342394495e90449aeb3b246ba87091de935d66cc87491b2a0ffc6ba527ba0c649ec0fd8ec91e06383471fce3f1e8206842248fb11f6a19f467d8f2d250239747648c3708fa450261bcb451bd641cc5c08d95186e438a71fcab11e2935d65c090729c0f33ec6338c6919063d040d088dd1c0e38347968ec900162e0c1e5904522a240ec6e69033257b4af46ba8e3f23ae1c2473c8d3d258e39e469e8ca525f54b1e65282e513de4b1a725ccfb168a3aac78991071bd623747a08e7d1dd645cc2248fb11f6a19f45ea8fd51c961a1c6348c67223248cc6038ec51bf2356c7068ec91e3e445c9408f8d2065445e7a084491f623ed433e8e0d1d9241147038c81222e3d0467d8e071c1a3b2478f9281208a1f7c5c18d6d2076366495e8d671c7e414288bcf8b222e1f7c6cc812d2281356e67d8b45249a40d46408d5b1f86318485390e5212d392e5ea8fd519023aac78991071e8245cc2248ce519f62d1483187e5171207ec8538f031c9633ec640906303f63c0c3f28f0d17122f547ea8eab1e26441c46e8f4122e611246728ea323a633ec640906303f63c0c8538b8911ba3d046728f7f1d3233ec640906303f63c0c00891451fc22e2487987e51e1a3aac789910711ba3d0473e8eeb22e611247d88ead19ca2d1467c8d01216e391480490111a5e34b474c8fb10b6a1cc488c902502723a5a808d1ff0f2222c48088acb20fa48cc73490429eff3dfc66d8e990fca3c340fd917308923ec467d8d671ac235c46b790df0e62409479785b5027244628e9d1d31a5a34bc6a58d53216e39148048eb323123ec40868be31b7a2ac475282f522324cb481251899ee622c46008f44a3a73a8c77e90a703f62f547ea8eab1e26441c67d88dd22e611247d88f411efe35ac7598d671ac235bc86f810d17c636f4558811505ea44647e190250272318422991d29c9746d47238e4b1c6a402481790b71f863acc6cc91891aca16747839035001a482c086855f022a3c163568cc0a417450490590e29ad707ec78190a7171232047a08ce519b73e2c8ca8d19238e39142dd8d991ad6336a86fcc1721c53dfe78182f71ac211fc68c4f1399f623747a08e7d22e611247568eab1d02396c4138f1317aa323c98f90a31c6232048b08f7f1faa3acc97987e5171200440fd8ea31ace35cc4608f0d224a37548af8d9921be3cac6978d011d422b2c63a8b1b23fe)) (q (ReplayFast.packedGroup 6 0x36bc8848e2525592ee673a8dc4a1633d6c8588e711ce63664317915a9b134c0c38b86971bed45ee78c915b1a5a34ac7888e8897872f0c8bd8d89180e49fa8bdcbc322f6301c93f4d899f623ed433e8d8925a63e826c4cfb11b122d145dc8bc91f623a1c7da867d217d2ee67a28ecf1cda43348538f0322a63f2c88c92f3a49a4862767cfb1190623745a28bd703423b3c979800b214e454c88c924d17724ae26c4cbfb206945ee7d88fb50cfa45ec9698fa0a2f73ec48bd8b451b122f247d88e871f6a19f485f4d89977e44646c493031cba497a6c4cc0519912efe5dc8cef177d497e24981a1232e002c8a8925f170641941e587df1e8a4b048ad8b4b0d7e473c6c491d71a4648fa930ccef255945ee5fd903497873ec45e48fb50cfa2f0c5e48fb11f6a19f48bd913d25a63f028bdcbc91f622d146298c511f6a19f48bd8fe324c248aa8bdd17b20be4c0a8bdd17b212e39640d09197210a4c0a5e1cbc3227a4b4c7e04bc39f6245ac7a28bc31a9e417c9814d099a56456a7a9c00b1cda39647a94bc39f622f247da867d25a63f026a7cfb11f6a19f46a78fa317fe4ab2915cfb1168a3ed433e922b1f622f247da867d25a63f0282fc7170d2e37da981cc3b188247aa8bdcfb117923ed433e92d31f814986930927f181a4ab47d1849303424b4c7d08fc122f6396435890552212493488c930b2606163c3f583d71ff63e7c00590151f2a32dc893522b9cb21ac46a78e6d235a3fec96b930b23b644626a7cfb10d6239645a28fb50cfa068482a9197001642147fd8d4f26163e8488c917b23b749345dc8daea27b3ec47da867d227a476c7d14d7b9cb235ea84bcfb11f6a19f47d192b2a10b1ac46298c5100161f7c7fd915121fa421424981a120652f2e7d88bca9b6336c47d8cfb11c8b2eac2244ecf83423b3a77ec33920523bf43268ce51856072c722909724564652988ce792621303e73990278fbe39747a1903d204d49b6641835524da36e25e3c60b2435377650f843d0c0e4c6a5e2c21b21e13f9e83f87df1fcd37ee6fe8f3ca1db42e47cb90ed21f93bfe2ed89f1225d2e8e8148f6d17463d12765cf7d1c9a355a97ecaab24353e7697e8f9ca32349548c88f9ca38b39dc8e24d339a660e8c7fd8f6d1e6e0ce4788922f257e39dc8e28ecb1d1e3bfa7a3cf4724f52e665cc8dfb08923ec47da4b998cfa4b4a5e5cbcb1f6a19f25e5cbcb25a63e825e5cbcb17322f1491d51e7a3ce2eac2248fb11f69479e33e92d29b6336c4683903723cd42761aa909ca08b0a7c8224c4d9bda3432651c55f1396328c6268ddca5fb495491d53059b224c12887ce59221e373c93392fd23192fc66998d9100fa2fc4958521fa2f642d45a2921f178e4b2c92a923b021a35028fccdbb23f2303c82f4d57a2f6355c8849107178634247eb4bc7978e2f3491d4bdf9e4e13e45ef51f99b76303c8fc509d990609d484e4eb588923ad47fd8e591ebe3aa4358849322aa45342d5874915ce35e46ca8e95204a35540108269199e33447938e99140934868c68d21231d43366288c53219934466898d109e8330648bd52879f6a19f49698fa122f53d6685a8f5925a619f47da8fb1175611227accfa122f531e672c8a5f2615306660c8fa0a4c731ec63c926298eb32d486290cd18ea38c47ac4fef96423df47f78dac9abf357c8c64cc5a16e456a990cce5198a4c8293dcf9117932f2493d92871e82396c67d8b45222a3aac766921d255a3f9495b8e311faa22dc6548c6718663dac81a8ea114b62eb45f58e80979333ec5a2921d222a3aac7668f41250e396c9568fe51faa2f2495b8ea725c23b1493d8e3119524b948868f2b1d4239fc58d8cc7222a3aac766921d255a33ec5a28fe51faa22dc5d58143089236547d885011f6a43bc33e88db1d91331e81a8a5b1d0214045d58d94983330649694e819e824a1c67d8b45222a3aac766921d255a3f9495b8ea7190a38c47ea88b71d02363c6638eb31d4646e293dcf41250e396c67d8b45222a3aac766921d255a3f9495b8ea7195249ec5e8819d07123c0c61a927f25be2f9c2248fc324b62ffc81a4ea79d563b3490e92ad17fe3d1290ecf41250e33ec5a28827243a3a9c67d9161250d487690e92b71b3e4c9482c8e331d422e549498449244d3a9e67d9287104e3d0473e91151d4e32a472d927b168a2f443f28b89002207ec7988dd5228a3c0c7d6915f221a3f2c7948f951d423acc93f8eb1187a416c90e8e3119024c7c72a91c91dd6414493d8f411d1245946808d84a0a3414446090191e123e3c7518d6708922f8c8988cc31f623a646978d011a5636947548dc3201a2944502916a987b06847a05115a50e49ec7a091151d1230f40fd92c51e063f2a61ed115187a3eec224927b1d1233ec94388271e8232a472d8b451782418c8b08f251d32487495b93251e5a416471990291d4248945ca8c2f24fe45048b48f7aa0c744547a09287195233ec4138bc122c2418c90e8c831de245ac7dd8fb2987b33ec94388271e8232a472d8c3d1856428c005921d214e3bc45e05115a22a2eac22451159d563b3495691151f624a1c7558ecd255a2ebc90e8e311d023d0467d8b451b7e3aac76692ad175e48747a092871cb64924939838921023c0c61e8c34a4e749cc7a08cfb250e06046548b451cb641349134dbfa23245e47e18bff1b7e) (ReplayFast.packedGroup 6 0x1e1c6c98ba3231a3f0c00287eb1ff6002c81e8fcb18563af471b8ded1a0a3dcc2af9263205936ae88c813b1b5644d400591d51a1136ae7d891191c7236ac64c8e889aaf3ec46a98c2118363aa472e92531eb23ed433e8fe71f464ab46ab8df1221e3ec47228bcb1b6239749298fb50cfa3f9c6728fef1b263af47e18d0b1bda4b2c5e392d31f41443e88c910f1ce2425c9698fa0a12f3ec45e58db11c8a3d647da867d1cba3f9c7d192ad12a238e48d68ce51a12499c741909718ea4b2c8c98ba50466316c7ce86151b8a3f0a887d10f19323a22887cfb1223238e472e8fe719ca47fc887800b1c4e3c64958510fa21e47a289acfb1179636c488c9267232e3f2c74191a31d7a48cc72b4dab9cba3f9c6728d09185647fa738ce391cba3f9c6728d011fd63f343f58d991ce234f48764d099836002c3ef8e271e32456c7b38d2d1e212f1e7d8927b1f6a19f476492f70e1e2f1a6f8cfb11f6a19f49698fa11be1354e7d88fb50cfa3aa46a98d091b56446489a917b1f6244d47da867d1cba3394641925f232e3f2c7448ebd25a634dc9838ab1249a3e8490f517ba2d645ec7d88e391cba3f9c6728fb50cfa33e4739902721da34e46cc9163264145ee74492d319323e848bd800b1f963af45588fde9a13354c7548d57173e3e3c7448c991b0944d672e91351cba38e47f38ce519ee39cc81390ed1ece3a2289acf7b1d1230ac64c917b0015443e95883391eda44d48874b9f9c7239747f38ce51ce634ec87690269aa73ec47548fb50cfa354c5cf8dab22c63ec48969119264237dc7d88e391cba3f9c6728e71204e43b469c8d3d220634248b58feb1f963fec75e87e924c63f7a5cfcfb11cba3ed433e8fe71f4630349564fdfa466487a813c7eb1fd6409a990cfb11cba339481e8fcd00161f7c5c1915b1ff6419467a929b216245ac75e8ea1249a487a6d5ce5d19ca36ac8058c8324be40f26a9cd5321c638e472e8fe71d523394615800b0fbe40a47fd8feb231a44b48ad8fdf2641354e7d88e5d1f6a19f47f392d31f4237c2770cee126061c5c34b8df69dc32f0c9818fb1179636c46728f591f6a19f472e8fe7189238e47708d5313a629ac10891191c4e499c8cb8e8323462e7c7e58c2b1d7a47fc5588e571bd61f8468690e11c022fda5cfcfb1179636c47ac8fb50cfa3e8c9569097173e07745d9829b1c0643849659193174a3cfa6a9ce451f622f2c6d8927b1dc2306c71c8f591f6a19f472e8fe719ca494c6a98fb1179636c493d8e5d24a63b847ac8fb50cfa339478d8e451dc2306c72e8fe719ca364c7e19207206a425c72e8f1d0f0e145494e918c9e37446478d8c8324be499c81e91971f963a0c8d08ebd206a49345cf92cb1c063d6a78dcfb11c8a2f2c6d88e391eb23ed433e8e5d1fce46b47d18ce5255a3c6c9038b9f03ba0a6c63a8fc31c02380c70492cb1b8a2ea475e4f1b9cba3f9c84b4d53a2d6481c7e18e751b8a364c75e911924662e7c9658e031a12499c8cb8e831eb5352e6a58d5320ed395e96583c91e36395a8d1cfb124f63ed433e8f1e9c4f391460d800b0fbe33148ad8cd9187e43b47ed8e751c4e3f0a684ce39001634243ef4f5ba5ee3c7a5d4cf3f200a2ea47508f0f1eb63a0c8d180049b2738e473a86531eb61fa42f78d099ff643b47f58d089dc33b847ac8d931b6a29ac5ac8d851f1d36d67d88bcb1b62320c71c8e5d1fce339492f9267207a465c7e58c2b1d06468481a900b22323af492692cb1b6a3dec67b8e731a7643b48134d939b2629ac5ac8d851f1d364e7d88bcb1b6239146c991191eb23ed433e8e5d1fce3e8c9568e39235a339492992c1053631d49658f271f62391488c829b1c723fec78c914f231a38b46e28fc315123cfc5159025181a491c8f44f2780161fa49338e8323262e947938f3f1d422a247ae4ee19dc229ac5ac8e0c9dc33ec45e58db122d63d1471c8f591cba3f9c6728d571b5644647708fb1179636c488c916b00161f7c5c18ffb20ca3fac94d8ebd24664b2c8bb8bab19f239cc85890891d4223245ef85831b2945de6c28f8e9dc3499c81e91971f9630ac74183fd1d7a33a491987eb1eda4b2c9908db51ef538366c28f8e9b573ec493d8bcb1b62355c72e925322d63d1471c8f591f6a19f47f38ce50f0e2e8c8c680050fd63fec0059267207a465c7e58c2b1d063a2c75e93211ef649549698ec91b563e847068fd70bc2498c7708dfd1bd645dc96552639c8a3a8408a8f5ca64333e473990db1a7243b26abcfb11cba3d147da867d1fce3e8c5ff92ac998b002c66287de9d7b3ec47da867d1d7a355a805cc831c7239743c3918d2016321c99051a19c720ff42dd91a119d1497e71c800b0fbe33d47fd90b71fd6456a7aecf5b1cea3f0a63ace4522f2493460a8fc31b8a36ba960ce5d1fce425a8d0c7eb1e6e42dc87f8d3d21b933d669d8cf49b8b39d47198dc523be17ba6c9ce5d1fce3fbc6c98fb11f6a19f47d192ad13a63fec7f58c0f181a45ea6c9c12f0016499c81e8d93234244b486c4c0fa582303a7f7c9d31c7239746728f7d0eb22c843f58ffb1fda3fbc4a3800b18ea3d747cb8d3b24be34f469d8d2b164207ec9318c9318a214d41c48a6d220636642a181bb1a4a34a47be83d71f3e362c2d5879f1bb246c47b2525f8fd63df40dd8ec69d7b4b4c7d04c3fa096354c61f8ebc9c4b))) (q (q (ReplayFast.packedGroup 6 0x382c92e90f11f863a2c73a81531c66477c65a8d05199a43ec63d8f49013235bc76853319aa63b846508f4720f230247d14e4f92623cf494d4c7d9e8a39846a9867d25a63e847598e1125fa43c47458c7d1c22354c33e92d31f424bf4878829f14be3b2492e821b0c4e3f0c90d8e4f1d764cc45e9910298fb31f487d8c8720823414764821b0c4e486c7278ebb1d7e3faa674cce9014a302c8f44d69a08231f487d51e79aa63b847a3907917fa40d279ecffb1e6e3fb44a38011206132866268ca11e7a3b849818dd323ce35a46058e88a3cf31446298e611e824a5c3f590fd09260f5c7cf86b117fa302c77d8feb9fb6371e41a88c51b314a5e3588b4525ae4c2c60a91189e7b354c33e92d32595328681a8ee117fa374a626cc4d1892328479e93031dbe4a5a79ecee11aa63d1c83c8bfd20693bb65f0884f1dd94976705925d178b2f1490d4ce99aa619f49698fa11cc24a6c674918d20da3af474287871d92384497e9119249a36c41e492f71bfa37a46e38f3ca5fb270497e51ef9bd2486a818d03123de431294bd29714d62d6476352979dc24a5c7f591e71f413fae7a28feb1eda0ce48cd8d531e8e302c83c519b99ce3f6a6e3c21b24353fae7ac8d530cfa3d147308f4720f241b47f5929b231a3b2475e87871c164464926921f1b624a941e491bf1f86371c76352979aa63b847a38bfd20f14a9660b90e2994331347ac8d531dc23d1c83c867d19424b4c7d04ca1981236ea7d1cf591aa619f49568fa319424a92626cc1726063134770929717fa374a626d303189a3aa45a28c5318a23b848cd92230fd63fec87e89470fd22f0c81a90b1146e161c5dc8e631f86374c9428d06989b31347149297228131369818b4518a631447708c4d1dc249ea626d035189a2f243588a3725ae1fac1eb8ffb21fa3e7c4a387e90926161c77d8e63266244645dc8fc3240e45e49568ff9250a33ba94bcf45190640d446e8c5318a24a5c73086b1242e09d46cd87eb07ae3db479b90fd1f3e004465b8cb91df63edc8958aaf147a11c4692930f21a94a5e6a9867d25a64b2a714cee117fa374a60ad24d182a36ba942cb4525ae3fec3f48bb91f86311c92e8e83250a0d148714bc99aa619f496992ca989b466c858c6b1168a40d46e98f4121624464926910918124ab2858ce611e8a4c2c7b68339251e302c744519b9aa619f496992ca9cc7398c3ac89d3233549ee5fe927a97873b845fe8dd29dc33b849814c6d990631b2770cee10e2e1a5c6fb4ee19cba3b845e18f5921623aa46268bc90e7e151488c8e291d7a2fec81a8f45252e002c78c8ce71d114a5e7c591971d063a2c94b8db11bf6468a5e4cc4d17863b848588ea91d0e2f246268bc31dc22fcc7148ebd1c2a301c6074bf397f63d125e4d11909522f245f98e5d24da337c7e5526d9aa619f49698fa122323af490f90e31856072c936800b229e38aa5f9cbfb1e892f265e490349bf738544b892f7079237ea94bcbb7252d337e0058f1919ce3a22626cbc31dc2354c33e8e5d1fce3e8c60292aca1633d6472e90b1189a337c6268c1b21623d646a9867d1c523af470a8bfb1c3640d47a28e85240e320c5f98fc30ca64a5c6d889711cba3f9c6728f1f2076465c35f83cb198a38f48d94cdfa232337c6d8906519be36c470a921317f63b0491e8e03184640d47a28ba71e1e3cfc6418e831d32087c7c58ed72049419675e8fcb05761f7c5c18f031baa419450e8bfb206a316490381dd1c0238247e1923d02a638cc79f8f4f1a3a444c74c849923fe3d1479987b521054a5e1f29296989b313493191191eb242c45e58e5d19ca33d472e8d530cfa38549268ec11b6248f44b88ba7225a2f7c8df8f1f1d420ffc5588fc3232e36548718e750fbe3b4c0e583552042366267acebd1f96002c3ef8cf51e323e3c8968d8524ee301c7444c4d97f63d12931d0b11c523af470a8bfb1e8a301c607cc0f0d7e1ee47634c0fa25a15e46418e5d181e3b1c7448bb11a6e417419c8a071e323bf486c902920ca3dec69a8f8b24c63f0c7418c4c981f33dc6074e299cba3f2c15d836b0eb2002c5c18dd51c512f2e5fd9034a163354c33e8e5d1fce3e8c60292aca077397478f8ec9232e002c3ef8b8322a240ec8329041216243ec63d90329dab4a6c76a8fcaa43f4934558921ea3f32f2c8fc4f419f623d02943cfb1250d33be7d88c1919dd36ee5e58dba97932f247d890229a0f3ec46838d491f6a19f464e901d1f42323c95b92291f224ab495492cf1f5d4b9e5e48d071a92396c3a88f4518c24b7c0ce92e702a640d46758b45192a4c646f191ed1b0e3c047e4867d203a4b847e052339f6248ca85fd0bf179149969328bc8a0d33ec48344d959756365293dd27b1f6245ba7fccfb11a0e40dc7fc4dd39f62374c93d51b3a36649ea85ecbab262a42f2922cbcb24893f0e7228fc2a2d73ec48b54f8797963e1a6a9cfb11f694b2e7e08bc8a04b391481251199f6244626d8cdb117964b2a764cec924f53c7e78f927a98933ec45e48fb50cfa4b4c7e04ee1a6063b845e18c490e2e1a5c6fb4c499f6239747548ce51eb23ed433e8fe7189238e46a98c1b183e30846ab8dab1f622f2c6d88e5d19ca320c738925f1b0a499c81e91971f9630ac741900b2346468475e9167223240d49268e569b5736ac7d88e4522d639749298fe719ca) (ReplayFast.packedGroup 6 0x49866238c0924c130565a292d7182a446430d8e4c9cfb3af472f8e7c97e30e8c5f84e7d9cfa24c48fc8d211dd9394e729829f20da462c776c3a31d8d463669b8c831c721e1c30d928f231a3bb419c8e43227548be48d8d370fd63db419c922f2562414c68d91029a7f305c69f4fcd9f9a3f6a934d2692549412e6a8904aa3ff47fc7e68e889a7f34fc89b8d3f223e374c7a98ffb252d447e6a9867d25a64b2a89bcc491aa63d1c83c8f45206a44dc759911f1abe39646a9867d25a63e8495f8cf71f1e1e1c71c8e4f0af2320c7598ce5189a1fac79b90b7002231a49788fb71ef63a0c15d80b10d5a464475e90252436026c17a8d8e9c9f31e46c24d5f9d12064404e8df6a23f446488f8fa31abe396471c8e4f1eb2493479d8db09c9f3af415d89311c9e3cf48f091a919c6320c6728d3b1a2634448768f9517122d3c84c51a99a4236147c751379eb2354c33e92d31f423d1c83c8e591e8a40d46268eb1226e44648d48dd519063af4926847d243e36c49208c2b03960d5400590a71e3248048128f811d522b7467391e8a3533d146a98f4720f23e8c8d490351e8a354c7a39079226e19f49698fa11fce30347d14fe79fce0e8c8f44fe79c7239647f3918d24a633e47d191191cb2339471c8f59197a499c14d8c4d1eb23c648c18fc30a2e2a248bc8c5b1b6247a451592c32049499e005926718ba275486c8e7721a6322c6704cbd9a763af47168cbd1d5e2ba28d4cf8f181a3a248d482a91b0946a67448d3723521fac7b683391fba3c446969102a3533e3c7448e5920ba3612727ce590576393a88fcc0d1abf3a240c8809d1bed49468f4931d832202746fb4cf78f0e15e46418cf7005a1bec98e92511abe0f5c79b895f223e00448d491a4a57f3e8c95f8fa319f200b46818c0d1f45340e9348d0322ce3df43f591651d114afe95f8c0d1f454afe9348e891ef634dc30d816903223df47b68f3706724afc6d24f7d94b631347be8ecb252a026c5fc8f9c9fcf33e47f38ce51a7144de72c8e39226e15e43c390151f1e44fc63c8d84a26f310c72c8fe71eb2354c33e92d31f42339471c8fa3226e30347d15137a26e310c72c8fe719ca3d6467c8d3b005a1bec80a8b211d7a32f47e18d9123064c1493a917d025e317489891c50fd6141492551379d1234dc30d928f067219347b69029226e3ba47cb8c791efa3b2c92590fb220632f464690b71f8610c4592843d1f4d44fe6418ce50fd63fec7b68f37216e002c008919718ba3edc86d8a63227d32f66f68cbd178e36c280ace591fce339471c8cf9005a463469ccd390fd53d4e7a98e6d001639645a28c5318a240d47a092970fd60f5c35890550342124c7cf9015182a3e548198d6f223232dc791858f224d4a5e81a8f41252d34fe6a98d3f1ba645d46a9867d25a63d049658dd11c7233947f1913d252e1fac5dd90b722ca30047444dd19e823d4c7fd92969a7f3d1c62490791a7e37446008e89032202746fb4d3f9aa63d1c83c8d3f18023a240c8809d1bed4c76016931c9d5f4c147e14dd1980237447578c011aa619f488c8bff1f46494c7648e0f07463a22707cc4d1c1e494c6728e591c723d6476a8e2f1d7a4724926847d1b620f248df907324623f0a6e8cf8f1d123f346c24dd59cb23f2c15d893100162e0c78190a71baa40c2757ce5918023abc3c38e890c36139c8c68ffb1eda002c19c919711823742757cbff1f4534e67fd800b18ba366469c8e7721d94a668818b889e77313456e8d530cfa386423e8f3b1fd24a647578e031d0641cc73f83c9208a3b226b1cf9721da43ec6b18cb5141e470a681ccf71b0934fe6a98f4720f234fc6008e891f9a36147c74fcd9cb20aa47e6905d1a0638ba82eca5f231543e66f590f89a7f31346008d3f074647a269fd16b1a7639647f38ce51c723ac471790ed260a39dc69f905d23d138be72c87eb0fbe38ba929cce51cb23d0c688925298873d0c14f8c430015494637d802d0af21e1c9284f31a4b63f0a791c191013a436294bce59252d45d68ba8d530cfa4b4c6e98f411f424b2c896913d1e463cc488c8def1d0644f472c8bff199242ac0d080931f2a1f7c63490e29e473c8c5ff92ac9bdf2d146f78c4d21f22ffc855d13d255a332482a9108a1f338647704f318d6239648b58c5318a2163c78b87eb07ae3fec7b690f51e6243e487e8f9f0016068424990672066452465b90ab25ba41bc74a8d3b0df600b49828da7233a436c11c8d6f1c0945d68ba8e83168a314c6288c4d1aa619f49698dd31e823e8496592671ea644f435887df07963c0c7fd915121fa3c5c96b91e117ae0684249911918ce40cc8678bdb22d63a3c1e792b917563ad295ccfc32622475a5edcbdb1e462fbc95c4bdb97b62f648705175968a31346a9867d25a6374c7a092cb1ea644f43588ffb23c23c5c96b911917fe4ab492291751c323b8623e8d0c989b31346a98ee11e8e300c83c4c4d9eb23b846268ca11892479c99893031aa638e47a390791cc22ff47a28c8319d21fac1eb8ffb1eda3cdc8278f9f128e0d040088c0b18fa3af449892f51c160a7c6b48d731da232246458cb51442421a768d0fb18f63edc7a48a3d1da2399c7cb4e0b9cc2354c7a3907919d21fac7b683d7209e3e7c7598c0b18fa3af44988f3d1d063d1479b801125ea3fec1a089470cfa4b4c7d08e391d92)) (q (ReplayFast.packedGroup 6 0x4b2c8ec9301255934ee7328d3f1e2e1fac71c916b190a42dc8818d3b0df643fc86085bb19624522647cc8f1a7d2f565ea8d3e9923324469f4e659cca34fa649cc931a7f34fc6018c4d1a7e385c7588f591aa63a147d190bf1e8e41e476791db1f9636c491e8f591f9636c47d190bf1aa63d1c83c8ecf23b63a147598d3f189a19f42738e031e8a320c6368ebd1dfa388419392a1240e3b047478fc312e23c7a77ecd53217e3d1c83c8e851d663e8c7678fcb1c063d146368ebd1dfa476a91ed11910ae2fec91e8f4517be1dbc750894108fa407a7e5cfa3217e354c7a390791d9e476c7428eb31a7e3134857912d1f96354c33e8fa3217e3d1c83c8ecf23b634fc62690af25a63e847428eb309ce4a2c6d18f452126339c6418d3724a93f2e88c8bfb249a3d149028ebd1a6e1dbc7e18e5b1f9641843ef93111b313c7e69b8ec91e3e39447a18c9b201e41843ef8c111a5a1c246cc4ecf9a7e301c8f450bf9ba634fc5fd8d530cfa2d147d190bf25a63e847428eb31e8a3b3c73690cd214e3c0c8a98fcb25e644627d1cdd31f462d1469f8d530cfa44ec5df8e851ed244ec97e8f451a6e34fc5a28c4d215e314c6288eb31c2e368c0b48ef31fb23d0419c8c3b188240a46558e1b21ce068414c90e3232a38947418deb1a192efe88c8bbf25a63e827d1cfa3180a34fa7b4cd3f180e47a2742cc4d1a7e385c7588f591aa63a147b48e85182e34d48998c631ba53da67a390791ed2476c6eb8db11f3a3da47018f451d5a4c746364ead9ed2375c7018f4523b63af469b84e71eb236c47568c4d1a7e385c6a9867d1dfa306c71083271fd23b0404d897124d23b2478f8e511e86403c0058d2d09b2456a7ced11910ae2fec91e8f4517be1dbc750847d0e2a407e28b8ebd2482407c7e14efd9eb2354c33e92d31f4234dc64184e71b62313498e8da319ce0ce477e902921c63d0c7ce809b1d9200240868c1c9c072fec69f4dd79ed2476c6268d3f1c2e3ac46eb8f6923b634fc62690af1aa619f4273928b1e8a320c69b931d1b464b4c6368ce71f4249526ebd11910ae2fec6eb924d1e8a380c6f98ebd0ede3fa47e18ea10e2a407c92052559d7a3bf46f590e324aa472c90d528b9a7e3a1c6a9867d24c9424e27390931f96336494551db9a7e2fec81a4f699a7e301c8f44c6391ba3d143b78b451aa619f46318e6d235a429c8a98f6923b6446269acbfb1a7d44ce69f8bfb2069305e69f8c0723d142fe69f90351d0e354c33e90be9d0b3a1460b8d3f168a44ec97e8f451a6e31346298c511ba630ec62092ab1c363aa442b911902d23bcc19c864d240a44cc6558fc30342124c69a8cbb1bee473c7634e859f46301469f4e1ba556354c33e8b451a7e31349698fa11e8a34dc6298c511c2e2efc88c8da302d23bcc19c91331956386c90281a109263a147e18aaf1a6a0b1c6fb52fd97f634fa6d1c85b12c63b1a89dcd3f17f640d260bcd3f180e47a269fcc171a7d369671c8d311a5a369419c8f6d1b4644ea6f2c61b14be37945d84d3f989a34fc7098e8d1d624bf45fe90351e8a3e7c5d08ee11dca45fc7f987eb07ae3fec7b68f371fda41fc4a3812f068200448598c3f21f942ce8599091204a397c49890311e923a0c63d90f11eee32d47508c4f1262397c19c907f1a6e1dbc71c928f19ee3e4c7cd8d62989f446410f90e31c3e363c627904aa1233fcc79b80111ff604bc5d087eb20fe2ff47a2917f1f3e354c33e92d31f4240d4746909121c54bf66a9867d25a64b2a7f9d17f17423e7c7f98c4d1dc245fc7ac8d530cfa4b4c7d08bfd17423e7c7a28e1325fa3924937918d223243e423e8db11a8247bc8464e49989a3b84772917f1aa619f49698fa117fa2e847cf8f45206a384c7248d530cfa4b4c7d0861b1c8641b47bd8bc51d91392688c921f21c53fce75e8e5f12623fcc82e83a31d8d45fe60591e899ef34ec0168cf70df645fa721cd3b190638e43c38579005a33dc37d8be11c863924852918121a207ec8de4ee197fa2e847cf8f45189a3b8475981190a3a009c0da8fdb254a3aec9178e53231a39f488c4ee197fa2e847cf8f45206a3a346a9867d25a63e846058fdb1dc24a9477687eb07ae3fec79b907f128e04bc008910b2166409431690911cbe24c47a48c7b1eee32d47508d8f19820bd457a921a9ddb2ff481a8c4d1dc24a947cf8ba118163f6c7098d530cfa4b4c7d08e531d922f1475e8e5f12623fcc82e8eec9cfb3d646a9867d25a63b247d08e7d189a3d6497e90f908fa36c41e48c1ca1233af4848921f1eaa1e1c88c4bc5a5fa49545e24ee197fa3d146058fdb1dc23db419c90a1225a3db49178a4921b53b868968bfd1f3e2e846058fdb1aa619f49698fa11e8a40d46268e131ca63b2477083a325363af497e925d1f862fc48c18ab314924362770cec714be0aa47908be11d7a1e1c97e911921e24934770821b1bd248ea5d0cbfd1e8a3e7c6a9867d25a63e845d08b45206a4a2488c924d24323d046d78c471dbe3fd2772c027036a412a76dc2751db63b9494c8f489feb1ac413a8f45190638e4952855d1fea42745c48e43216e3d14605922d1fb53e7e7cf8edf18293e7e6048fa2a1fb49bc9174c1597fa302c7ed8b4518a631447a290351aa619f496992871f421ac460a87eb07ae3db487e8f9f0672124c77d9261254a48bc8508a4923ad) (q (ReplayFast.packedGroup 6 0x37ac956911923b2163c4e092f91d923efc3f58ffb1eda43dc77492df025e135c7b88ddaa213442460492ac98d72ff46e94e8d9d1a374e6488c931a7e374c6358f591cb638c43a8915d21722e2474f800b128e1b048a38cad23ca3ca472e8f8b1d662e645fd8cac97333d146428c61173246d47e1836b08d61a2c4588c3121ba41dc9008ebb1c2e3bdc65192a4973332446498d3f1ba63a7c0058c6b1eb21d4472d8f8b1d6639747948e3122ba451c6568c8518c246d47e1846b116230c486e90771d762e6470b92a519464a1c7d08a5b216a36ea7accf591e8a32b47438d530cfa49927accf591a7e374c74f8c6b180a03546308fc318ca39648ae8fe31b623af46a9867d17aa34fc6f68cad1c2a39746e98c6b1d3e4b4c7648fa125ee0f2490d8c07021a41cc93483071a96471a602cf59192632446e98db7195a30146d44e5d9a7e374c74f800b18d639747588f8a9cb3324c69f8c9122ba374c6358db71d3e32b46a9867d235a42d49028fc318c203546028da8a2bb45746564dd39ba634fc5a28cad1cb24ad49028fc317f63d149738d3f168a354c33e91ad256a44649269109180e48147e191e9180a4ab406a8c971e494ad695a8f451aa619f47439264a56b4ad46038d3f191e0c945a58c85168a48147e18aa705ce47a46d18d3702d22ec426c864d140e08ec8978c11263637747869125052a3cbc1908d969d633ac46c452b5968a301c8f492b51a7e05a469b8d85154e38d49818e5d06f610243298ee6a6074c0c8578f8f1b46460a95ad2051f85460e8c192b49cb332b45fd9034995b32b46248c6b1a7e396485c87eb22d6431482e8c791a42350c88c90091d523acc8f48847184e315a862cc91192634fc8b590b90fd63a7c0059147218a44e47e28c91192634fc72c90b90fd6451c89c8e9f23c23384984918f2012300498e91e89f8b3d147e28d3121aa30d469890d51b0a39647d5930b005a4c0c2508bd320ce3e548cb8fc322ce3a0c75992510abe272c7824c35a23230d469f8e591d3e002c8948b5921b21a5c5cf4c35a60630d49288eb3108e2b746138c56986b34fc72c90b90fd63a7c0059197201212848c750099a7e42e45748e9f0016402461a8e2c98d734fc7fc8c6aa2d732446498e651a7e45ac642903521721fac5748e9f0016451c86291391cb247847e292431a0231e46908d3d21b243048174cad9ba634fc6478b451aa619f465691031a7e32b48ac8b451a763f8c9198d530cfa4b4a919cfa1246634fc7f18f170fd643d463f83d70b1e2d14358930122b2354c33e91ad1f7a34040dd8c6925ba40946008fcd23c647fc92d8fc317fe4ab4966862d05ea387c04d810d2236363c7ed8a6720954b368848751259947fe93491fea3c72f548ec8bff25593ef669f8f171ff61fac2c78b450d624c048ac8e591aa619f48d68d8526063ef48f18c0123d23d9c8e89025197e446c5ff8fd0997f324c6489269197e459a8f1cd3f17aa2d143588d8522b24c0c7de930123b24ab48f18d0b252a30341f2926922ce44b483a5233a23248cc6bd8d0117fe34fc98091591cb2354c33e91ad255a49148848c53202d34ee69f8cad1a7644648b592e1260245645a28d530cfa4c0c9598d530cfa46b4679910917fe4ab2959d2b325a63e82881d0351e8a4b848819119249a441c7eb8d3f168a2edc88191190bce4c046a9867d235a4b849269109255a43846ff8dfd20923f0c8ac8c0d17ea4a8c920829b1cb222dc8c98be90a922fac5f290251b061c5470f900518de4a32802d1e9200a363c9558d37071e326c2978cff1d91360e72c8d8324fe3f6c9238f5120b94906934924110e24b7c8ab52a3968a2edc6c2930323d24a8c98e8f8f074634cc6e74fd79fae4b4c7d051039a7e39949708c852602456471c8b451aa619f42c78f170fd63db485b84d7067231a488181bb064a2ec46d68ea11d123cc49698fa09e63354c33e91ad1e623ffc6f593031c3242b27ffd109181a4ab2798cbd523b2303495651039b0a4c0c8819167005a2f4c7984c539a7e314c3a88ffe98a7397c7fd83bf0016251c3f58c5318a238e46729055219638c48f98751246e4b9456f8f751e52477c73c8d989af7361498192a3225a3e3c6bd8c0123d14b7664791251e1a0a542ed92dd1dfe4cb43da8d96a237354c33e8deb0136043488d8c4324fa3522621c5e118863b227decd3f0ea238c47de92cd1e62459a7e6cd8324fe3f32959cbd523b24aca69dcd3f22d645646a9867d1a7646646c192d31a7e3c5c0dd858f064a3db426b8dad1d424b849808b451aa619f48d68bff255a43fc8848deb1c3242b28cccd3b22d6354c33e919925a63e828cccd3f17aa466469f8d0118d24a942c78de51fb606ec1928f171eda135c6d68ffb077e0f5c78692e10d62456474c8731249d46662c78de51fb645646808c69254a46640dd83251e2e3db426b8dad1d420f5c78692e12602354c33e91ad17fe4ab48ec9109021a363c75282f5204a16c414a85db1e5d493e927902505ce0a542ed8eff25ba3cbc3da907098d33c5c3f58c6920e932b66a9867d25a64b2a670cc911a7e399472c8e3900160a7c1fe8ce11f2a32b465790d3248634ac68b90d4a3c334fc72c90b90fd62ba474f800b0b761ad47ca930923c2430606a87511c593f1669f8e65190a3f149218d2b21a943fe5ea8d3f1f42) (ReplayFast.packedGroup 4 0x1bca300c6e94de59bca31246f28d530cfa4b4c6e98db717fa40d2969d2d3259531266248edf1926324469f8dd31cca3a7c7bb90b91712397c75e8bd51c222ff47a290350fd6451c6408d530cfa4b4c7d092a5243e44642bc8c0b21d63d2c7ed4e119ba634fc5fe8f451c2232041aa84c7116231846dc91bb1f861e1c6fa90ad118644625eacbd52435397e69f90b90fd63a7c4a386c11cbe3c8419d8931053e47da6dbcedf1a7e39946e988dd190236dc7f191ab1db6302c7ed4db79e8a2ff46e94de59bca324c6e98db7181241a290dcd531d3a486a834cc9120d23e1c33e91ad216937966f28f4518d6354c33e92d325961ac451b8d371aa619f49698edf25ad34de88c8d371dbe374c6058fdaa5af34fc7328bd51ba631ac96592d71ff6251c71c8de51e8a32143f590b70d624a4451b8e5f1f422d1481a8bb7254a126485e8bf51812302c87592ad1fb6476417e8f6d1d66371c75c8d8f19822fb43aa90f11c2647aa7b6cf6d06723f7469990d49bcb2ff46e94d379a7e321469b8de50c3605a45f08da50fd60f5c7b690d50672369c76c913098d7374c6358f45206a354c33e91ad25a64b2c8848bd51ba634fc7468c8f168a354c33e92d31f4248147e18c09249a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180000000000000000840000000040402000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180000000000000000840000000040402000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [8,34,49,58,66,102,107,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b51,b53,b87,b88]) rfl
