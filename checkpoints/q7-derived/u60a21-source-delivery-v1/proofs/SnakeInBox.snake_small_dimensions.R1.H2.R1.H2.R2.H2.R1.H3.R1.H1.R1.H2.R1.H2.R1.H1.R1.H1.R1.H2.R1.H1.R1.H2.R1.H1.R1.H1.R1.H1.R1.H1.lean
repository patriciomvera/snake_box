import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 42414448713)) (.fork (leaf 70926621089897) (leaf 123709085573321))) (.fork (.fork (leaf 4538779) (leaf 70927023743041)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 43354087511)) (leaf 4301323)) (.fork (.fork (leaf 647) (leaf 127005338443943)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 470624609051)) (leaf 100615985488007)) (.fork (.fork (leaf 16480603444543774819) (leaf 1143928535577249675704961974350)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 54696447) (leaf 118210990497927)) (leaf 4260193)) (.fork (.fork (leaf 55761537) (leaf 124806046703747)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 16084264681195659291)) (.fork (leaf 140204713140347) (leaf 4407779))) (.fork (.fork (leaf 85216110829595) (leaf 841863304062557166928214507588)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 116008879808643)) (leaf 54876693)) (.fork (.fork (leaf 14844279480323) (leaf 55040553)) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53328528777233)) (leaf 4227373)) (.fork (.fork (leaf 21441483431939) (leaf 123709085556937)) (leaf 4227445))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 48930482233367)) (leaf 16480616639220310139)) (.fork (.fork (leaf 631) (leaf 58384705)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4227345)) (.fork (leaf 101716972740661) (leaf 53975463))) (.fork (.fork (leaf 4391269) (leaf 4506059)) (leaf 4407799))) (.fork (.fork (.fork (leaf 4276485) (leaf 59930430972003)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 48051224604) (leaf 30239724216359)) (leaf 124801348558915)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 58384657)) (leaf 16516663028425121947)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 438945358537)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4424137)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 29138736029701) (leaf 53332555702301)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 466194883345)) (leaf 4432411)) (.fork (.fork (leaf 135805190037703) (leaf 911196409186092210183895384112)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 119311039013063)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 138001260109979) (leaf 1064700371882249584611597336622)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 5014111)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 113811198697607) (leaf 822053844696854088489839919116)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4571543) (leaf 4391297)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 138004481728715) (leaf 99517815234611)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 141303956119745)) (.fork (leaf 67623924883483) (leaf 85218258296859))) (.fork (.fork (leaf 4424185) (leaf 441898509007)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4440499)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 99509896388629) (leaf 15971647750865510403)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 463107498759)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 127007486189767)) (leaf 671))) (.fork (.fork (.fork (leaf 51809779796) (leaf 119310501748873)) (leaf 107211175518211)) (.fork (.fork (leaf 57613155) (leaf 643)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4260175)) (leaf 138003407855771)) (.fork (.fork (leaf 442301211343) (leaf 55237185)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 467671458581)) (leaf 95111849811981)) (.fork (.fork (leaf 66526426865689) (leaf 4243781)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 119311039013061)) (leaf 4522421)) (.fork (.fork (leaf 4473321) (leaf 625)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 476933612333) (leaf 713101823203226734181090525200)) (leaf 4276521)) (.fork (.fork (leaf 57416523) (leaf 437468783299)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 62128917192721)) (.fork (leaf 133605897822307) (leaf 109410601984131))) (.fork (.fork (leaf 4325685) (leaf 133605898084451)) (leaf 55958169))) (.fork (.fork (.fork (leaf 673) (leaf 58384719)) (leaf 4587977)) (.fork (.fork (leaf 44) (leaf 70926084202601)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440469)) (leaf 4424161)) (.fork (.fork (leaf 623) (leaf 4243741)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4407727) (leaf 54712833)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 58384693) (leaf 29139004465157)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4522489)) (leaf 35738356211759)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 67627415068771)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1143923699357457876775989264462)) (leaf 4588031)) (.fork (.fork (leaf 4235779) (leaf 56302275)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 141304358985967)) (leaf 139100905971885)) (.fork (.fork (leaf 96214716899367) (leaf 16084304263614980227)) (leaf 4506085))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 54368727)) (leaf 4210999)) (.fork (.fork (leaf 62127843385361) (leaf 140200551833759)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 713101823203226734181224775696)) (.fork (leaf 458543538941) (leaf 11545744547843))) (.fork (.fork (leaf 55530505183301) (leaf 55974555)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 4407763) (leaf 66528440148023)) (leaf 54494462076)) (.fork (.fork (leaf 136905641205941) (leaf 96211495673871)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 62129856700463)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 4374801) (leaf 76424849481731)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 58384681) (leaf 43433863553039)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 128106594902153) (leaf 693292363247137775041065943048)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 871577492225609515379708264480)) (.fork (leaf 4473315) (leaf 140204577906811))) (.fork (.fork (leaf 136901614280873) (leaf 688339999733990172990103502854)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407687)) (leaf 128104447402121)) (.fork (.fork (leaf 112707257344069) (leaf 58384737)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 57252663)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4227457) (leaf 114912724066501)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4587983) (leaf 4260151)) (leaf 464315605771)) (.fork (.fork (leaf 121509793800269) (leaf 135805726941411)) (leaf 471966950177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 70922862583841)) (.fork (leaf 30238247673863) (leaf 103916265447477))) (.fork (.fork (leaf 4538769) (leaf 466060649233)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 54893079)) (leaf 99509627953173)) (.fork (.fork (leaf 137997233119323) (leaf 141303956119769)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4260119)) (leaf 4309265)) (.fork (.fork (leaf 4473237) (leaf 67626072694811)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 29139004497941)) (leaf 140202833862815)) (.fork (.fork (leaf 129207986053219) (leaf 4506057)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1193447346517305449837751713954)) (leaf 48933703852101)) (.fork (.fork (leaf 42682916941) (leaf 66526963769429)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4506097) (leaf 138001528610971)) (leaf 57088803)) (.fork (.fork (leaf 44535523123217) (leaf 68726792429613)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 62127843418185)) (leaf 68726792233005)) (.fork (.fork (leaf 100617059377319) (leaf 21442020302851)) (leaf 4407803))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 673482904471784551806394269704)) (leaf 131407277777123)) (.fork (.fork (leaf 105015642808479) (leaf 1129071441495734758279226654792)) (leaf 4374825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4276553)) (.fork (leaf 4211023) (leaf 106115288703129))) (.fork (.fork (leaf 4571561) (leaf 39058595863)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4505987)) (leaf 4505993)) (.fork (.fork (leaf 4440475) (leaf 4571575)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 54548973)) (leaf 123709622493385)) (.fork (.fork (leaf 123709085573265) (leaf 55630449)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4555249)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4456905) (leaf 4440525)) (leaf 44532435656717))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 134702322065461)) (leaf 57039645)) (.fork (.fork (leaf 139105067245789) (leaf 4374837)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 141304358969585)) (leaf 98416693764227)) (.fork (.fork (leaf 128107132035271) (leaf 53025075)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4456937)) (leaf 114912724033613)) (.fork (.fork (leaf 106115691372719) (leaf 53221707)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 469416502039)) (leaf 4407719)) (.fork (.fork (leaf 76425118900227) (leaf 1228113899115955198962762645616)) (leaf 102814740209691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 135804653068439)) (.fork (leaf 4424105) (leaf 47832447000599))) (.fork (.fork (leaf 57056031) (leaf 4473337)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 54139323) (leaf 70926889607277)) (leaf 46732801122309)) (.fork (.fork (leaf 4522451) (leaf 64328745918563)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 41743278143)) (leaf 58384647)) (.fork (.fork (leaf 53330676293661) (leaf 14844950634499)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 58384687)) (leaf 136904298930377)) (.fork (.fork (leaf 52212482138) (leaf 125909316690019)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1138976170883411369896294056012)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 123709622493337) (leaf 45099130993)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 56679153) (leaf 4465183)) (leaf 128106595147973)) (.fork (.fork (leaf 127007083520135) (leaf 141302345474265)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 54628696190)) (leaf 4407759)) (.fork (.fork (leaf 4473239) (leaf 445120127705)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4571523) (leaf 127004935774343)) (leaf 53330676293649)) (.fork (.fork (leaf 96218744217647) (leaf 1188490447982663666200514658400)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 110512261177481)) (.fork (leaf 132506789388457) (leaf 127005338427527))) (.fork (.fork (leaf 59930162520133) (leaf 16084238292916330507)) (leaf 4456879))) (.fork (.fork (.fork (leaf 154) (leaf 29140078338053)) (leaf 135804250415255)) (.fork (.fork (leaf 55528894341157) (leaf 105015105904783)) (leaf 4391281)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 89619526868995)) (leaf 635)) (.fork (.fork (leaf 130307497500845) (leaf 140204444672215)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53689057392)) (leaf 87420906365063)) (.fork (.fork (leaf 31339638497305) (leaf 4268551)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 55990941)) (.fork (leaf 4358501) (leaf 55089711))) (.fork (.fork (leaf 119307280507017) (leaf 95110776004621)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 4506029) (leaf 69825498701903)) (leaf 137997233119347)) (.fork (.fork (leaf 53008689) (leaf 1247920940039705221737177874552)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 141303419363537)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 141304224751841) (leaf 4440571)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 54352341) (leaf 100615985504407)) (leaf 4440557)) (.fork (.fork (leaf 437334549187) (leaf 141304224768237)) (leaf 61028197523471))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 124802288148579)) (.fork (leaf 59928820162629) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 55531042021381) (leaf 51132727140421)) (leaf 4399639))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 54430590853123)) (leaf 57645927)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 139104664461493)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 138004481400955)) (leaf 132507057627309)) (.fork (.fork (leaf 51407077454) (leaf 4489713)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 102814740275227)) (leaf 639)) (.fork (.fork (leaf 4243811) (leaf 4465183)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4243813)) (leaf 4506055)) (.fork (.fork (leaf 55614063) (leaf 4243717)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4325665) (leaf 1208304440340565946931072008296)) (leaf 35736342749201)) (.fork (.fork (leaf 443643552467) (leaf 141304358904033)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 54319569)) (leaf 141304358772929)) (.fork (.fork (leaf 44535388905489) (leaf 105014032031887)) (leaf 58384669))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 138004750229731)) (leaf 51944013910)) (.fork (.fork (leaf 56482521) (leaf 89619258433539)) (leaf 133606032564323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 18143888236557)) (.fork (leaf 112711552868493) (leaf 136904835899561))) (.fork (.fork (leaf 58384741) (leaf 1238016210762704572061983604852)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 601) (leaf 38521659407)) (leaf 70926620696633)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4538775)) (leaf 4243821)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 734096635537178628)) (leaf 57449295)) (.fork (.fork (leaf 54663675) (leaf 53286355050)) (leaf 4505997))) (.fork (.fork (.fork (leaf 55450203) (leaf 1138976170883411369896697168012)) (leaf 4440573)) (.fork (.fork (leaf 136904298930329) (leaf 140202699514015)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 134702322573365)) (leaf 70926084153425)) (.fork (.fork (leaf 4588021) (leaf 53332690001999)) (leaf 55056939))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 131404458745903)) (leaf 124808194449539)) (.fork (.fork (leaf 4407767) (leaf 5021876)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 16512123694669062235)) (leaf 434515632827)) (.fork (.fork (leaf 461496689413) (leaf 1178586625400023222798062420060)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 67627683438643)) (leaf 4391289)) (.fork (.fork (leaf 141303956250817) (leaf 66528305913909)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 478410187567)) (.fork (leaf 64327403610181) (leaf 112705378295877))) (.fork (.fork (leaf 112706183635021) (leaf 451026428647)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 140204578791547)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 140204578660475) (leaf 56875785)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 24740957921293)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 92918464454791) (leaf 1218209169838954549289179250796)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 132506252353741)) (leaf 53332555767885)) (.fork (.fork (leaf 4588027) (leaf 47380054034)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 58384765)) (leaf 4260215)) (.fork (.fork (leaf 57465681) (leaf 136904835670185)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 136905775440055)) (leaf 70926620958785)) (.fork (.fork (leaf 96214716899371) (leaf 4366867)) (leaf 140204578398331)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4260121)) (leaf 96217938911367)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 461630923525)) (leaf 55433817))) (.fork (.fork (.fork (leaf 57793401) (leaf 931005867666333557035696324664)) (leaf 110512261111943)) (.fork (.fork (leaf 100617059360903) (leaf 1105924)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1228113899115955196763739390064)) (.fork (leaf 70925010214945) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 43891023967)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 139104933028021)) (leaf 4407703)) (.fork (.fork (leaf 4473267) (leaf 4342041)) (leaf 39033669476355)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 817101480593356630685620125706)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1257824460501553204927940493436)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4374829) (leaf 42951385169)) (leaf 136905775440087)) (.fork (.fork (leaf 123709890896077) (leaf 119311441272983)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 35738221977645)) (.fork (leaf 55204413) (leaf 4555257))) (.fork (.fork (leaf 44964896879) (leaf 4588003)) (leaf 56892171))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 911196409186092210184164016176)) (leaf 98)) (.fork (.fork (leaf 4374789) (leaf 138005018534011)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 141304224751857)) (leaf 55401045)) (.fork (.fork (leaf 16516610251866202171) (leaf 454113813233)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 92919001391241)) (leaf 4260161)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 633)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 54483429)) (.fork (leaf 48856629288) (leaf 585))) (.fork (.fork (leaf 134702591025205) (leaf 881482221023039860632889884708)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 460020114175) (leaf 137997233119339)) (leaf 4497955)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 34636696870927)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 51272843340)) (leaf 80814775779332)) (.fork (.fork (leaf 42334217707533) (leaf 119311307448473)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 57285435) (leaf 4292929)) (leaf 439079592649)) (.fork (.fork (leaf 123709085556881) (leaf 120406926254107)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 451160662759)) (leaf 101716973658265)) (.fork (.fork (leaf 53565813) (leaf 70926621089889)) (leaf 599))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 96216999387271)) (leaf 105015105675311)) (.fork (.fork (leaf 124805644050563) (leaf 1208304440598833875863278780520)) (leaf 137997233119291)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 125906229502117)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 131403384971431) (leaf 4292993)) (leaf 4268551))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 2698708711537573147103288501221146424141955106)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 132505178595533) (leaf 56515293)) (leaf 137997098901611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4571545)) (.fork (leaf 99517816021045) (leaf 33538661785629))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4473305)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 4506095) (leaf 140203907735759)) (leaf 29140078370853)) (.fork (.fork (leaf 99515801968661) (leaf 649)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 132506252353743)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 72022507954179) (leaf 5218508)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 123709622395033)) (leaf 62129454227497)) (.fork (.fork (leaf 120406926319643) (leaf 138005287166179)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 70926084186217)) (leaf 105015105871919)) (.fork (.fork (leaf 4440533) (leaf 52642485)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70926084087873)) (leaf 40669405231)) (.fork (.fork (leaf 15940171481205268579) (leaf 112707257475149)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 56335047)) (leaf 132507192074449)) (.fork (.fork (leaf 42686259806) (leaf 130306155323469)) (leaf 54680061))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 141303956250849)) (leaf 72022507970563)) (.fork (.fork (leaf 16516663028424859803) (leaf 57432909)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 85216110813211)) (.fork (leaf 130) (leaf 4276581))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 58384753)) (leaf 53942691))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 124808731320451)) (leaf 54430456635395)) (.fork (.fork (leaf 50601672770) (leaf 133606435217507)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 84122371432583)) (leaf 103915460059181)) (.fork (.fork (leaf 105014032031895) (leaf 4538849)) (leaf 4260129))) (.fork (.fork (.fork (leaf 4456857) (leaf 4555259)) (leaf 4325661)) (.fork (.fork (leaf 118208171548823) (leaf 132506252353737)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1228113899115955198964373520496)) (leaf 52883652708)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 123710025179345)) (leaf 4227333))) (.fork (.fork (.fork (leaf 4227393) (leaf 122610110881991)) (leaf 56171187)) (.fork (.fork (leaf 53823291506) (leaf 443777786579)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 55810695)) (leaf 99517413531813)) (.fork (.fork (leaf 4522423) (leaf 53331750395921)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 140204578824415)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 70927023611969) (leaf 54499815)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522461)) (.fork (leaf 16079734143533146123) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 85214097530899)) (leaf 39035280089091))) (.fork (.fork (.fork (leaf 58384713) (leaf 440556167885)) (leaf 141304358985975)) (.fork (.fork (leaf 53795217) (leaf 58219437)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 136904298930389)) (leaf 455456154355)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 62127843434573)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4260137) (leaf 66527500738633)) (leaf 45501833335)) (.fork (.fork (leaf 641) (leaf 58039191)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 136904835899593)) (.fork (leaf 4555201) (leaf 4456849))) (.fork (.fork (leaf 136905372803241) (leaf 139105067032699)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 475054334761) (leaf 134702322327605)) (leaf 132505178546321)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 137996964618331)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4334095)) (leaf 134705007239381)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 72019286745091)) (leaf 4456945))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 135805324288227)) (leaf 4292939)) (.fork (.fork (leaf 110511187435657) (leaf 130304812884013)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 140200551833775)) (.fork (leaf 83022322917507) (leaf 30239724199943))) (.fork (.fork (leaf 49796268086) (leaf 70926084202577)) (leaf 58383297))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 47782756376)) (leaf 138005018599603)) (.fork (.fork (leaf 127008828317795) (leaf 131405666967751)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 95119232573485)) (leaf 4391241)) (.fork (.fork (leaf 4292909) (leaf 1138976170440675999679115264076)) (leaf 4440493))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 16476112489837125755)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4522431) (leaf 99509896421429)) (leaf 54172095))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4456897)) (leaf 70926889525345)) (.fork (.fork (leaf 118208171532423) (leaf 57072417)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 53598585) (leaf 62129722662957)) (leaf 52822711)) (.fork (.fork (leaf 45636067449) (leaf 53332287234073)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 113810124955783)) (leaf 66526426767385)) (.fork (.fork (leaf 4489679) (leaf 141303419347177)) (leaf 4301323))) (.fork (.fork (.fork (leaf 55941783) (leaf 128107668971721)) (leaf 121510330736837)) (.fork (.fork (leaf 4538777) (leaf 119311441666201)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 80823165411331)) (.fork (leaf 4522463) (leaf 16079760531812474907))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 30239321546759)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 51132995575837)) (leaf 645)) (.fork (.fork (leaf 4530727) (leaf 136904835915945)) (leaf 4260225)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4342033)) (leaf 4538783)) (.fork (.fork (leaf 4489697) (leaf 66528037642341)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4588005) (leaf 4374817)) (leaf 4555181)) (.fork (.fork (leaf 4522497) (leaf 66524279119897)) (leaf 15935667331822084195))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57826173)) (leaf 91818818592899)) (.fork (.fork (leaf 44535523156041) (leaf 134702859460661)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4342021)) (leaf 4440531)) (.fork (.fork (leaf 141304358969569) (leaf 4440501)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 901291679798411096616602468428)) (leaf 615)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 767577834835439091427274276902)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 121509793800333)) (leaf 114912724066449)) (.fork (.fork (leaf 4506031) (leaf 713101823203226734181224775704)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 127005875364007)) (.fork (leaf 55073325) (leaf 62129722695761))) (.fork (.fork (leaf 138003407790235) (leaf 990405230067978467210733617168)) (leaf 4210959))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 226)) (leaf 132507192058031)) (.fork (.fork (leaf 4276565) (leaf 4522395)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 55417431)) (leaf 54532587)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4211019)) (leaf 5218380))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4309289)) (leaf 4530727)) (.fork (.fork (leaf 130303739076653) (leaf 4309347)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4456873)) (leaf 4440461)) (.fork (.fork (leaf 4424177) (leaf 57730333745221)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4292893) (leaf 62127843434569)) (leaf 123710025179351)) (.fork (.fork (leaf 4489725) (leaf 106115557138605)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 96210421866511)) (leaf 5014110)) (.fork (.fork (leaf 4276505) (leaf 4424089)) (leaf 4522389))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 123709085573325)) (leaf 4424157)) (.fork (.fork (leaf 4473335) (leaf 124801751212099)) (leaf 72022508003331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66528306044981)) (.fork (leaf 136901614297269) (leaf 53332287348761))) (.fork (.fork (leaf 129207851573347) (leaf 101717107974297)) (leaf 4358529))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 827006209981051255601953849358)) (leaf 136905372803303)) (.fork (.fork (leaf 57662313) (leaf 70927023808609)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 16512158879041937563)) (leaf 437603017411)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4489645)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4489723) (leaf 1084492905179650891422031331382)) (leaf 53331750412361)) (.fork (.fork (leaf 439213826761) (leaf 66528037642313)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 44025258081)) (.fork (leaf 4506001) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 124807791796355)) (leaf 4571547))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 432904823479)) (leaf 58384717)) (.fork (.fork (leaf 57105189) (leaf 72018481422339)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 12645390409731)) (leaf 4309317)) (.fork (.fork (leaf 4227437) (leaf 43435608825863)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4440541)) (leaf 46843117578)) (.fork (.fork (leaf 68727597867061) (leaf 455321920243)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1188499817268455153417690808416)) (.fork (leaf 4424129) (leaf 4243805))) (.fork (.fork (leaf 55220799) (leaf 1109252612881106658073752371264)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 132506252353681)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4563499)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1119166712108022117865006071876)) (leaf 124802288083011)) (.fork (.fork (leaf 453979579121) (leaf 1267728283084220674327277469824)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4211043)) (leaf 114912455172233)) (.fork (.fork (leaf 4358441) (leaf 140203907735783)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4424081)) (leaf 136905372803273)) (.fork (.fork (leaf 31339772813353) (leaf 1163730740281207899548793618518)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 470893077275) (leaf 679)) (leaf 4309253)) (.fork (.fork (leaf 136905775308983) (leaf 812149115899509319876720754696)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1242968575345848894931856703606)) (leaf 16516627844052246619)) (.fork (.fork (leaf 58203051) (leaf 141304224686305)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4407775) (leaf 140200686117023)) (leaf 87421443301511)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132507057823917)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 138004481728683)) (.fork (leaf 473577759523) (leaf 657))) (.fork (.fork (leaf 139105067229307) (leaf 762606125262424593148619816980)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1134023806189564056888371396682)) (leaf 53778831)) (.fork (.fork (leaf 464852542219) (leaf 70925010313249)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 732911281978507899821858521096)) (leaf 80823433846787)) (.fork (.fork (leaf 58384665) (leaf 43431850270727)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 57596769)) (leaf 127008023060679)) (.fork (.fork (leaf 4342091) (leaf 69827109511223)) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 91818415939715)) (leaf 37934560485379)) (.fork (.fork (leaf 96210421899303) (leaf 139103322218709)) (leaf 4456953))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775325399)) (leaf 55253571)) (.fork (.fork (leaf 68727060930605) (leaf 35736342732825)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1010224359954776731096469012504)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 124802288099427) (leaf 53328528744465)) (leaf 4522465))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 648721082183211673325238550535)) (leaf 58384685)) (.fork (.fork (leaf 18143888236565) (leaf 4489631)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 70926889590897)) (.fork (leaf 58384761) (leaf 4489665))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1049828770395719859609753681960)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 688339999733882083300511727622)) (leaf 4391267)) (.fork (.fork (leaf 117111747322053) (leaf 46734412161093)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1178595087880760525202285363292)) (leaf 72019286728707)) (.fork (.fork (leaf 4358513) (leaf 46574649350)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4588009) (leaf 72019286777859)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 128108608643271) (leaf 54843921)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 64328208916533)) (leaf 139105067245805)) (.fork (.fork (leaf 107211712913411) (leaf 35738356146207)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 96210421899279)) (leaf 67627146567723)) (.fork (.fork (leaf 66527500738601) (leaf 113810124972175)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 132506789404873)) (leaf 53331750395977)) (.fork (.fork (leaf 457201197817) (leaf 4538831)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4440523) (leaf 478275953455)) (leaf 67627683438675)) (.fork (.fork (leaf 122609976533143) (leaf 4407695)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53401953)) (.fork (leaf 119307280507029) (leaf 7129))) (.fork (.fork (leaf 48453926946) (leaf 132506789388489)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 4538829)) (leaf 62129453998121)) (.fork (.fork (leaf 4587981) (leaf 140204578889967)) (leaf 822053845287149898848545570828)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1129071441200555326253214793800)) (leaf 35737953558581)) (.fork (.fork (leaf 56548065) (leaf 57990033)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 455858856691)) (leaf 443509318355)) (.fork (.fork (leaf 122609976598687) (leaf 135804250415303)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 106115288703145)) (.fork (leaf 55530505150469) (leaf 4506065))) (.fork (.fork (leaf 56122029) (leaf 119311441764563)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4424189) (leaf 4972590)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53330676293663) (leaf 1049843277800703140339202981928)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 87421577519247)) (leaf 4210967)) (.fork (.fork (leaf 123709622509781) (leaf 4358445)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 42280214599)) (leaf 120407194820635)) (.fork (.fork (leaf 713101823203226734181224742928) (leaf 1158785629363652716749034913876)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 133)) (.fork (leaf 56908557) (leaf 473711993635))) (.fork (.fork (leaf 4506083) (leaf 140203773255855)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 133606166782051)) (leaf 68725718556749)) (.fork (.fork (leaf 54909465) (leaf 577)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4243757)) (leaf 56531679)) (.fork (.fork (leaf 47834058006599) (leaf 57482067)) (leaf 4473301))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 56695539)) (leaf 35737953542169)) (.fork (.fork (leaf 4325697) (leaf 18144022454287)) (leaf 140204310323415))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 55530236715013)) (leaf 16079778123998781467)) (.fork (.fork (leaf 17043571204103) (leaf 131403384938543)) (leaf 4555235))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 460154348287)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 128107668906183)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4456911)) (leaf 102814739554331)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 469148033815)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4522393)) (leaf 47833655336967)) (.fork (.fork (leaf 53331750035473) (leaf 51129505521691)) (leaf 54729219))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 16512158879041675419)) (.fork (leaf 53959077) (leaf 458677773053))) (.fork (.fork (leaf 122) (leaf 57809787)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 52828443) (leaf 99513654517813)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 140203907735727) (leaf 44535522664463)) (leaf 16512106102483017787)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4456929)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 127008828350631)) (leaf 54122937))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4391285)) (leaf 4587989)) (.fork (.fork (leaf 4432411) (leaf 53762445)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 39192829977)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4424109) (leaf 40266702889)) (leaf 1148876064014398190837610709072))) (.fork (.fork (.fork (leaf 455724622579) (leaf 48933972287513)) (leaf 44535388905541)) (.fork (.fork (leaf 85218258542619) (leaf 4505991)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 812149115899473287231209766920)) (leaf 35736342732817)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 92919001325703)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1025081454921766890906921844766)) (leaf 4260177)) (.fork (.fork (leaf 123709622509721) (leaf 4292941)) (leaf 4588013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 131403384971311)) (.fork (leaf 4497955) (leaf 56924943))) (.fork (.fork (leaf 4407791) (leaf 137996964552763)) (leaf 653))) (.fork (.fork (.fork (leaf 4571533) (leaf 4473299)) (leaf 464718308107)) (.fork (.fork (leaf 95115071037453) (leaf 1109271653573455062323789299776)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4555189)) (leaf 114912858284177)) (.fork (.fork (leaf 53205321) (leaf 87421577420827)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4325761) (leaf 137997233135739)) (leaf 4456961)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4374849)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 70925010083873)) (leaf 473846227747)) (.fork (.fork (leaf 67626206978075) (leaf 56154801)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 475188568873)) (leaf 85216110796811)) (.fork (.fork (leaf 135804653084887) (leaf 46173003905)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 66527500509225)) (leaf 54303183)) (.fork (.fork (leaf 132506789404841) (leaf 673482905652448238364382052364)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 53331750363153)) (leaf 436126442177)) (.fork (.fork (leaf 58399683) (leaf 70922862534689)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 470356140827)) (.fork (leaf 655) (leaf 70926889590881))) (.fork (.fork (leaf 137996964618299) (leaf 67623924949019)) (leaf 4473241))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 472235418401)) (leaf 457066963705)) (.fork (.fork (leaf 575) (leaf 1124114240803434059977488121926)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 139104127590573)) (leaf 68727329169461)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4522453)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 66524816023605)) (leaf 58006419)) (.fork (.fork (leaf 4588017) (leaf 43433863536647)) (leaf 4456919))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 442032743119)) (.fork (leaf 101716973494325) (leaf 4473257))) (.fork (.fork (leaf 141302345490653) (leaf 85222151577731)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 112706183602245)) (leaf 140204578857083)) (.fork (.fork (leaf 131403384741935) (leaf 48934106112023)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 950815326183454880137596502112)) (leaf 24740152582149)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 42334217674757)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 53385567)) (leaf 4588001)) (.fork (.fork (leaf 4407711) (leaf 110512261243017)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 114912858316945)) (.fork (leaf 46734143692805) (leaf 138003542139035))) (.fork (.fork (leaf 40132468775) (leaf 55531042054213)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 4227425) (leaf 1247918824308831417896466317432)) (leaf 52229017165851)) (.fork (.fork (leaf 58384725) (leaf 4407755)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4440549)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4571573) (leaf 107212249784323)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 127008962797667)) (leaf 4342049)) (.fork (.fork (leaf 137997098901619) (leaf 464584073995)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 139105066262651)) (leaf 665)) (.fork (.fork (leaf 4227361) (leaf 85216110796819)) (leaf 4358453))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 54155709)) (leaf 66526426865737)) (.fork (.fork (leaf 58022805) (leaf 1010224360840251973481320742936)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 476665144109)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 141304358985951) (leaf 4292973)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 53926305) (leaf 1188499817268455151218130681952)) (leaf 629)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 4260113)) (leaf 141303956185305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 56498907)) (.fork (leaf 583) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4571585) (leaf 78624276406403)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4407707)) (leaf 4506061)) (.fork (.fork (leaf 64328477483107) (leaf 85221748859011)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1044890913106860332580175134758)) (leaf 69826572574767)) (.fork (.fork (leaf 130303739125805) (leaf 970595771292620742025836265480)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4407683)) (leaf 4407783)) (.fork (.fork (leaf 464449839883) (leaf 57629541)) (leaf 123709890961617))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 44535388872717)) (leaf 48934106505241)) (.fork (.fork (leaf 53017886822) (leaf 35736342749209)) (leaf 250))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 85218258280459)) (leaf 139103322218701)) (.fork (.fork (leaf 56187573) (leaf 57219891)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 124801751228515)) (leaf 468879565591)) (.fork (.fork (leaf 70927023349823) (leaf 67627817787491)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904298930391)) (leaf 4522491)) (.fork (.fork (leaf 4260169) (leaf 141303419248833)) (leaf 4276579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(monoC true 25 5 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4407751)) (.fork (leaf 4555177) (leaf 55531042086981))) (.fork (.fork (leaf 70926889525313) (leaf 26)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 50467438656)) (leaf 129208120270947)) (.fork (.fork (leaf 55269957) (leaf 990414902064898750246649167888)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53188935)) (leaf 138004481663099)) (.fork (.fork (leaf 469013799703) (leaf 4227369)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 56367819) (leaf 1158785629216065251710269030484)) (leaf 136904835801289)) (.fork (.fork (leaf 95117218521101) (leaf 137997098901595)) (leaf 140202699579551))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4571551)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 443375084243)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4563499) (leaf 693292364427837482149534138376)) (leaf 138001394393243)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 53331750412305)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 4473271)) (leaf 58186665)) (.fork (.fork (leaf 70925010313297) (leaf 1242968575382764907675556167798)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 135804653068487)) (leaf 122608365592731)) (.fork (.fork (leaf 85214097530891) (leaf 732911281978543932467369508872)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24fa736cc5718ba22541034e6b8fb61934733803d061605ac3628e5f0a4a109c23b85371cd30df470e83b89ccf298c3858ae712a23972732c765191e0c82731cc5718ba2fd47208abb00e629744a58e6189aa172a72fc1ad0ad21e243008e5d88fa36f412f4e5b8eca394c6b68bd10b960adc04d4e5996aa395272bc77f1cab23842794e539ca6323c1904e538eca35ac1908c91176939467068e151c9f142468b88f89c9b34646908e4b8a12382c47c4e499c92373c7068a951a361422724c37d19ce346454a8e0f0a11391e5c18e459606390e60383f69c83209c36b4e3f93fa197a71ec1d50cbd38ee583865e9c731ccc32f4e3785de197a71ac8f10cbd38ce281865e9c631a9432f4e2f84b2197a716c47b0cbd38ae021865e9c532f1432f4e278fee197a712c2a10cbd388e32f88a5042d388632f84bf042d387e32f8083042d387632f8b4d042d386e32f8775042d386632f8335042d385e32f8935042d385632f854f042d384e32f8107042d384632f8a43042d383e32f8663042d383632f821b042d382e32f8441042d382632f85231265381e32f80df1265381632f8b9d1265380e32f87c71265380636887709bff0a143b84dfd911e1dc26fdc4a50ee137e603587709bef2fac3b84df59266206c32f4df392660f8432f4df19266279432f4def9266183432f4ded952e24ca6f5c6a9126537a613089329bcf01244994de5979224ca6f1c7fd126537861dd89329bbf270c4994ddd8bd224ca6edc10f1265376643489329baf24cc218854c9bab24cc518854c9ba724cc329854c9ba324cc105854c9b9f24cc59e854c9b9b24cc3b3854c9b9724cc191854c9b9324cc493854c9b8f24cc29f854c9b8b24cc07a854c9b8724cc5dc854c9b8324cc3f2854c9b7f24cc1d4854c9b7b24cc4d7854c9b77197c11981049b73197c22881049b6f197c00a81049b6b197c61781049b6724cc49e843c9b6324cc2aa843c9b5f24cc085843c9b5b24cc525843c9b572dcc3b84da9820a1e6c32f4da7820a0d8432f4da5820a25a432f4da3820a15fc32f4da188f21dc26cfc77100820cc26cec77117860cc26cdc7710fea0cc26ccc77107660cc26cbc771053e0cc26cac77111460cc26c9c771097a0cc26c8c43d017a24ca6c7c43d170224ca6c6c43d0f5224ca6c5c43d06da24ca6c4c5ff0209361e0d581049b0b2b940824d838e1204126c0c2bd020935fe46381049afb14d40824d7b820a03ac51f4d79820a2eb451f4d77820a1f6451f4d75820a0e7451f4d73820a269451f4d71820a171c51f4d6f820a05dc51f4d6d820a2adc51f4d6b820a1b4c51f4d69820a250421e4d67820a156421e4d65820a044421e4d63820a293c21e4d61882a1dc26afc43d0c7604126aec43d03da04126adc43d163e04126acc43d0e9204126abc67308793556229843c9aa730c421e4d5190b610f26a7c4230879353650f843c9a9710f40b880009a9310f455780009a8f10f436580009a8b10f413d80009a8710f444280009a8310f424d80009a7f10f403180009a7b10f45f280009a7710f440980009a7310f41ec80009a6f052c10b4d359272085a699c2171892197a698c21710de197a697c217146e197a696c2170cb2197a695c217041e197a694c2171686197a693c2170eda197a692c2170652197a691c217125a197a690c2170a8a197a68fc21701fe197a68ec217177e197a68dc2170fda197a68cc217075e197a68bc217136e197a68ac21713aa1532689c2170bf61532688c217034a1532687c21715be1532686c4e90661342e05583309a132da41984d078f220cc2682c35b0661340e4b183309a0315342bd821699ff1534095821699fb1534538821699f71534343821699f308142a64cf79672153267ac7630a9933ce18f854c99e324842a64cef8a9a1b544994ced851a1532675c54d095624ca674c54d17e624ca673c54d104a24ca672c54d0e4224ca671c54d05b624ca670c54d11be24ca66fc21702da28fa66ec217155228fa66dc2170d8e28fa66cc21704ee28fa66bc54d124a000266ac54d0a7a0002669cc1d0661334651f8411042d333e51f8a0f042d333651f8639042d332e51f81e9042d332619880850ee1331e3bb8330998b0cc419b877099870cc42a8877099830cc45228770997f0cc407d8770997b14741984cbb965a28fa65cc52f147d32de0738a3e996b2e9c51f4cb38fa628fa658cbe7147d32be40a8a3e995b0f6c51f4cab947e139c0824ca9947e02a40824ca7947e0d5c0824ca5947e257c0824ca3947e15dc0824ca1947e049c0824c9f947e29bc0824c9d947e1a140824c9b947e09040824c99947e008c0824c97947e30440824c95947e20f40824c93947e0ffc0824c91947e280c0824c8f947e18b40824c8d947e2ae40004c8b86620efc3b84c89832e0cc2643cacf066132161568330990722d41984c81899e0cc263fc0010efa28fa63ec001068228fa63dc603000131e60d7800098ef2ba40004c758e1a0002639c2c1000131c6465800098df116c0004c6d80320002635cc09000131a600085910879319e0008a890879319600086a10879318e000803f0879318600087f30879317e00089bb0879317600085dd0879316e0008ac30879316600086e70879315e000829d0879315600084bb0879314e0008081087931460008b4b0879) (ReplayFast.packedGroup 6 0x1e4c10b4e699cd23ac42a6835d042d3ac632f89a3042d39a649986cf0a993a967528e691f32149413a8ea51d623e2413280d1141229dc46e8bed134e2cd47cd8a951b7e371c6e88e21077234747c78e9b0c9a1f6c253871b0afa211447e8157067a33947244e699cd2373c710837d1a520ee2734ca9519ce34b47344f9b84ca03445048a7711ba2fb44d38b3519c233a468d8d2d07723844284872f0b1e309c5cf84951cce19343ed84a70e3615f442288fd02ae0cf46e18dcb1c9311f412f8ae7023d3ac67588e171c4223e469283b89d632a546918d2d11f238641dc4f999f32214c2c78ce71a463ac41b784771c920df43978e151f253e6654a8dcf1c1e385c7cc8f8911f2345c6908f969f33214c2c782eb0e5e0dbc23b8e489f2f14241be8e431f2b0dbc23b4f939f1223e2752c26501a2282453b88dd17da2ebc3268ea5152a33846748e5f084e14dc253871b0afa211447e8157067a3e466e18dcb1ce13a9613280d1141229dc46e8bed175e19346e38dd11d4a371c6df8ce51ce13a9619e815711fa21142be871b094e14dc2138ea50ad13e3e175836f08ee149424a86c5173e2a546138e0f1f1b163c39785089f1709940688a0914ee23745f68baf0c9a1c2c74c8569084e14dc253871b0afa211447e8157067a33947334f89980e20d2721ce4303a1391672280be9f0f284473e4e7781b639da73dcaa11cf5395616e8e549f0b02cc5bb4f838f3a0d8a7c0c96b0b053dfe0988a789efb1a441264f7b88de00ba7bccc1b10953dde2078a0c9eeb18dc0f34f73963a1d127b8c30112013dbe28980d49edb2e443dd4f6b870626327b4c5a502b93d9e242804e9ecb2f344004f638782271a7b0c5ef03313d7e56886f69ebb0ac445c4f5b89a6025a7acc11514ad3d5e336822e9eab30b442b4f53883e28627a8cb270ea93d3e18789149cb318fc72c4f4d83e639627a5cb251cb13d263a78e589e8f0c2472c4f45921a39627a1c8270ddd3d0641388aa9e7f209c2644f3d9cb213c43b84dab9b56396279dc68d1cb13ce61248e589e6f11b472c4f35805a3962799cc191cb13cc64238e589e5f102c72c4f2d94163962795c6351cb13ca60f28e589e4f0d0c72c4e579cb2250c72b4f259cb2044c72b4f239cb2294c72b4f219cb219ac72b4f1f9cb208b472b4f1d9cb2113c72b4f1b9cb2004472b4f199cb230a472b4f179cb2215472b4f159cb2107472b4f139cb2190c72b4f119cb223b43b84f0f9cb213f43b84f0d904e0242785c77b1cb13c264138c1e9e0f209c54f4f05904e1ae2781c82709113c0641385bb08793bfe43d8e569dfb123c72b4efb80b2395a77ccbd51cad3bde4058e569deb0f2c72b4ef39cae00c41984cd399a6395a778ce57109a0cc2777cb931cad3bb63de8e569dd70e1472b4ee9931e395a773c5a71cad3b960af8e569dc71ad472b4ee184d6395a76fc4871cad3b7672c88591cad3b6e72c84211cad3b6650d8e569daf395c3228e589dab395c3ab8e589da7395c1888e589da3395c48b8e589d9f39642948e569d9b395c0728e589d97395c5d18e589d93395c5f08e589d8f395c18283309d8b395c4828330997b32f472b4ec39cae0c7472c4ec18a72395a75fc0ef1cad3af65d88e569d771f7472b4eb98742395a75bc9a91cad3ad6413823a9d671ee4318868b11ba0b5453b819114122ab4287808c9cd72a644c388fd067a2114672857d1cd6129c38d4eb19c86301c175883503a2346c6918e4a9d5f39644e6846d14661e5c756c00f1d5710dc3074e479c8e390c603803d0d3e0dbc1be82eb03a220d47264ea79cfa39dc31e8a11172e036c35d8bd11ca53aa67238dd51ba2372c6e18ea90fb6193474c8dd51b96370c36285251d4e390c6038e471baa372c17581d11d2620d41dc8e4d0a6e0df4213869f0ad20c2c0b58ea49d4f0dbc01e847706160df40b58ea69d532a546708ce71a5a11f412f837d07721a7c29b830b084e2a9c4ec87889d4f338c738c47d1ce2097a752c60104bd3a665318dcb1d313a8e18089011b5e36cc5354ea19c86301c0e8836f08ee14943628e9d0c9a269c5d78b3507723a8470c888111f22e7c41a8c270e5e163a750c2391b9a3a7e15f825e9d3b373474dca631d332b9c12f4e9798ae31746308c6311293a56685820914593a4e7218c071a4a347417581d1106a392a64ece771942327464b8e93193a325c74483209d272ed46b583210eca213c06d4e91972e3a3e35d8bd09d1b390452e8bf5194a328403984ad1576172c5da894b09162b6426a4e8b8e960c82744ce77082e036c481884f0d761d945e88d6d1d0f0adc7404e858e161b142928ce3007a11dc185837d02d63724300825e9d072c9c3aa83249d032d647408c5118a62aec2e5809b0ac53a067208a5d022e252c04d8abb18b2172a72dce43180e0bac0e888351ca139fe73b8e7f0c7a036c72d8c8f0641396e3e0863d172e1aec06d8a111cb539fe73b863d01b6324c1904e7d8f8239de1368e7b939e0adc5ac8e791cf6314c62c8e769cf739ec1a288bf139e0f1415b8bb5013635042e54e7b822e158c52e8e4118a22aec69c8d3b0b962ed43c283c5117d39e662a8c5b1cef2fd47208abb1ceb252c52e4e7386de11dc2924e718c022542735ce43180e391c735853706de109c17581d11cbe20d40b58e5106161a7c1be4e6f8522)) (q (ReplayFast.packedGroup 6 0x383480386c520861422828c90f1309413e1b2884ea09b0644046861105f615f44224db99c3a36e41be504b8c2215f2824c979112d408e4229022a08f0c4c5d450459f121b14821c72f0a4a163c42950419102232281fc5250d8940f629b902aa0773cf45464e619e1e398281cc46106a940de0c080790e4d40d60c0807915f140ce5d78beca06330dc1a58e5b835a3e667cc830b1c8f00f47238e5b06dd40be38d81570afa40b642288fca057211425390298e3615f2813d00d0fa9409674d8a29008d408e17d808c9c8b11dc72280cca0432cac4cc501f8c8e207280ecbc71cae1fe280dc929136140662a0818100f1405e23081b09b73384471085091ce72a547218e730d8935a66b48db31b72381c10e5015823e2cd2801ceab0525404e0d8846104e5404647280f90dba2ff2800c9510c993e6613a816b1f321492802c1b11fff11842154fe584ae36827eccdf108ad39567bf85669d4f024c226876b17760a5441684f71d4d40265fa8abaa00f373c7348a949ff306440468af50a1e29dc5044fef99361d947fd86f50ab610cc49489b1096607146978d2b1a4e347c6538ca3192a35e46da8db71b76384470c8e1d1c420c842e5850911f20df454a8e770e961e147c48fef109e058c39784a70916163c38d8ad9184e15f47318b9f108a22044648a631ff2352c7e382b717a21aec481803516fa081a7fcc33d1ff200d448186bb1cf62f4415b86ff1d0234f410383650e4e186403c81810a8219544368a5111662b3435680d105f6282460b8a7711ba2bd45f689a7166a28a411c811f013e0afc02f839101c2106c543897711de27ec03f81890bb60ec45e082150876401c6de825ea01f191c10c500788fa097c803900f17ea32047628cd11996331c6648d0b19f233c46818cf70d6622b480489851caa251c7ec8c050a663ad47678fe5130a3c3c7ac8fff1476313c2968aa50922016c7c28bdf07aa061402380cd011a1e2c30e500f97ea32047628cd11996331c6648d0b19f2340c45689850a66403c7678eb4a01f24fc6668ccb0db239bc2fc8f85008e26d41f58fb517b1401e5fa8ec50fc2401c5fa900f1fb225b48028bf5180a3b146688ccb200240447628cd119963d648098cc71ef60dec3d9859d1916321c066808d130a22b41ea85d30a6637ec40690030d7d404e7628cd11996331c6368bff1da228b2808c42d1e1e28ec627852d001e331c6458a32a01f2fd47628cd11996251c72a86b3190e342c6635007927e30144b690070dfa0ad4046842d0f663b945ff5007927e3b146688ccf199a332c8008cc71916321c63588ad1466003c225852d0626313c36d90070db23b647378eff1dee3e1443b8191019a011c44183ad13dd403621b8aa4a01716cc0b4500997ea3b1475a8ecf1d72248c56b8fe4a00f3b6c772842d1e1e28ea802cbf51d8a1bf415a88bd011a10b449187b31dd62ffa7e5cd611f95400e7dc86c2a00333246858d03115a26146b087eb0d7e3ebc1064fff9ef63b140ef82f7162602344c280cd10ce340c77b8a2c9ffb3c3c1094ff99a4e329c4b78b7d0e4e01e40c085410caa294445986ad01a2282453b88dd17da3a841034ffb994e327c7528f8b07723fec13280d1141229dc46e8bed134e2cd46978ca71d4a3e2c1dc8e21152a34ac70e837d1a3e38442848d271c3223e47c4872f0b1e309c5cf888104720afc7f784a70e3615f442288fd02ae3254190874b02c6328c2458ad91cc63fe419e4ffb9aea2ed27fccdcb04bd3a967fa852504ea1b147524ff59a56349c68f88530b1e3fd46978d271a3e3fe47c74ff586fa383470a8ff49ff33e2423b88f906de382c72185089d1732546108e8a9fef384c70d8ff58a1223e47c4872e9fe7294432a8541030201e439383651d13327c64d8c951d113fc669884c49fdf1f6c3268a63119222045cf8c270b1e3fbc47c8f891f1e1cbc38585090ad23844213853707713fbe7058e190a120ee4721853706de109c23b85690a4a1b143854fed9e2237146e1842b10c60e5c5d2899f0d463c046ac8d5d1b413fae2ad886d04453a261908e771d12213c5da8d6b0ec93fa632e8d5106593f9e0e08cb505ad3f965ff842c9fc739f45da4fe19a72172a7efc6bb12060c827eec96d056a1cb46b08f11080a1fac7eb82129f473e8c6274fdb9ede0cec5568f0b031d3f667628edb1e623ca4216822316421b7a7ebc43f1f8a08327eacfbd15493f4e7a884d705ad3f46221817f15793f3e7bf8aeb0eba2f62730cf37147539e662f8e611cf1394e20b880709161aec5cb8903109e394a7dbcf5f1f6d3f363968a3a9f971fac1064fc9953a39527e3cd3f1a8a3a027e2cb2b04513f0e6b083ad1f7e3ebc59f4fc19ac20eb47df8faf06493efe6b08e010abe0eb44ca4fbd886e313a7ddcd611b6236b459f8faf15453ee64bc8b989f6f070c5154fb582d216cc36d4fb388c213e27d8cb2b08853ebe5cc897918853eb632386689f571fac4ca4fa9928e39527d3c97904b93e963ea8fa3886e003a7d0c44b0b6600227cfcc4f086e30ea748cc8f19221d945da884f1d213e765cb86ba9f3704e420b8e77120618f442786bb0b0e1d941038c991a7a2ed47408e7d97a20ada753c6971d4e29fc0f78e7c9d4f3a9c10382b71d6334f46a18e809cd339a4758893305021532758ceb10cbe170410b4eb18a9a) (ReplayFast.packedGroup 6 0x448c56c4ea19a963a5c19e8d3d1d423a245f6813911ba239453b8bfd14121b7406880f90d5a2d04155822aa06f27142774e8b94a219547458541206e25ba895cd4b1d2e0cf469e8c9f199633347508e8917da04e446e88e514ee2ff450486dd01a203e43568b41116608ac88a82ab085a24fc7728e6ea253237453b4e49997a0a5a7facd4b1d2e0cf469e8ca71d123fd41dc81391c92239459a8bfd073e1b7440f80f901622d04345822b0c6213343dc84829c8b39141be51279c323174632833d040e3fcc45986ad01a2282453b88dd17da2ebc65383b8a24b3da46d78db106cd41ae2cc8ecf0f6144067ac91009f5737ec7d550a780961ee4318868b0162207c1cf8b3519ca429c3268baf17da237453b8a0901a21ab419e8dcb1ba241ac74f512389162ed274cc70b0ad2109c0768287037e0d7c015873f1532261c47e833d108a3a64890c57d0c9a1c6c3ed84a6a23f3b1c0c48bfe9ca3045c2b18a5d1576314472050c99f0627742c690fc9d37338c6708e739f1e39cc7c950ab9a96373474b90ab067a109c0ab88fd108a15f438d84a70fb614dc32683b91d3643247104e4d9c9a394288ec8c30951446e35682aaa2331b745fe88e4a22f33bc7ac8ec517fe060c5c28a6510ca3ad476b8a2ca033406439351159a8e2ed46a18d3d1d020adc5e886bb14a219542a0818100f22be464a81392221444e44090598a1223e44fd9058a223105c48183209d1f18f473b83209a0b3414231811a9d2336ac7af8a2a9f2b3df444480a09d2734a47498f9506f9392e69f8ff3040d3e266d58f5f166d390e6938d1f05d6390c7c48e4a9feb1b147fa85249d43374c6978a951bae34ac1be8d271a3e329c75085091c1638441dc88f9175e3e243268f8f1d39394e6bc8d751ae2105c7298e9115b20c8473c89031d1e2ed2887c07d1da227d2727ce191c220bac7218f891c9d443680b886aa21716cc225510980e21e84161510799061e1c4f45071a0e2034a882cf511b1a362c3b491039f4628ea880c9cd1cc143fe0388a270e1d43f62a38f1f168943de7af8ef121ed43ee7bf8dfb062e02945ec50f99efe37ec18b8b6517b143de52f8ee70db143d67878a3b1f463a0a7ffcfff09f143ce8728fa51d053f162218fc51d0541267b78db31b5a40745fc904904b93f264a38fc8a1e33d4435781c09cbb338472e50738bb641ca877cacd127d43b617587aaa1d7077c4fc8b46a1d315a48438dc704bd439e6d5876102f628aa872cdad1b5e09fa871cac1213143861cb8c411bb1437e0e28b7c9cd70ee48188287037e0d7c015873f1cd540ae7af8dab14553e4621b8a389cd7261c7358f91067939ae1dc9031050e06fc1af802b0e7e2a6473588fd1d5240aa739ce0b1c2a385c2848e7306f9410e62b8c532085437625488c3074d40368068a38a1b711841e75097838642ba84dcf5f1b562f7c84b909aa1b33d7c6d58613014a0c5c3278bd921af402c00450d58b0e3e1c3b250d39d5630ea868caad1e1610e44398003087e0e5c5d283131656042412e89e701d24074057827f1eda07646b44e8599c6397a837ce8520dd42667af8dab0c0e157c84c508da11a345c7c750cf9ad635b40e190af085630ec1cb852d133e313c780872d1cc1411637183329c43388454a8e1d0d8a411429250358a8240d421650b19eb642c2866c46101a5411670c9044a1973c2c5568796a08b411468b8d1911f20df47c48db988ee0bac1b75045a08a36e2864cce11ce13bf677e8c4a9d3f3a7c11c50c78b1e13fc39789fb1c9d43167b38282a18726745b750c19c761c3a70fc881057d42d670d90b51c3d42fe46e812ca17b399c32650bb862e1c3a85ccf850a2a233a85bca630c993fde7fb858e9f531acc7d450b586de23e47c482eaa127384c8498e1e9fb73d247ed50af9b5642ba859cdf11bea1c3a858c9c5131542be7af8a2aa15b36b46d78886a10b01ec842508d9ca2149424a86c5173e401c54a908d06f942ae6e68569210e097a854cf6f1895429e5318e9b1192371c83550a5984e0382851c647043d4216787875d0d12421402d50a19d321932817d02f0679427e7c088eaa13b1c6c4b382a4a07f40fc54a509b97be185284cc615212f3f443b05095819a142472187aaa1271424721836ea12322dc793508f9d3a1932846cc271c2e422e2c788f9211327ec27f4e518c460bac1b7885308ee163c1be84ff0e5e27ec728506f8ad2396c385847d1b7e37048374f998b62367c0b34d139ede344a723ce470ea1397e7cc8e5ea06340c418d4e5b9cb61e22843cf990c0142167ea832c9c9337146e68e48a0ab188c82a5067a0ce2a1a7c8cf9919c63e42841cb9f184e0df2836d06d17d1420608080030b6621c283fc33d20fb1ab44594e1f9c3e388c837507b9e7a38047a68a8d1fb60dcc83cc4370d4d41de4f390758b66000a839ccfb1a02331a838c461096141be1be8a9508ee40fa836c531201e2d1a817c4a7205d41ae4408a949ce33e646e28dcd1ce141a6504850ea0cf23e4832c9fb11dd344e6878d130009418e074906182fe10fa82fcf6d1ad141762ae872304d1416e21b87d4a08b34846738e111c32388428488f9208a2a5282cc8ef173e2a1c50b4e4d8c4613fc39789fb1c99415e2c7905589fe1cbc4fd8e4aa0a72f7415f825ea0873d9c4464f099ab23c227c7cf8f06fa))) (q (q (ReplayFast.packedGroup 6 0x436c2154e6f9b5639ba743cf5f1d0d4556669827c9c933d6472450af9e6642ba856cf65215943967b290e4a1cf3d7c8734e619eb2398280ecf6f203943f67c190fca2a73d547334f0d9ac63c3275acec51d693fc67798ff0a21f3e0c887506b9eaa41aa8a8cf6f14823b5c330514f9efe29827dbcdab1f6d45367999096a12742d48495123a24612b28a5d14b229a04141ee865ea29b453410b84eb0cbd453651f84670209452e8a5914d147e009c082514d842e235432f514b820a205c32f5149a292452c32f84a10209452e8a58217059a197a8a5ca3f182604128a4d149229628fc4208104a297085c38b865ea293197c4458104a28f3d9427d820916d545166d58f331cdd450e7bf83cca2833da45c78acb04a61d3289fccbd1dd62ffa89ecf511b6236b43d08fc29ce3064457a8a769d3b16cc39451219eaa1da4007844b086e16cc30786db16de360c4f7507d9ebe01d416f86d89f5f3ebc7cc4e6b9ef62592837cf0b20dd444673c86bb1a9644441b282069d13352c69f8e8906ca081a72ecf5b131535e63f58d611d053a967ad85a29f173d4426e834f0ed13f367878f59056a3f32747cdfb154539d661d8e4f886e23fa87bca7b21ed3a162f28a7711222372728cf0108c2267a804cf69027531666438fa89fc31e141a285631fc2316462990089fc33f8472850df925226c425990dea0630a1c81880ed084e3a141b78e4f0ad239d43855119a232081c1158b4101f21b745fe88e50b0e3a3a753cea71d4a3e2a721cea71c860dbc7428d75884e14da753cea71aea329c1dc4c9d9d4e35d2855d0ab1b8e0f4464e84df04bd42ae1e890ab013e35e433d8c9d09be3972855d0ab101e2a52855cb5f19393a9e75380b70f46071425989b1125210cc2ad86f52156081a74cc81f207b02c472fc68b1c4318c47f9c7b918c3318426691191fe53a9e4f888990fce0c9c622833f032a3a9c7108e5f084e40f454c4e219c423a646948a9911fa21142be871b094e1f6c3268d2f1cd53a9e7108e991ceb34a41dc4e219d3234bc7104c9d88b235e63af8d7902f2207c058868b0c621ee47f98d3d18c213341158b4101f21b745fe88e5027232726bcc179103e02c434586310f723184266822b168203e436e8bfd11ca35e41dc8179103e02c434586310f72012c4598e751d4e0e040f1824716e217241f24ea797963a9a7f9c20718c213341158b4101f21b745fe88e50b0e3a3a630c04b1166120c73a4e6d9cda22cc3568d4918c20cf2736ce6d1a763fca736cd47040d39d673a8e6d18ae2fd47f94e759c960cf2726c8531c9a163a747cc951d1d39f673e907d1ce939f66a28e7d067939d673a8d391fe539d66a182069c8339d47204c6798c6058c28d841706ca39b2631cc6318c3315c62e8c61095939f662b8c5d00e5397e6728e5ea14f429c73e8c6718a63a52853cc5f22462ed274acbf51d013a7e6e98d2f1529392e6a58e4aa247448c74f810515e210f274fce9f147e28140824e9f80022c4421e5123a2463a7c000873b08793a7e51f84030209448e08281b90879398e7ac8cbd16423b8436f4c6398c2318c8918e629cdb31846318e6ca2273dec1ca899d12c93fee7c1832a9cf33f1c15b8d491a8a201c5e88ad91cf22ed273fcd3f1ca239fc6a58587040d3a8677c83510c3941567bd8b6c9cdf3d7c3b04fab9b6236b47d551159b6236bc7f7cf690d3141be7b78db31b5a05bc7a489bea1d325b439691029d0b15a472d8e8521d2421c72e906f152935d66ba8c9f1fde2ed2881cf591e1e3d448818a329d1734f46a18e81056e351c5da8bd11b1a3a2c88a85ad085a39844914e9b9ea2003c5528769069e016a694cd2d1a52349468e8e729ca734bc7a88e1d05ae394c67786511d8a332c6668cd11a3e349c6638e9b114e0a8c5c285010b9a1c4c0908c3d1d6a3b5c7678a2d02a2260c73790551d32065419f8c45064e1f9c44c89f11d42081c7f980b7159a3fec7c58251077235c43b24e1d9d8a2fbc5c288a71996334466350079eb62b4a82ace531d1e34f4103858711ca2ff436e80f9168208ac62b8d3f067a315469d8bb50ca23b146718cef199633346688d1f1a4e331c74d88a70546176c74c8b850a02415411584cd09061ee4318868b0162207c8038e1d1c2a38346e48ca707720e7c59a8d1f1a4e444c74f5055a0aa06542e68713024230f41be858f067e3ad46138c451dae3b3c5cf83271d2a1f9c0a88983113227c405b8fef0772429c1558e6e9ca73b1462b8ccb19a234ac66384c106e226ac6764e6f927e39bc2fc8f879f0a233a73bce77064139966ad8d5d0e1d39ae1dc9031050e06fc1af802b0e7e39ac4c38a951ba20cf27cdcf5505a544ce6778ec51da244ca743cef102660a426bcc139082e146c0b18d791d0e34f41038d791aea35c42c38f9b1f0e3992743ce531d0d3fbe6b88c9b1fde09443b250ab9a963a5c19e90ab02ae347469288fd22423a7474d8e70a243448442251199a7a08ac5a08e8901f2446409c4d699b1a362c1218f390cb93db67b68a471ad140f681e88fca27735846fd87eb041a0f3489cd021045142d668d8d191a2e42d2733c8db1e3a2dba74cca991d3223f467288451cce448289bccdf19b2341c32885fca26b2f4437f5133945a3b3c1108eb50c4a0d32898cb85114e331a897c6e30ba144b67ad86f8a247) (ReplayFast.packedGroup 6 0x33bc4bc88af22bd4c2e677819322bd406e216901b09661862827c207209e1d9286ad0d5040d437e86f8206a613081c1b28416a60f081c2c3863ca60b088c5288a34a6070c84491874b0b5939ee1908923120639ea855c3210e96058a832c37d0a12033447c90652156050c32050ab933642aa852c37d214a2612980c37d130a42ac20d87c89b7336e41be52ff86fa106c1c84d7588fa011c4a88a289cb711f41dc8e5b1ae94bf623e80471cb62182800d00108f9405680a847ca07b0ee42f2903d175e01b288dc3b90ad235d2819d03307713a6674c839f0771397e72f82d50321412e0c89031209542fe15290bf1c41446619e893f22364462816c33d205a055a97dc7650272213a97cc0350ec947e628480cd11f247e41c852f78a1203343978976a0cf419c2845089819a23e48448976a1db43b406652f5915a02346308c170a1d4bce4568c1701a13fce7f98409115941a6046906918c1387e54a8e1f04bd391e54a89851c8e1b12820d04115294bc654a805f013d4bbe573825ea10f421c12f52ed808e15a443052eb808e298c5144ced91862ecc6764cc791861bac6634eb5918615ac75a52e99186132a973c8c313654b9637187df19d94b8e37181211d694b863718818a5bf1b8c1794e2582fe26f47124dd982fe199c6ec509182fe42426d0c17f0b26368296ec17f0f994b6e0bf8c4ca5b305fc3a152d78b661edc0a952d58b66089c6ec52d38b6605146d04c658b662d5c6324f018b66246478052d18b660472967c5b30e314b362d98c46a59716cc51052c98b661192963c5b307a54b162d98518a58716cc28f52c1886e11246ec4f27886e025479352bf886e1e0c63252bd886e0fca95dc43705a14ae621b8a1ca56f10dc49b52b5886e0092959c43705f14ac621b80d89db303cc52c8ed8a55f03cc0c68cc6a55b03cc1a68eb4a55703cc5db52a981e61fa2953c0f313254a960798288a5472dd40788ceca5432dd43378ed8a53f2dd45638cc6a53b2dd4305529b96ea0aea94ccb750fc54a5e5ba83aaa52b19941578f26a3a3199443f91d09afb19943258d7ca52719940fc8f00a52319940f0528f8cca2c628abc461003a455a946c4610dd23892945c4610b3e054a944c461079e4742943c461123e35f2942c46112923192941c4610c414a062308236a4ff11840f5527d88c2042293dc461165d49e6230883ea4ef11842ec527588c21432939c46117f549c63d789ab19d949be3d78038a4db1ebc20c526b8f5e2aca934c7af0f69499e3d784c6a4cb1ebc31952638f5e17c2930c6ed074a33b292fc6ed00263b628aac6ed1562455292ec6ed14ca3ad292dc6ed185549663768b50a4af248c181838aa4ab248c28d85aca4a7248c5cb8e7a9fc32ed43f0848b033d44d65da87e1226a3f82928c979158a3892927c979001a3762926c97916a63c9a925c9790d463682924c979063235f2923c9790fa23c02922c9791395490e4bc8552a48325e40fd523f92f21fea7f8c8751fe148f629d8ceca47708c476c523987623b6291bc2a3198d48d62608cc6a467176c663523182e64552917c5bd22a948b63729154a2db12e48b6522b92a63ad2914c67d1d69489e03f8eb4a44b15c48ab522383163892910c3b51c49487e2ef8e24a43b29346ec521b89a23c9a90cca8b1b41485e24991d0a42b2f6c8e8521380ba4742908c2011af9483e5998d7ca41b0264632520b8eb63c02904ca17173d481e5ee88c8a40b08e459a520394120342900c55b086547fe5288654a3fb04e420b51fb8a36058a8fcd065028607d2720c5f71c8147de56c8e4189aa3902739cd271a5e34ac68f8e72a26734bc4f64e9b9efe3a6a879cf6521e5445e8999116a10b3d6484250e39ef2438a84ccf7921313f0e7a88fc29f833d447e0513f9eb244fa824cf792091430e7aa90c29f773d447dd4ea19f063a82883cf51220d3f9e7a88fe6a23f3d642ce911e9a0b3dfc68250cb9eaa432a77ecf6f1df947d67b9852aa3e73dfc5ec51f19efe21f28f7cf7f101947b67bf8490a3d73de403b51e99ef20faa7b4cf690b11479e7b48970a3cb3da454051e39eaa2e228f0cf51167d477e7a88768a3bb3d4451951db99922ad28eccf7b0f29475e64585eca3ab3dac60151d39eb6056a8e8cca913ad473e7a889e89ee33dc400f51cd9eb61ac28e5cf5512fd47267c1861ca38f343c13851c59ede17828e1cf83125d47067b789bea37f3dbc0c751bd9ede0eda8ddcf79105546e67bc89eea36f3d5427751b59eaa02ba8d9cf790c2946c67bc8bf8a35f3dc409151ad9eca12728d5cf6517d146a67b2827ea34f3d9403251a59eaa1e5a8d1cf650d9931966328560a3433644071519f9eb6066a8cecf830edd466e7c18100a3333dcc3ac51979eaa05328cacf790495464e7bc868ea3233e0c1f7518f9eca02b28c6cf6509d9462e7b28b6aa3133d9416751879dba28528c2cf690a41460e7bf811aa3033dfc33b517f9f0a125a8becf85155545ee7bc8848a2f33d4416b51779ed6195a8bacf6511ad45ce7bf894ca2e333bc516516f9ea22bda8b6cc6513b545ae7a8871ca2d33d440e051679ed203728b2cf690e99458e7b4890aa2c333ec469515f9e22023a8aecf65110d456e7bf805aa2b33d4410651579a66303283ecef120f9436e6da8f7515a9425e65485eb1e6613d40e1909713ae)) (q (ReplayFast.packedGroup 6 0x4c1481a81cf0ffe2b5c73093fb10e610e478a9249219a500aa03cc9b192a47fc80c9407199a4d144d692df074e17340be8c81223a4ba48e75407a09e39daa02d307192a39daa01c3e91cb950067308f1527ff10e49fed0cd1cb94fee3968f3715ae4c9483b8f9aa7f34c2473d53e7a7ce3982903cca71d3234ac6938d1f1b7e383c70b901520ce4bfc90353f79ce634bc69590b725de371c9facdc927e14fce6978d2b1b7e37049f8d08320814fbe89490bf029e41a2974cfa911e633446408ec51de2331c88e92e71a5e34ac80891ff20324c248bc93e3206a4ba47678eb519f249c2974d2e9199e32546408ec518a24fbc3968f551e6e2b5c2f59325087241d486689e726924c141f48e5d1e2a3e6a9f7ce7b1d72465c75a925f086a33e42348cd4a693499c9318ccf199a326c8cf900701124d229f6d0011b7a4bba9f5ce7120d14fa667d8d0122614e7e7739196a7cf4a1421c4d699ad22f049ec4d69a3fe3274666933f268a3b6c7748edf1dca3b9c2b284d70bf24f448089035260a4f5c6538e991ce634ac6938d1f23fe40644b78c211bae4e749cd90831fbe4c0c97c938b138a375c6958ca71d324e6c8418d911b1a349c68f839527563e4c6dc8f8d058a3d146b4905127ce375c6958ca71d324e6c8419057147a4e7c89490cd15e608448a9919b179e3dec83483f12302340c7fa53e787d239729f2d1cf11e64f8e7729340a7c3267479b8bcf264a403c83a85cf13ce46c46c190c2a7bf07c49a053dda64a4f6e99083891e094f6664a8d2b194e415c9eb8e991bae420c9cd53d7a3fe40649ead3091fbd4f4e6839232a7570e545f8814106a64eac8668af3042240dc72b8ffaa0af349c68f9056a7a347f426b8fdea16b386c70990b52746424a9e7d2f91fbd4f3670d8e13218d4efe98493bea7973ce47f450d5a1aa4c1c6478e76a77f39ec9df9252a7933ce47e653c79ade318c86f93c5a3f6308497c8c8f21554f0e62a8c5b26332fd498c53c1a3fe40649848d6f1f3a3f7c9dfcc8f209d3a6664e8e98a77b2a4c9ba53bb9dfe4dd29dccc87276f3b0491353b59226322426d53b3a25242fc7f9825320d14ec69779014a75f02d48f053ad993e3f829d5cd911b1a050475250c78c46431a9d4cdcd1b8a4e9e67193a5a5de40529d1cf8d1a423e4a9d0d08725d94e7e6538e73211e40ca9c2cd3d214e4e1462a8c5b26314e769758dcd25dd4e6e9028d2f1b9a374c70f53999b82373c8209014a72f39640458671237d4dfe66f8cd926fe4bca9caccd919b6465443b9192a727337c66c8d070bf94e46828938f9b724e269c48f96a71b358c6b28f9aa71743b484a93899c163e4a6a0c57512ba391482853859a8e4e1289ad1351a821f84403819e9a8334ec6a08e80a70f16142f591dd1d5a3e6a9c2cfe31d614e0e7989324a7032e349b2537f834e3314570537d9e620ba416c937ba64a3e7c7485111992e4442840d3091fbd415e3119056a1a335844178e82a2433de48904f6f9eca3dbc868506d9eca3c3c8364eaf9eaa3aba882cf59220943d67ac90f49ad33e0c79c8f4515d6090c8408d68a1373de484d50cf9eb23cc48674fdd9ea23d647ee51f780e6172c55d8bb5091647da720c0730b962aec3f080531c8140de7aa8f2d206d475e7788f5f08e21b6286ccf7f21b13f4e6418fd29f9f37e47e74c7d98fa230c02691d6a2e33b1c5ba844522e140ee69889790b2a40ea8edcdef12f217148ed53799c1225e448891a0a6ef3b1c1109170a6eb3b1c10a9170a6e734c40a3903aa6e334c41b9903aa6df34c4060903aa6db34c43d6903aa30f380c12a9186a6d7380c01d9186a6d337bc3eb91da9ccf3d5445e85eb1ccd3a867778ea0a1f326d487c50c98a16277c864513791d2321c89b4fd79eb23ce46b08f0f1ea220142e98a751fae0cb2875cf0f1eb217d4875507b9a621e0483d53679aca3d4c1bf53659aca3d4c0aa53639c0a3e04173509f9c0a427a9b0ce051f0207329afcf631b5e0bd29aecf631b5e07729adcdaf1ec62c3a9acccbd1eb212d29abccbd1eb2226a9aaccbd1eb22ffa9a9cf771b6e035a9a8cc7f1e9e14429a7cc7f1e9e1d0266accd51ec20432862ccdf21894d3666c8f7503ed34466888f811849335e7b18cd708fd4d2e7ba8db50df532367a98c8d14914d267a98c8d12754d1e7788f5f00e94d167788f5f095d4d0e65e8f5917fd4d0665e8f590dbd4cfe7788f5f05214cf67788f5f0db14cee7028f8115fd4ce66b28f530b414cde6c68f57113d4cd66d78f630e714cce7af8dab0c9d4cc67af8dab166d4cbe7ae8da505154cb67af8dab04053f667be8fd8a6573ddc6db8746a6533ddc6db8516a64f3d3c6ad8616a64b3c3c7ac8a3a9ffb3d647fe4fe99eb23c3c7f453239eb23c3c19653219eb23c3c32e4fcb9ea23f2a98fcf751b6a0aca6ddcdb51eea22ea7b3cdb11ece36ec48d531d9b623d9c6dd83149e13322c2d986951e113c36761843705523c3298dcc8b0cca04dc784531980e6172c55d880723ed4c5e761897911623c3298acc8b12f211cc78450439d861bcc7864e9f9eb235a27a0cf611b5a3d027a1cf611b5a3d0a79fcf611b5a3cfa7fad1491fea3a7a67fccff19be410a8b0ccc90dda1c548b0531399922bbc8b0531199920b2c8b051c79dba265c8e3530f9dba1b048e3515f99de16cc378915ea61b) (q (ReplayFast.packedGroup 6 0x535e4958f510f424482a6acfc9139a406c77293e301864cf2a69cb3b231553461a791e0a99f38f48dc54cd947a062472a82f126ad532e49594c9933a0f0c87954c7a8ca531605a81c91f5a4782a5ed4bd1b71530e2af9220a98311ac813d143204e468aa5fcd0302a23952a5ec4e50c0e511aa5dc6db237152e699e8b09239d52de64282e522f152d6a1a86db236552ce2e785a9237151bea3791a4a963411c8d454af96764622a56d475236552ae7988e6ea9531a244ce9460a94f34bc6e8895d2722391c9d354a58ba64562a51cc9d2859528605281b307aa5122a44c5431e6252229c8d4251c0637541fe895d0d064e42a44c8052911527e9849254a85b50b485f54659b5e36c405a9464a93b3b9c9a34e8f9ac236c46d687eb1d1d526e0d99250a93351dc57d54979bf65042a26cebf122648b2725ce4b21de0994901944d22515256a368c212155524e84e858b204552467759196a91f0f54121948da666522e7cf91aea9131a24a1cd4392159521e0c28fc8a90b3bb49a14e759cea4732a41ceb9190e5082a40d1ef1faa46baa3fcebb273d51f609f90bea8f73dd4338922d1d7e397aa3cd46d28d151de81091f2a8cf519c80d54759f72225a842cbcf210950366d18da91b6236b45518da1120d519e772934299772f044508c85239e32ec0ac9467267a3f24a068ecf244d51ce6518c9f22d645e46428c811f521abc1475471a36a51be72b919aa8db352c72090dea8d740cc894546998423254855546798fe352469f8c9904ce47daa32c75d1ed1518e315846314da4e2aa30cdaf1b5a50e48d6545f9112460a641cc8322f151763a9945b9d6e322491654599a1a3fc2a2bceeb031250946e58dc3268207c4977828f202a3ae46438447244d515675c828ea8a7325464d93cea8a336e4a23d4471f2d513e73c8f9d1a96512aa26cca7229240caa25d04f191e4f52a24d09521da511e68b8f92a88b30849819255191e4be2a21cc89174248b2a20ca7b268950fe7c98f8ca87b36c46d68dfb132950ee68388891ca950e683193229c83480462dcea70de931566a48fc71a7e3f867f08c5518b6317c72054379d725082a1acac11e0d50ce64d92f8a863421c8004f07a08e4b146d78dad1a7e43948d183891e0d50be72f942d994e40ca9d3d4251b96370c9d3542ba84a372c97792eaa853141c8c05427a84a380c6ea8d2b20ae420aa12cca71d31508e68f8d271a564e3aa10c651244d380e9028d2f1b96374470f51dba3c64b7c4d651af85d24c827b8cdff0116457a8f5c67113e647aa99dcd6d1ad6491a9f6c70b216e33949f651a19b7a4002716cebb239536665fa807322464a4a9adcf391602506c21c900f24f24a2c003935aa1933ce4990535ba1924d6a6cec8a1246625ec8b453819846467aa0ec7a123b9507e3099332a8372c049904e319b92421a9b4c471267d34a63858d2919c2421c6de8e5aa6533a9c8774e079c6a38fc8f44ddb9b3e3cdc4e68e83001e3aac9c68f37139a367c741800f1f7a4c8c6ed8fad0b9e4aec621924521d243d4174910b10d63f24533845d160219fc6c68def1c0e36c46a28dd526524da46ed8e311c5237e48d98395133a41529b4d36915c61a24a0d8f511b763c2c0228eaea83747a46db941b1c3616a4943541ba4fe3ecc93c933528354ca66a28f371f7a4c8c6ed92b91d564a0c9948e191c36382c943936915c6090c344941f22a60ef4a0e53299b623ecc6d78f691baa36cc6a28dad1e6e3ef49918ddb1f224aec95c905b1d564a0c93f903924f249d499493811bb64aec93f8d9d1b3237bc6b88d6f251a38b46fc91a11e4e101c944932b00c22f8c82a5381a7023e6c708936904864cec6d98db104861a247b853299f663da46ed928324fe40e493c92751e6e37bc8a991a52352395c9948d711ade0ef4946909f1c5237e47fd9054a653376c9949365235e4cec1218e1123b5381e79b8fbd2646376c2e792b91d56491493f90391f6649e493a8d9d1b3237bc92390e11abe35b47038e031c0a383470a8e091e4e4da47858ae304861a246dd941b1ee2454c9b291af26520fec7b453359ae235bc946541fa506507c7858407266a4662a0fcf9b171a50766c1936324494cd63df9288a3433b247048437061a4682708ce111c26483a8d7d009266a46ba7b8cf0b080e46647b8897d1ed24ca27b8d009266a3dc2a0dd1b323d20f5c9a9935f1ed150668cd900d2285505e6d08228a82b47f4a0a938524aa2d6c7ef5415a60e494c5ad8e76a8271d748ad54118eba47caa07d06922523274819540d990230d47f3540b9ade50268278e76a5d319c4560833b235240744c0905ea80f4e1464a8ff9a60e39da826c39527153886710868b11ba0b540968191054a29a42da89450d1d40c6818822510ce4132630cc61001619447fc4eb39d663182a02cddf030e2e1c9b054018ffe073c56b8f3727f60fa4a004d699cfa41fc65191191ad24f0c7368fe31d023a549c291ff20323274a029011192a3334a03870127f24ba48ff90191ad24e1464a8c9b0e024fe473e8ca3278639b47f18e951d025024666901123fe17aca058cd119023b147788cc71a5e34ac0be89ad0bd64b9c640927119f233c49718ec327f63b3c9a19034a8174cfc76d8edf1dca4c1481a83e9039e2b5ca0093faa813413c73b52e9874e4cfc76d8edf1dca) (ReplayFast.packedGroup 6 0x39e45b18681260641bca174e079bf639e46a593d529fa392ca368c21199a347c6939345267a3e142ba8ee51dce4e2c80d9303139a090c6bc94e9a272450aa4cd4c70eba51946cf9498aa2f39e46a593d529fa392ca368c21268a4cf47c28edb1dca3b9c80d8ddb2605454672e8f151f35537664291789f5739e4a369452aa3b509ca8e8f6b1baa509470190831f56341c0e58e891ce650ac64a901928da30848558c5529ba51b4a298e789977515c98154dda9fa392c5e08ef1199a3344753933d0dea3b34a6e8c8b2465320ea3694531cf13eaea8e8fab2a3a3754a128e0321063a2473994232856414464a8c829f573a24739942b192a50947018dd528464144a368c211cf242ac7d58fc91bf62f047b594fd1c9636bc6d882e5027e4dfc65d8d71285a39040b091510e4a1d749a391e71f0a526265dd46d184242ac73c8fdf29fa392c65d92f89f573154a659452a88320149bf4c83a03253f4725832f178206247b5946d184239e47ef90ab19063154a208fab1ed639e47ef946d184242ac6418c55288235bc6b894fd1c962f043d095171c8251b46108e791baa374476d8ee51dce406c98189cd1bb6477c5b28aeb29d1545e666933ca88353f47258bc128da39e497c8e4114f643dca20933d288a3e1476d8ee5203641746edc9cd1bb65454a8b9324990753f47258bc105ca4dfc7209151199a4cf28a8d46d184239e476d8ee51dce406ca549302aa3b509ca8e8dd5284a380c84194fd1c9637446d88dad178245447e48c831ce650ac7038d711ade51e47e188a1190a45e27e1cc55075a35843d091e11f86310c7d692510b9e16a4a908c97191251ec8f483531a6d381ea3694531cf1320e8a888a12a3a4064a278c831c0e5432a90d4dd1d4e1bd2a6ed4fd1d12392ca368c211cf2537466693032a4b3b9c99e5151aa3a454464a94fd1baa509470190832a4a548473994791782392ca368c211cf2535c62a950529aa3584a7e8d71147a540c744854b1782537437a8265240644a48198cdb19be34746928e8d1c8224c40c48fc1139a329480d4fc19ac235c4a7e8daf1b6236b47e08e831f1a21ac0078f931f66416c2d4950926fe4504a168b7b23cd3a367469137190e4dfc9c9899d00164124a1754d5a6063b9c666933caa0b53f4a928d711c9628f4a3c94d718aa540c7448bc11a0e51b46108e792a0a3e1411f812514024e2ca6a93031dce333499e51519ce650aa824c671209133769aa94678b3a4e92a6ece41199a347c6939345267a049476f8ee527163fac80d839529b953563d08e41178206241ca8f3b29aa4482a6bc8a1190a45e2824c3ad1ade35c46ea8dd11b6636c46d6901d20922a3c83c85a925863efc9115525a8da514c73c551daa3a509aa91cb6515d6431aa65cfc9284a380c6ea942320a2536e1d68d611baa37446d88dad0f423f0c8f0886b0452536c99a4e079f920eb46b094fd1cf2352c6ea8dd11b6236b480c911127aa1e84644947b1f8647844358c431f5a405c99a8fb90b9e01c44ca8e071b2e0282a8ed51d1baa509470190832996548c739942b2846414464a94fd1c960cbc5e0818928da308473c8d4b27aa3eac73c8d4b27aa53f47258bc1031251b461095251c82535466694d71f0a4d12a6bcccd1a3e349c99e8edb1dd24134a6b5525a6063b9c666933ca99751e44508c55190a45e27d5cfab1ac224ac7208d7129fa532c9bf9525206644a490182650dea333468f8d27268a4cf47c28ee91dbe3b949c58feb2036519c1ca89c5139a33727d5d3031dce333499e4cdd93ce454aa92cd1d1a4a54946928d1d19b233744958e411ae253f489e8f8d1f2616a47d58671285e2cec8a88f730ade46e49c594670db554965b28aeb287d32863ed84a72052328490155079b5e36b4a835523a0323a227d1cfa32649548680c8e88aa3f407c2cb551da8da514c73c551b8ae64d4aa8ccf37295151ee6da903328f5545e533867f23e644e48ef5515a01e3ef41c7800f1d363e2c8f9546b9fe6329ca355513a846414269bcd071f0a53f4a128dcb1b862f0451e9347268a460c8c08ed11dd234dc9c590ed1f264bbc7f88e37202a149c0a8942f26fe126482455118ba650e2a87c95d178233349a2550d9ce650aaa85c80521e554266d78dad1582541e4ce91a8aa0b3f245e08a3d268a075c8c15503a84a372c6e1829901fa50b49bf9501911252fc9d254ffa0ee39829bfcca7281d32960f893e2994344a48198cdb1942329466f937f2282194414754a9979e52a29c4cdb907fa1a0c9c454fd9ce642826d0cf1b1b41511e6dc81b3014a511aa7dc2d91d2153e66dc878d0e22511a641ce791a964c249ea91fb190553de8558c549fff3da47ff8e6ea9eb289c7b454d1a28647bc6cf94d0a9e736c46d68dfb15460c1c48390a320424cc44aa91f2a92740a4a499202a98336bc6d68dfb298153c63709464a8ef37ec3f58e8f1f76241c1a79476a9df37e47a2903aa9db4a2421554eb8f9634346078ef51fe153a6885921ea9cf1e842d491e1237251d67d685ce990731540e58c82a95b36c46d694ad1f313eae6b089b51f5651d48f454dfa9be36e2a72d06f1c89538e0228f4d26dd5136644944ca9c30ef49b154df95d62d94a234fd19fa246e2a6ec9c5139a454c7568e82a8cf37ec80591431ef6090ca3354dba04243e2a6cce6b2285))))) (q (q (q (ReplayFast.packedGroup 6 0x39cca8280f7229a218c7d3942728463a240c4810320a2325468f8d272a8a3754a128e032106509c081953f2a3a453400490751e664c8c7bd824327161e2ca9b5545a036550ca86938b1f8654da822cfc90fd6508c8284efd9a164eea918cba12a3a54fc8a88d61229a218c9228fa719163de46b88dd5284a380c84194fd294243b4837942f21b62cec3408ebf29de48c47c690451df954167398da12a7e39046b8951d22a23754a128e03210653f4a138e890312040c8a6800910c6442c83a8fa72a0a325468f8d272036550ca8695371f864e2aaa1d4251b96370caa0c7b3274936868a88dd5284653cea128e031a5e374481f9051125650aaa72d53f1ae253f46ea8e4d03125134a8694e5285d3a3ea7e946b1ac23ea4a8e8dab1d1e53cc6fd8907258606cc7dd8faf07f236827d7c00929fa51ac6b08fa92a3a37546e88db11b5a439c7488da50ada487c8f08db51f5d54fe73c946d28a554f6a128dcb1b86519c89f553b8786267487285311f5a02d48ef5539a28a0f0c7e25537a84a372c6e1914725de4052a9ad4251b96370ca99c151274954c672e9362aa5f4dfca44901aa22f1ecc88b552d9ef23dcc3408c9d248a3e9c6a48db31a8a36b4a179249203a384c98f552b9dd6141c9a15529a8ce406aa93cc5b29f73ca4a7d5049a84a372c6e191832302222497794a3202a12dc0a8937ea72740647445455a0d63b8c2149455232d45067759340aa3746cca8d91e8aa13032c9a14ca5878627349bf942920353f0640290ac9d1b36bc6d88f7d1112528c05a8f6899bf2a4c9d24cdb9f9250946e58dc301fa0a649bf94a3111252fc9d25503a0324cc473782d91e62316c731901aa9ab477c89c91ee98b7316c7f5549b9dde138c8c7919715965152a82c9cd220219fc8ee550d9dda23dc9a15151a9fa5254a8e94251c0637548a8950d1ed6315457e883116fe51aca5195051ae235bc0e187252936508c8285505a8da514c73c549baa3a37546d78dd11b621d747b481c911ce2bec8519021266243eca4d5495992a5252a86d50d1142509aa86d50d28f231547d49179193e328c640828f0d5e45aaa6bd14d298e495476d8eb716c6465aa86d50d1142509aa86d47918aa32148bc54c79cde439c753c1b3218d548675e8651245f3ad49174d378eba528aa09cccb24653eae7d591a2a8e73cc434494731cdd41c60c28689228545468a894fd20e235c4a3c8c551ade504c7b5951d284a380c6ea8dd11b6236b469b951d284a380c6ea81cb2a423a9a69bd46b038634dca7e946b1ed636c46d6800910c64b0c8058e9d298e3e6269bd331229a52f45ef84e50c0e414499a921f07e21f0c9bf8f9916f23c1a8a8ce732855325e80c8f311e52406c7318feaa0e339e4a369452aa4352f45ef9050a827504c4509426a827504c7d4947918aa327c6519520a95b50947018d2f18d226d44f98ac120a250b49bf8889297e49c2a09d413284d531e7b58d6f1ae25474a7e94251c0637546e8855f24a243eca7a942d0176508c82854f59b5e36c439294f49d4f3a9c7b58d7129fa072c09f942d298e05846b78d71284a380c6ea942320a241c4a5654c79ce650aa703c55f26e541c66fd8dd51ba2002443190a32016173c8f991e9123a157c92854adaa3a070c9984ea79ed635c4a8e94fd1a5e36bc6e88db128d6070c0e5813f266250b400487251d3a3da48f3875d02c2391ca155521a2f2320414786af22d5504ea3c8c55190a22848bc53919b02430aa39d0d7228553cea8e94f31f513eae8238008aa2f3b347659232aa3b34ac64a8dd5284a380c84194fd2a3a51ac725946d184239e46a58daf1b624f548558e73284e508c5e0951728563eac6b88e4128e63754a128e032106509c5e0951d29fa39cca119517285651ac7259391199a4d12a39cc5528e63dac41889f716fe41449bf942d1bf61c943ae8f6915f64084a0991f30d123e14a90901aa8e7509c4509472aa433b949a34c83939a440a9c8cfa91f0a51dc9c85517a84e2f04a7e8e4b2a2e320c72095211ed639e46a593d52032509c5e094fd2a3a51ac725946d18423e146668d1f1a4e3a9c99e86f51db63ba476f8ee51dce3fac9c5901b26060fa417489c5072a52b42af8f8d1f2616a40a091b920e24732a8bcccd268952ee80594ba9b6f36d46db91e8a8d73274a3555219cf2352c9ea9019284e2f04a368c2121565474a7e94251c06320c6b8946b2a42509c4509472aa433154a6d8d61075a548482854dd938a4a22a8ecd2b2a39543e80f91b6aa3b509ca8e94fd1c96543c64a94dd1f925474a7e946d184250947018dd52156508c82895171ae2381c7b58afd0d363154a63942c9c0f3904a368c2121562f04450951d1baa509470190831c0e32148bc4e0798aa1fac70355179cf251b4a2954c79ac2531aa6ecc95178254746ea94251c06420ca368c212156508c8288e4129ba3dac57e8c551c0e39045e08ccd2a2d53766ea94251c06420ca8e8bc11c8251b461090ab1142537462a8c9728da308485588a129fa392c6ea94251c06420ca8e8bc11f5635c47208e791a964f5480c94dd18aa24c42a587eb0dc2150ca16937f1942099437a8ccd1a3e349c9a2933d0aea3b6c76f8ee51dce4e2c7f5901b2606090c1f482e9138a2734991843920ea43344f39150992f381c7208bc1199a545a7e1d46d1842) (ReplayFast.packedGroup 6 0x45a47a7898929461d747b481c92146431ca7e8e7909ae3f7a863ce4b228a2f7ca1588c11fbd3a9e64282e51fcd516e84e9337931245a27d7ce732141522e7768e44a8ab1a24a9ecbcf287131fe63f8e73214131fea4a8c551f9232147b594251c06375463f937f2846509c450953d284e22847e48f6b00f6528c4c49168aa7b41446838d9caa3b495464d92f89b3b327c6518cd1199648cc76290f1051d31fe7e48c851ed650946e58dc31ce6509c450916921e231fc64f828f1d8a19449138ed31b3a342c9779014a2a339cca119051284e341ca9a88a1147a3954a9fc62922d1368659d86812315515e4c194439a164dd2a8fcdb31b5a09e48d2951f203949de2e791e8a9fb34aca7e927726fe510ca2b8da12a7e39048a8951d28da308473c8e73284e3a2464a8189260639fca9e901a9cff1e8479888051f6e3e848ef552fa84a372c6e194669f8732f40c4923304b64d0293bd51d2a7e3904a7e8e8928ae39e4a21946d184232549819427031254ac80d8f31147a39cca9a927711d2341c6d091510f423edc004910b1d3a47846b08fc91d1a3952a21cda12a7e54748a894431ac23a3aa21d45724ee341c6d0953f1c8254748a894fd1f921e848a680092216477c4e683c326fe23a473994271d1254d4a66901aa8af3684a9f951d22a23754a128e031ba2508c82894571ac2070c3d091e110d608a47d890211f1243ec0d993349d1f1e848a68fa123c1515ea7e9277192a50947018dd5284641446518c9f1d12509c7398e4122a25474a368c211cf23f24a2b953f22a21e84a128e031baa53f493b942320a2509c0818e891ce63a3c6d08e411ae254746e58dd11b863ccc8a6800910c610ac885900b259e3e9c8f091df1b3e27341e190d920364dfc99a95430366510ca9b91431f8639aaa2bd30328ae54bc74792771f9239fca138103053654fc6518c9f1d1239cc720951d28ae2d8c652901b28aa3dec798948aa4ef3684a9f8d6f1ae254748a894fd1baa372c6e88d3f28d6070c3d08d611f7647846cb8e0110d6310c114910b24a249dc80b8fb11f5e3e247988f291c6a4cdc3874e7faa7e36848a88dd5284a380c841951d1cfe516c72690511ac2070c3d091e104523ec48108f8921f63a9a73fce792a7e352c80c93d519123a3c5d0930919524544a8e94fd284a380c73f8fc928b6393482890c724aa3adc8aa818311ea22a4a488e792a7e352c9ea8ba119124c2486392551d6e455447a858122a21e84a8e81c31baa5094701908309f62d8ca6b919520d610ac7bb9044a9234dfca4490351dd65244731934123c6302c0f88c8ca18f188ca9f91510f423684a8e8dd5284a380c84194fd1b96370c799914d0012442c80592cf23c2477c6cf89cd078643649bf90c7246206cc7c194d8a8b73a3c73c953f1a9640649ea8ba1261235c48a8951d29fa5134a2d942f24aa4124a72937e9d1f54fc8a88dd5284a380c7478e73284650ac82894cb29b654745ef9427031253f4a9f8ca3193e3a247398da11c824544a368c211cf21e84a8180092216477c66d8dd12a7e3754a8e9151284a380c8419427031239046d094fd1d122f7ca81842b0012402c3d0910b23c2367c8f98317266a34c48a18f7b1d3a5194a5191df258a040c14d8ca3193e51b46108e791a7e3d94129909f1e06090c64a8d272606526c9c54cdba6fe52241e1901b192a32ea824c3c320913a3e6d0953f2a3a4544a7e94251c0634bc6ea8dd128d63a3c0e187a11ac2414472391e1285608a4a5e8fb12661427e7e48da12a3a2f7c8a8953f03864cc4004900b0f42442c8f08d9f23e6299c18b91432146173c61d8f91257a393c75592cf1b96370c7998ddb222639ac8dc8f450d6e360c7fd91b7213e3c5472e54e5aa7e35c4a7e8e791a9640649ea944d285e06247b28da12a3a45446ea94251c06420c73f8dcb1b861e848a6800910c6442c80592cf1f4e47848ef906f1b3e273481a8e6b29ca543482894a1228536868a8942529fa372c6e18f6b1b42336c7d4946b105e174ca51937f111239cca138a3d297e4bbc80a4cdb9b423daca9f8e412a3a45446ea94251c06420ca7e8dcb1b86341c66d937f0ba616ac07e84b71f92528c0e188891d1239cca13942b147a39548c18f7b1f0a518c9988f35001241d49919528a0933ccc8a690d32195336e6d0915129fa51b46108e791ce6509ca9a8103147a336ca159049194a32549814ca596c654da824d4fd1ce645446d08dd5284a380c8419427147a336ca1581032a6a54fc7448d071ed639046b8951d209235843d0914d0012218c8858fa723ba273465295372036518ca218fc2a09353f473991511b423754a128e032106509c51e8cdb285654d46838f6b2a7e35c4a8e8dcb1b863f24824914d28c6218c7d392ef20de4054a1782092775336e7b583ad19b541167a99288a8870624a218ecf268554164e693229b434544a7e94251c0637546d0915129fa50947018dd52a0a3daca9f8e411ae254748a88dd5284a380ca7e946d184239e482293931ce6509ca118e89193e328c14d81890206152c498905129e61fac3708fc92946328413286f5192a4c0ca2b8b632a6e325c80d94551ef6522aa82d46b0fd6508c8284da1a6fe150ca119050a9173edca458c5aa08b4544a128e031baa41146d0953f1c8235c48a88dd5284a380c841951d29fa)) (q (ReplayFast.packedGroup 6 0x5304a798e511ebe1e846538e9923fe33347398db71b1a4e149ce8fdf27b247f45e08c83206a44ac77294249b6f333473b87a1194e3a648ff8ca318c632a47368e7d27ae4c1c9e18e951d0217ac45e91dd001e3aac7de8db7213648c481a90452091426e8ff8db7117a349c68f8ccd1d4e415c0c48bc1267a426c76193fb1f3640d479d950d2715426e8ff8db7117a40447d48ef100aa16bc94b909b1d8a333c02a85af254209bc6978d2b1dfe49c284dce5f1e164fec7cd90351e5a426a728d119229a070c747800908563ec43f5882f22164b1c96891dd117a091472892171b1e36346e6870f1c7e3f62a79d46d275a530473b90c71ac21e8464e8c6320fe329c81991ff281e3acc2e983c30f9e47847478c43001e44647de8ef129e6329c74c91ff1b1a4e1473090e2a9e74c1c99d8bf51d8a3b046668ccf1a5634bc6db94f31a5e34ac6678ccd17ea3b047628ef1194e3a646548cdf10ee4cfc0be85cd24be3bfc93854f3a67a05f42e6925f1dfe49c29c9d2eb0e164bbc6de8d749be737cc6f78e0f26961afaa94d3e31eae4bbca4dc37925093c0e0ed8f929a27318c2178eb524521dcc68995032151427e8288cdb9bf6450aa61c7a11ac20eb48f08fad0b9e35bca7394c32365540e77f9270a9974c0c9c293f8a9cb39dc8fe93071fbe4e12641cf371905412699e94d990ee4cfa918c8bd1e6e43a2822c3a725ce05f46978d2b18c64d0c3d992709d4f4bac73993f5a7ea371c97753f59ce634bc69593f525dd426e7319304a733415c7268d2f1a5648148289399240e42949784cdf999e01549f992a10b5d36de76d8ee51f9a40d29f9d2eb1ce61c2c6938d1f1df23bfc9c593f31ae93ffe99f91d7290b21dc02a54c1a18e35843d08c9d28da318c83f8ca720663a646518e6d1cfa3ea4a608d610f4241fc8ff85d3078647847478c43001e44647558fbd1cce454c99d8f53138a36349c291011fbe47f48089035260a3b946668ccf27b22c843f8919ea983503ca608f6b0fd620bc85f95191d024f0c9eb8dd727364f64a118a3d20a22224a5f8ff4a9831e8483f8ca71d3247fc8f08e8f1886003c88c8eab1f7a399c99d8d8d270a440487153c3a7863f8aa8cc8bd1cce3ab48ee50e39fbe47f481a8ee5199a39cc9ec939d178244aca12c877267951b664a90aaa75b3254631907f194644d47368e7d27ae34f49d68e80a26b4f0c89a50c79fe644a464e8ca72065436e0288e571e16436c9b7551f9e16547aa6bd4d7218e53f4a3694251c0639e46ea8dd11b6236b48718e732141438ea4a946b18aa513ca228e411ce6508c64d92f91fbe32bc46084d72856392c79990e31e663754a128e031a56420ca1381891f5251ac6d88dad1bf626d45ef90d9228a0024961900b1f32450c8f9855f1ef61d74a5189892a32509c4508db4aa334dfc4ce951929825212871d05121c65094a138a3d114239cc7d48dcb1b860fc48b48629297e4bbc80a4db586d245a2871d37f158226748718fe70a620e6482390a31f723a448738f991b4a36d490f4fe7933a5094a1381891f5253f46d78dcb1b5a370ca8391a3179e3dec80d8cbd26864d5ca7b8ecb04b61e649779233195b340c80a54f7831222847d494cd26ae33144799168a18f431ca6bd4fd28da39e4a6b94fd28da3084647867529ed535e97c91fb1fbe54763c38c54a2a3255ca6950c7a9fa51b473c949518aa431c8a8949518aa3214a8e94fd28da50947018e791f3a352c6ea94d7195a54748a8949518aa535c64294251c063754a119051284e072c4508fe6995b4be48279255284639cc8288d0703963f7c7208c91192632b426b8e4b1e663ffc9bf899d15823ccc6ea94251c0634ac8419427147a22846e58dc322d2438c6db8f8509ca20448c08cdf289136de7a7899d1e66509c51e81891b5e35246a28dad1cde002443190a3258e411c2e790e5234636dc5e78f7b2492406c72a8da51b524d5c7be8f570e1d431e64d92f91ce650ac4608fdea773002c9dc4d3790c621cc7999427147a39cc8a28f8523023deca9a952f26fe406c5e793229fff509c51e88a10396341c7398c851b5e36c4a9a9169284239548c08f4f051e3df47c28a9b294627cc7ff54d7a9fa51b4a128e031cf23e746a58dd51a9235146fd89b519364be482792551a56420ca1381891fbe39046488c93195a135c7258bdf228a002443190a32016173c8a191f31b6e3dec9248e131c36535ca1388a1190a0b948b49421051e2a6c69b54d7a6fe54642359485a0365214a244c7f979e1f3ca3051519ce64282a8ed4fd28da39e4a8e949518aa1e1c33a92f91fbd3ebe7b5889d22d22624a51545b9ed62274a2d4d9d92623f24565916d05e24612a8ed46d1cf254747e4949518aa3214a128e031baa36747d7915126fe525462a8c7f29fa51b473c8e7319364be4a6b8d4b1cf23e7464d904f1baa50947018d2b2106509c0c48daf1a9235146d69519133a431c7258f3317be426c7378db50012218c82391a31ef611ac9248e411c26386c753901aa9af50ac4608fde9b3b508c82894271a0e072c4508d9ca923096ca8b50c7a84e39cc720901b1dca3bc47e48c85284a372c6e18fc325de342c80a4ea7a90a51228a8cfc9292a315464294251c06375417291511f5e525462a82e51f92321463f94fd28da39e46d78db11ce6509c4508ea725f2) (ReplayFast.packedGroup 6 0x3c5c71d924f266a501498689d326dd4796a0791e52a924f0c9eb93d91bae4e6c0c4908327c23b6c9d553e1a7c232f49a1923319e23fd2aa4c99d1cfa3a04a7f90351dca4f928f2cca7281e39cc66690111f5232748198e9923fe328c7368e7d218e479481a8bcf27fe4e149e18e810bd613d43968e6108724a141bc93ef2a9226249828edf21ba4bbc97553e19bae374c6c6899d158247fc6b79035179e4f84745855f201e3ef4a599222a1bb17e45bf933d21ba45ba9d5cdd71b22374c6c68d6f1dbe3ba4982938b138a0fa472e93ab219a393c911855f1e8a4dca91dcf791d2a3a0476285eb09ea1cb456b94ff28024fec7308f7304f24c1476184391cbe3b7c942842f1ec63ad492e92e3036e48ec1ef92371df2463442e8f86a48335bc7d48c631ebe35a47c28ccb19a2327ca728c9d20fe329c8198e99194639b486392411ade3ea46318f5f1ad23e147398d2f1a565394808907f194e3a649028c9d206647fc6518e6d1cfa431c7b29425206a3c3c79b8f1323fe539481a8f371f0a34ac6938d1f202235bc6538e99194632747368e7d19823b7c7749305138a0fa4a0082e91d024f0c9eb8dd31b22375c9cd8e5d210643349478e4f27162bcc1ca93ab236e488c72b8e01256933067c28d2f1a56332c6678c9d194e40cc6518c631cda39f46608f7304f20e541eb8e5f207a55149e18e951d8a32042178ec11d6a48a491d8eff24e133068ff94e5206a3cdc7878ccf199a327c8088c9d194e40cc74c8ca31cda39f46608f371e1e34ac6938d1f199633446678ccd193a329c8198e99194639b473e8ec51902496c56b8e8127864f5c9ec8d8f1ba6375c9cd87f12466420c6648db7213646dc81b8f531b060ef4982912d2a0640f47c089090db60a4c9c592d31f223c8c7fd4cc197ea3a548fb93c30d5e4f5c9ec8d8f1ba6375c9cd88a10fe2508c66f916919824d34a948ccb199e3b0c78592391cbe3bfc7fa5529a36e40dc7a9938126093c4e9ff938527863a5474085eb09ea1cb456b8e6110e610e48079017219a49e4942838f29fe551c76f8bf7260a0fa472e91cd21663c4c7048de9170e4bc4927935d19de37fc92588372a523204450917913ee4e4aa94d0571d4e257485283ed23e54906a079241197a3b948f293e527864f5c9ec818926864f7c7fa8cf12a522252920cf85193e40448ff8ca3193a39b473e90351e1e3cdc5e79241133a53fc74093c327ae363c6e98dd71d164d3480790c30b9e552a920cbcf194639b473e93ff27863a547408ec5190217ac27a872d1cc221cc21c92411f724914942814f1be6496aa94cc8124654f964ce8ac11a5e34ac6938d1f240a35bc64e8e7d1d2a3a0464085eb033a454c4f381bd203e3aac82392431f4e173c97495032366397c2d4855f1d824f9483392092a52371c6e792ff20a554a690292231b92387a9f2c189244e4d0c7b08f7b235547967728cbd1ce633346538e99194639b473e91e527863a5474085eb09ea06749f285f925d63a9c82b93f30312454ca948af2a7e73a9c82b8ccb199e3acc3e78ec127e648e29f2cc811dca3ea499e83a725ce44749f2554b9b06540a6f9caad12c204a46f98f6715463e64700934aaa932f3c730907513ce10e4866901710e63cdc1f48e5d21663c5c78a8e09236a493c5b381291bfe4c32aa3d3fb190233347618f0b2136397c82b842f1d4e3ad42fc83a726794ffe79b8e731a56349c68f8ca71d324f5c8f28d8d1b22375c9cd939d1dbe3ba4a11908312ba4c149c59051138a0fa49ff8e9ea9ff2b5ca7f51e59ce633349eb93d9273a2f042fc933ca56b157c9b755459eca3e146958d271a3e327c6538e9919464f5c9ec8d3d1b9a375c9cd81032846420c9c581251df241446fd89b5194247dc2f3954502c21c943ae91f3154a09cc95a8fb323c9551685f8369231e260c7fa51e5a6be4792650cccb199e3b147609238a69b35bc80f8eab1b6e173c700934c99bf3dac1b483f1217e41440b08dfb0eba540c871cfb523e5426e7618f0b244e10bc72f4db79ade279c80f8eab25a6173c79e934daa0616a4911525b9e6e3c3c6658cd1193e328c7368e7d29fe3a049e193d727b2363c745923310e641d466489e724963c848d254ff8bd61cb4a7f9152a84b33346538e9918c63b94a128ee51f0a34bc68f94e520223ea464e8ca72066328c6318e6d1cfa3de47338189157e060c9ec926b24da496c9e190c5269a3a547408c51190217ac27a909f29e64c141f49289096236dca815425a3fa17e4822933ca3fb3a9c733818920ad36de7b982791ca3397c689cec11a2553ce5909348aa0746e41c691baa13f40cc7bb81610d6e42fc81e898906d2444e15391649ccf3b946978d2b1a4e347ca8693430a0e1ecc7c392e515d9530664a90c728da4eb46b087a1193a318c83f8ca720663a648ff90191a3e349c69594cb29820eb48f08e8f001e08a488c92bb2042399c6e28d8d1ba637346eb93852736320ca1193d921062f048958f8529860e54889938b024a427a733c7a1218e35841d691e1001e3aac6218f791a5e34ac6658ccf199a539465391ff18c632a499d8bf51cce540c80891ff1db63b7c7729305206a073c15a90f4aa0748c4762899d04f240d4a078e5f208a3b0499e805504de16bca8192a0a98351b486393ad1ac21e8464e8c6320fe329c8198e6d1cfa))) (q (q (ReplayFast.packedGroup 6 0x40448ff901918ce327465390331cfa431caa990351ad21cb47b084f51d32070c7988e910012218c21592c320ea4b1c96592431f4e4c948598d4f0bea4a24a07842f2a9e397c35b81610ce2417c7b38f9914fa4072aaad22724524974915905724d649b40c185cd17de4a7c8629555206a1cb4aa88adb0e023a9c88c81c31e623a44004842b20ea4c946a7948eaaa31cb47d48ccd09ea32748198e99239e45e44c490bf2a4a44640e18f311d2200242159075264a353c2fa9289281e05844fb8ea6a91f17d4944909f281d4476775911d19023b148988cf924c144766408fa91d8a060c5f79341268623cc67a916925ca49c491b8c33262135a688c8d691dce4cf41d385cd223a331c8bc8cf9002e4582aa7cf31190239cc3858d2f1a56349c68f8eb923fe406463388672a9e523c14d873720ae4474aa8548fa32e3b8c777948f26095556775934319e249c2aa9cc811d723b14775954d03064a5c92c913124be224c5868cf922c245e48cb83f119ab10d466a55519d4e27dc8bc548fa4c22fbc8bc89f707e23a9c9758d75271636fc6e0948f2a27544c820554f96c611a475391791142415aaa6cc811f523ae4775934111e6473c4108bef1c3a49c467c925ca57f174c4c09159257e003a8edcee723b64cf2829c189268537ce7348dc91c3e4812a60cc95298242ac6f9938518c641fca024df398c641fc8f25529aa524772aa5cd61075a3a0a861cd61206e54a68858f33269b00247484f239f1a008487650378ba63a0a6dbcdb726064e126dbd1ff20324fe28b7d39b1b1a363c8b79017085640aa92dd0170e1d55263ff9548a84b3ccc16c87ff1d2253de8698f9a9ca308fc7fb53799d924de2838cdfb20e1429682b8e4d240a34bc9788d2b20a242946e48e1ea7ff053c1709284a3cb47fc80c8e771936413aa02d1ff203225bca29554595ae1cb473053ab95ae398295ac42f244d49066fa8def2495530664a94c128da318c83f91ff2032329c6518e6d1cfa3ea4a7294cb2022327c92091191e6645340e18009187641d472792b518c6490488c914d2146173c61d8e4f00124b3c963900b20ea218c0e18f331b5634bc64f94e520223ea464e907f194e40cc74c8ca31cda431c9d5954527864f5c9ec8d8f1b16375c9cd8189147a508c85893051cc6501464592d31bf6337c1f89050a757453400492c710c6070c6d58e731996334464f94e51f52318c83f8ca71d32328c73693ab27864f5c9ec8d8f1b1a362c6eb939b273a228451e942313ee337c9258c8b21e22254762923322d23d3c4c4870f217e1d748288d031fe94eae8a68c3b1c9e3aac00492c7214610ac43181c31e6634bc6958d2720223ea46b78c6320fe329c74c920523fe327473e8e951d0231447628c810bd613d484b90cf206a4eac6408c51194e3a647c291e527fe4c1472883f51cba3dcc78a91b69ca33e146408d2f1ca232046978ec31e16426c72f9057085e344c753925d16360bfc5f791789ca33e6c6a890b31cba47347048e3d1ca2380492853aba756425c27a85eb1902453461d8e4f1d56002496390a30856218c0e18f331a5e34ac6938d1f1ade329c74c920523ca3bb47708e37260a0fd472e90b31c124bc499a92ff03661c449c590891d4e42944fb850729ed4eae9d58d2f1a56347c6658cd10312509491953aba7fe415c98283f51cba47348598f151c123e0471e92f1266a46dc97f8e011ee639440d98711214a422428393ab2a194ad6a0792b527864f5c9ec90b103124c147319035179e3a2a95ad14d1876393c75581c31e6640448ff8fa91d2a3a0462885eb033a433c7cd90351e2a55249f0528f97ea47da660c78126dd3c4e6709392a6e7091490b4db5931236d28b7d1cf22f23d3c58b83f10e1e42fc3ae9050a9670fa485850dd9dbe475a9f0d3052a8f3b849ff554987ea3972858cd911b1a42c2a02c8a11b22362c6e68d8d1a7a37147b28f331b5647fc651903526425014aa491f721e23dac1b483f1217e525c82855499eca426caa4924d1d82551aaa4cf652136489c926842f2a8d50165ef881120a9551e72f867104f23d248d989b520a955167d48c9d206639f474a8e811902425c0b090bf13120da48b4882124d649b4862909e99bf375ca118dfb20a2337ca5f8ff499bf36346c78fa91efa22243878725217d4eae88792a90ba94ffe73194f3157d394672e91cd1e2e38f4928936f1eea1e047285425a686141c3d99271262147967688ecf1dc24c141fa8e5d239a42cc78b8f151c1238f48db92511ee638049b78f750f02397c2178eb50ee642a2867cd3d15ae433a920cd2b1a4e347c6658cd1193e53948088c9d1ade318c83f8ca720663a648ff8ca31cda431c7af8d691f0a49046cf8c8b23ca49046458d9f1ade3ea46318f5f1ad23e146958d271a3e332c6688ccf199a327ca729011193a41fc65390331d3247fc6518e6d1cfa431ca1290351e6e4ffc91d93c327ae4f646eb939b11421fc4a1190832756337c64e8ca7206639b47b98279072a0f5c72f95452079337e66f90f1112a551c8b48f53138a23cc8cf9304aa8f228484d9169236e262480f90bf0b9e0584a8153ff9e6e367c6ca8f85194e3a646518e6d1cfa4ffc9c293c31d2a3a042f584f50e5a2b5ca7f8e6110e610e48079017219a4a0c94295471dbe4c141f491cd1cba1c3c8598e051bd2) (ReplayFast.packedGroup 6 0xe24990509f9faa4c82881ccf31fe947e677f8ff4a5bf174c798880521e94d9e7528e5d019e4d9aaaad1ff2032319c6538ca3298232747368e7d218e4794a368e7727aa4c1c9e190111d2a3a047628eb909ea33346678ccb1a4e34ac6979555226a358496f91ff1cee4c1c73e8e6d194640649ea93c31d0244d48638d611a5e34ac6938d1f199633446678ccd09ea3a5475c8ec52022319c64e90331d3231b48fc91031ac213d480891ff213e31b47b08ec523fe406463393131dd6070c6d58d6109ea327473e8fa90ba61bf481b886b188608a493d8fb91f623edca7d8f1b260a49045908e63157e060c9319131233e33247a98c3915464a2481e83871ecd4c4ea07886724c2060ca9592e5262648da881d1191dce06848818ee718da34bc6958d1f199633446678ccd1d723b148ff901918ce459c2178867208a4cfc7338183255244c492f91c7024a45828b3cf611ac213d48ff901918ce328c7d4940f0ba61bf481b886b001e416c8b38c6d1d8a44c467c9260a2cf060c4288e6326824d0c98282f111e63dec67a83e90902457497292891ec64fbc2e18f77218a459a881d0351e1e1cb415a910323ba3c6479c8c43001e08a49208fbd1ffa544ca07842f10ce49842e6933f24b24b9491e927126263b64092930ea4b34abc91e51f998da34bc6958ccb19a2333c6668ec523fe406463390c723f231b46b084f51d723b148ff901918ce496484f88671d723bac930818311ea4d0c5399196a4b3358480891ff1f52503c2e986fd206e39fc11490351f623baca7d93051cc6060c94b92592262497c5868cf919aa465a8fcd1192a4a05f41d38cc719f249c296fd2df23f2446477391d51a2206847738d611a5e34ac6658ccf199a13d475c8ec523fe406463390331d32411499f8f851cce47f40c19297075a497c03491e11f5a173c95f87b31dfe397c33891b323d23dcc1638161231a40f415390bea57f47fc80c8c6724c1344681a8f0f0e5a0ad487491dd1e323cac79c886b1886003c92093051f7a3ff47bd8d11218e358427a91dd1f5a173c114886b03423b9c6978d2b1a4e347c6658ccf199a3a64902903324be49846778ef71dfe4e2c72f8ea70ce20eb495f8f7308be46c435b903ca57f3b9c95f8f7b1ec637848c68e1f1bb2040c9048e1521114afe9428f531b06472c8f48b0d1f0a4a6499f4d1187be272447a84751a224afa8eacca71cee4c1c73e8e6d194647fc80c93d527863a547409555226a4b7c63390c7193a33346678ccb1a5634bc6b091f9223206847738d271a3e13d480890331d323ea4a0786fd206e5544435903523aa358473e8e6d194647fc80c93d527863a0437e9037001e416c6218fa710d649f46978d2b1996333c74a8eb91d8a319c6538e9924be553c0c490571d4e44b477f92dca25b47fc80c8c6724c147560c185cd10a2175c731934126864cfc9828f5705e223cc1f4848127fe4a1494490bf1ec63ddc8c2845523a934464e0845f09c6344489652bfa39646347a98f6325094b7672f92e989324ba28fccd61202240cc8ff8fa923f2070c7af8dab1ac213d48088ca923fe174c37e90371cfe21ac6218229206a3ec496e8eeb1f6e4cc4a7d8f1b1e6a4c145908e63157e4a5c93185af233e20247a98c391ef24a2481e8e37257e1cc46b4924aa3f3503c8fc81c31ac213d465491ff2032319c6518fa91dd6458c7758f5f1d723b1462891ff2032319c92f954f157e4a5c9348b0d0b5e01a440480c7239649843d9918b231a3dac2c591e119ae401c114516383062144731934126864c1417888f30f661204a7d92a3001210ac1cd910b251243148f08f771ed620bc8b190bea3f340d415a8f3121d1401e61c8fb129f64c126b4ce011bf645f296fd1ff218e35846978d2b1a4e347c6658ccf199a13d475c8ec52032319c64e90331d323ea496f8d6109ea32a474c920523fe40646338d69038636ac6b084f51d723b1480891ff0ba61bf481b8e7f10d6310c11490351f623bac7db933129f63c6c79a930524822c8473192f103122afc0c1929724c6497c586919f200e465c7a9813d251238dc8fc90891c1a4bfa6b4d40f213e3ae46288eeb1ad23bac75c8ec518a2497c93087b31dee4d0c55f929724c6499c9378b0d232e478c5a78c8d1a222c848034d69830623d44548e631ad14b7e88c8ee72a4a2f041d385cd135a415c973925f25be553c81a9551056a503c8ed939f1ee62d3c5b18957207a3a9c72f83ad0ce21adc8ac9475236155463968f0f1ac2174c37e91591886003c1148fbd1fae3f347fe8f192482544aaa7d34319e649826b4d19723c62d3c646526b9dd63ae476292ad24564a7c9508cf72479544e0ef8689005237647068e151be63e4c9048f8d25ee419c4298bc120a2049499f509fa06a1cb415a95539e62440aaaacd2f1a56332c66884f51d723b148ff901918ce329c74c8ca3193a3ea4640955519023ea46978d2b1a3e332c66884f523fe40646338c9d194e40cc74c8ca32aa62b6c38091190386447481a872d1e623a440048fb120ea4b1c99293212166353c2fa9217281e219c84f8e7320663a647d48989217e05849c9509fa13e39cc3858d2f06d20fc485f81611aea4bac6e084052a25427e8b48821213e49ac862509f9d322284410905724da427c7535553990234bc6958d1f199633446678ccd1d8a)) (q (ReplayFast.packedGroup 6 0x3e6c46892d51cae4c32ab3cc872acd55b66859232a8172d6ca055569a78e55a2aadc5d32ab5455616c9154aad73054589924ea8bf341ca2f5569a252480c64a8c5720fe4792ab3c2e522f15596767933caac74f0c74a537b856a1cb4798937aa853341c47494289e873d0c9865561a02a36f470f555f8ca23ae464392c1245155769e18e80aab7456490ec00f1f5a3ef47fe81df24393ad675c8c871d694fc66fa8df1014155666fa8df109c13f2e4b68fc91ac23c3c15a872d0586181480b924b10d62b748ac4df39dce4d0282cce0d20b237ca7eec72d056a25b46b087eb1fba3f2caac886b1ffa0bdc8704f139e264bacaa793f0a1d73cc487555599f7a003c904c96d22b1553e6e49024a7d3371c8124d0f92da477a973ceb91d8a315c1d385cd25ce343c9f4954f2411555e32894b725c601ba951c19d133a454a8aacf3126263ef468a522f9d7a3224917917917de49744a79154a45f3af46448235186a48baa47cc871d8a315c410889317de3344a47925d1da64a8c94f548f98ae111c93852a39a164a8a9a8cfc9190e31448e79179027e30d49a8926524514876014921ca583315c88b9270a1d73a440048c3b20ea43ac7f480292581445e3288c871a16445a689cc871d821a042da8d12a8eb0e9c6688cc6a0cf321c0058ec124b94ffe0ce93ff15e63e6a99bc13f266d4c066958d271a3e42947078dcf20ce4c028edcef1190e3b14683895d226217349a24c8d990e315c4108e1d1a1649c28f1cc871d8a315c9159229253e342c938520184ca1bd490090df27ae308483f90ab18c53ad63288eb4a4df331c75a842522f144be8bc91cf084a23cc91b912f26814a866978d2b1996333c7758eb91d8a315c4498bef252e553c950526798ae41fc9eb5007999633446438ec5186a19e4971923699af321c5f78e1d24d30d2492e5163990e3b1462b8ccf19a2332c6958d2f24d60d242239235a4e248d26b4c5eb00e213d479b92310e5a3f346ca8439202e4a2471f870ea9d353a48ef522d914232249168a2522f14236796908c9edb3ccc87351bf9c2e378470586231f1e346c7c654b193ce186ca5850b5a482310a9d1cd19274542363ff8f9a9a2312546888f8f9f1e34648464d119a46422c68851619aae2d82711ce231c2637848b090b4a4fb310c7d3886b24fa47147b691bea5bb3ff43449050a25b405c21c50899e62439a6f0c49510a6344481f52bf9e623fa2688cce71cd2420aa60d4c124064f1c894553fa302453c662953e99ab33548f953a586f64e928cbcee1232d32b67c3929d0b5d5336a3394cd25de32b28eac1f12a824d5a87fc72521fd335686b9332a32f2c847244ed98aca135ca0452599bf64316299915aa2c3346c691943ea6cf35ec6539032a4eb49d48669366a38f046404e93cea5534be45ad8fdea2cf362c6c78f3d1ecf38049254e2d92ae38b2860cd911b1a363c80b90cd28063a946bf90c0aaab363483a93132aa9498e775934325de33d480a516f98763aac72791b71e2a5522680cce32725536623894d923ad46f682f91bc98bf1cb499250d38bd6453486991529fc7329c8a49032a7874f0c62f8fe29a273b142178d1325c633ec6809236a7bb43348e6836b27b749e48669285239a37a49ae4e3ba292329c81952838e5a4c4a96fcfa9297322845e094b8a23b3cc46b68d6b03864f0c7488e8100121cb483a9312a3f3098c35b9288a9db53b481553c7994e452481954c184ca1bd490094c1184225bc80c91ff20fe3a5c86f53c184ca1bd490093c1278e41fa68acc3b1d21530665594c09a1f343c68a925ea9833254a604fa39ac2174c4028fa322b1337e51e8e54aaab363469e9075258a319e7829382a6273cc498950c7a3d246cc6c18b6725094826667925ea9373014a4d4f8f9c9a188c24a903f1f1e48247078e171a42419a64ecc151fd2403c985508d8c464232a60d4c120fe42ac63154c1a982327473690c71f52328c8ff8ca720323a648198c672aaa34f46c78d8d1ba637346c88dd7270a337c8fc946d29ca404464f8ccd199e39cc9ec91f703121fc45e08a3d2a9a4e0481a93051e560fa488e87a11ac24b7c88c8ee7267e4cf47c28877273a0eb4a6191e110d6003c80b90cd25063ef43878e5d1d4a4c8435581871c764d8288ecf55275a44747958d8d1a7a53ec9be800920ea4b149ed511da23a44628fcd555280a4e1288ec7012a49440e5118b31231d553677593dea7033b8c2149380a6274c4c9c14cdf994e3a64aaa93851bae374c8ff901918ce327481994c1218e337ca729011199a39cc9ec8bc1147a55343d08d61220640d496f91191dce4cf40d0933f273a3e141d694c323c221ac8668f73199e3ae4762938527b2332c91c829b1b2236348e58f53223a40cc8fc8c391cbe0b1c81e511da60a0fa47958e5caa9b2f040c488a11bae5394a118d2b1a3e332c6688ccd28da530475c8d2f1b1a34f480c8c671eaa4eb464092272a9a1c0488e9119206a070c7988e91001241d496293dcaa9b3204a728e991a5e363480c8c67193a40ccaa69525206a446479881c322de498ca074cdfaaaa50149c254039b223634a0151038312332c6678eb91d8a3bac9a1910324714b7e0e18dab1ac21e8474c939b1b1636346c78f3125be3edca07800922164b1c96991e11ed6337a931d02b001241d493dd3252627) (q (ReplayFast.packedGroup 6 0x267489052ab9a5e34ac6658cd1190e3b1462b83a72556331c685923ca32b22f42f590111ea2329c74c91ff19523d7c79990cf229a070c84b90d3206a002461d8f771ee6442c7558e4f1a1e3e6c7b58a7d1e2a3c2c75395491cbe4c142da8ee129e609bc097848d2329481e15a872d1a56349c68f8ccb19a233346438ec501fa343c00782291f7a4f247fe8f7b0d12544c9808e0f1b9e341c9039065255e111c77b9376a75b332c6688ccd190e3b14a9283a7198e342c9fa50b99a5e34ac6658cd1199e3a646438c5724d6111c9fa5579992a55e4ab48d6d1ad6499c9e18e8121723f2472090df184251b49d68d271f26315c83f94e5199633446b68d6b24ce4f0c7408ca71d324f1c8ff8e4121be3084a608c871d8a39cc91983492ae636dc78985eb199633446438ec524660d246858f33219e453481a8c3b1d564ee49138e5f1d8646dca878eb29e2744647898ccb19a2321c76292330cf2342c6838d2f1a56349c68f8ccd17820624450912918ae3b949dc9179267e49c49fa8e5f0bf23e141648f8d20f63e1ca8690689e2740d42f58c87244e3b0c9fd5579992a55e2680cd011e2555e6ab48d6d1ad6499c9e18e812af2315c83f90572172390486f8c2128da4eb49e39129194e3a648ff94c1190e32a4739922b20ae34bc69594e509ea3a6489494c1219e45340e1903500124b1c9f8905921064ba48a6842b0bd613d474c9205033a526c70f52e9a0d2445c9fa522ba23248ac6b593c320ae4a72915d06905ca394c68593f4a53b35b474085eb29ca40447e48ca71d3247fc654929d1ada3a040ce85eb1a5e34ac6668fc91d324b94772922b0bf23a9c9f292a31f0a279c0de933f208e490c7d385cd25d2419c72f522b999633347e48c871d8a45e499e867928e94a7681a8f3727f653fc7048ec3133a4d442fc8ea6aaf355a462b907f29ca415c6b68d6b24ce4f0c74090b91f92390486f8c2128da4eb46db90079d72315c83f8d6d1ad64f0c74084f5278e44a46538e9923fe53046438c531ae255c48b1900715b61c0481a8ea722321cb479881c3223a3a4483480090856194483a91f924ba4c8481e83df1ef6117c8c55267992a499a85ccc95217255a472090df184251b49d68c5720fe4f1ca60926729ca52c46db93ff8bd6315c83f9011190e0624450912923fe31449dc93371cbe42fc78593fb206a551c9828f2d07ea4ffc83482e5284245a476788f3268152c662b907f199653046438ec519a248cc0c488a1194e47fc62994832ae6503c212917922d21c0447991192282447481a4f719cb23dc42029050a3d7058413c91eaaa1f3ccc6648d271a3e0624a8693f51f1a4e2c3c08f4d0e2205bca87936ea7eb34bc695920527ea40546de8dbf1b82420c70f53efa17e397ca078eb327de0674865833b296155ce75c9226a173315c83f95691ad635b485c8c952ad2390486f8c2128da4eb4ab98c5720fe329c74c93c7298235ac93394e5278634ac69790572af2315c83f94e5199a4f1c65391ff2982321c6298eb9253a2b6c57e917911262fbc950929924ba40d4a92865122324474a07529d9d72315c83f94e520ae349c68f8ccb19a233346538e9923fe321c7628ea7253a3ae46978d2b199633448948c871d8a070c9158d2f1a56332c6688ccf190e3b1462b8c53223a40d493592a10016111c99b8e5f246a42fc24c8cc91a0e0584600930117be52ea915d0690ca2557c91592e3206a4a7c0378f311992341c99b9301217e22745ef875d19a94a7688c8701253955e66db957918ae41fca728d2f1a564f1c8ff94c10fb6129c91d85eb2252321c62b90cf229a425c81a8c3b02c23aac85f92a3266e41a49529117247948ee88c85eb29ca40446978d2b1a4e347c6658cd1199e333489491ff190e35b46469337217e48ec0b085eb29ca404427a8ca71d32321c6288ca91ada551c9828f2d07d24a2490a921315e6393c9658e9d2546552470290691e2a0b9472991171f36341c9038d5326024c7444e91e6a47740d4a0094ff27f64c144ce82791d863b7c8348c6124ba48ec2e6933eaaf33a9c57e95790bd640446978d2b199613d48948ca71d3247fc6288f33219e45340e19097206a002461d9547258e3aac72792bd260a552470283f51e2a420c85991cd284a46dc8208377033a41a468991171cbe40540b78dbd26c155e688c85f9190e32348bc50b99d024f649e1526f990e419c92e8e5f0ca23c2c75991b6aaaf321caab54bba976504294ed525253a49bc1d3529d990e224c70e9299253a341c99e90b9268955de62b8f9b1d864ab491e51a98bd6321c95189e7037a411c9218fa725d2397c7608cd7266e42fc0b091a8a00753948088d2f1a56332c6688ccd0bd63d548948c8718a2551c77292e5260a4cdc79690bf02c246a48348651208a478c99f8ec31d823e1472f8279236e400c8f551a993e606744ce92a3029e279c80f90470b9e46a41e491b09c132b5c7aa8c511c1155d68658f9b1cbe3b0c00591e29c13208466b8ec31d9e3e6c4f390751cc23d5c0e7934926094b966438c5700de387468592e49c0b381470491d2aae74174a6050599a4e347c82c53839e623a44a7680091aae41d49c15253a60e53943c39252aae3315c83f8c87245e36dc75c8cd7200e45e2ab4d56924033f8c89492031cfa39b464a8e9524024f0aab7d1532936) (ReplayFast.packedGroup 6 0x3b3c7cd933f13ce407c7c285cf23d649bc7b88d74aaef34bc6958f371d32385c82b90a527d22d941f6891d2aee478c8f951db99a2333482b90a523b64fa28f1d02107c5559e80195692252480c62b907f29824804ab88db7194e3a6472090df184251b473e8e6d24ce4f0c74091272ace400c9009129240639f4736956924ce4f0c7408c5720fe5304ab88db7194e449c4f591e31e6627ac2f58c8719a2332c6958d2f25ca55d499b8af3217e238c5ca9288a3c741a4172865122ca32542f58c5720fe321c9f08d2f19a2332c69592e523c645a47618f4f242a4232ab3d119245e559ca078ef10bd644a49018c5720fe321c9f08bf11e5a33446958d2f191a4cdc85f957511c62e5490aceab2429400eab491292406315c83f94c1240255c46db8ca71d32390486f8c2128da39f4736926727863a040ce8ad720d2387480192012ad244a49018c5720fe5304ab88db71cfa39b493393c31d0235346a789eb194e06748349165242a393c6a88f33251210ac9968e33239a449c64a93e0a0074464ab3922f89ae48baab3cee52252480c62b907f199a4aacab3933f0bf2400c8fe4e1da3fe40d4a0353e1a9ca4f848085165990e38647bb87bf172a40f485f82a7266e45940fe8e1c9b6f390486f8c21192a36daab8d1292406315c83f8e7d1cda499c9e18e8123fe390486f8c21190e3d5475c957124a61c0488c8cd713d64cdc8b190bf206a238c5ca8f3121ce10ac9448d4f2705480689492032402315c64a907f23c942e685c930f20ad39d6a7d8f291ce94a660d093e8aacf1944643956711262fbc94c956524b9555e7e4865105ca3a646438eb924ba4b8caab8bef17ae170c56d933719fe42fc38390571992341c6858ea72732227486c5579a2321c049d64fe38e5a184c9418f3108723ef480b8c3b16c238d49995569aad2480c7f19128aad355a46b58d6d2af23a549e18e4121be3084a368c6320fe554e64a93d6a8eb380479986070abe45144318c3b20763aac960ce571f3555e6ab49579240644a46b88ca7206549a68dc80451b7553de0e190af1e6653da7b1d331140e4c3443153ab8ca20b9427a85eb0e5a2b5c9d58439250a3d8c64392ad094646247b994fea6a33bc47e48c871d8a3ae49a8889317de3344934929ea4532bf42fc9178a6a33ae438093509a0326d48a15165827e262499b916524da2082abccc952af1548664382b9174254829f4d3e91a013c9678d8f25270d3ab607e92a31d5a343a9bdc1c326f5334e7728ebd19a6321c762865124ba48a497181830b9a1c4ca8693432682141c12d80c3246e4cfc67d8d0d258234847c3526fa7d241049755579aaf255a49338c5720fe49bc7e48d611a4e347c6668d6d1ad64f0c7408585278e44a46538e991c82437c6108e73298251d439682b52aa644649188db71dce4c04aa8948320d14c0615a8f0f1ac2349c68f8ccb19a233342c28c871d8a3ae4773955120d2194497191dd21d248dc6218f191a0e490498090591fb951d67e48d6118ae41fca728d2f1a56332c6688ccd0b0a3d4465391ff2982321c7628ca9206a458c6db88bd23ba08a47d8914d22323b94a3a8d0b27ea2f0499e933f10ee0154938826ea7eb3a6482b93f4a8eb51d494f933d267e16bca42526faad2349c7c9957924de390486f8c2118ae41fca7290c71b6e35b46b5926727863a042f58bc1202234bc6958d271a3e332c6688ccd1ea24f1c8ff94c1190e3b1465492331992341c68591331c82437c6108db7117a17aca728d1f0b0a4f1c65394c1190e3144799914d21a646540048863187610ac7c6910b1d56383c7068d0f1f363b0ca10956f281d44ce88c9133206a4feca008f0b260a397c76f94d923ae328499f80551df232b2937d5792ad2315c83f94e51ada35ac93393c31d024f1c72090df18425304628905724de55a462b907f20ae55e46b68d6b24ce4f0c74093c72252329c74c91ff1ce6530490390571a5e34ac6658cd1199e329c74c91ff190e315c0e1937b206a49ac22393f4a40f446485c90351dce3ae482b8ccb19a2321c76293ad03423a9c90390690ca24b8c91b8d0b27e949be6db919522324f1c82b88bd0bd653948088ccd0b0a3d4489491ff195249bca729011199a3d446538e9918ae31446548ee52a8e4c1479692ab267a4cfc7c2887700aa3a9c2d79121252e399c834526fa06a1cb479b93ab27f6500483a8ec3260a279c9378edf0b9a1af47ff513398ae3b9499e933f10ee0154938826eaadf278cab750c79782530482e8c5720fe349c68f8ccb19a233346b68d6b24ce4f0c7408585194e3a648ff8c871d8a39cca41940f0dfa431c37e8eb9031240446978d2b1a3e332c6688ccf0b0a329c74c91ff190e3b1462b81c326f640d4775926b1cc648cc91c93431ec2111c9828cc91dba3dec9fa848129f63e34004842b1c1e38348af949b2265431e88c8ee7267a4cfc91981a11f0a33246838d0b261e40d4396954f01fa431c39686fd1a4e347c666858501fa1264687886b001e08a47d690171f7a173c9e48ffd2372544c6c490b2a18f343c4358c43001e08a47d692451f7a173c9e48ffd2a26431c7078dbaaa9f34bc38592eb2a9e35d49f49041284600a48288ffd0a865452987cccb19a2321c76292331a163ae46679239031234bc6958d1f18ae4ee49a1927101724c3a890cf5101fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40cc894920320fe3a649cd8dd7296e2b6c0e18cd1199639cca11939d225a36346c78f4f18e60b0c8a0901722c210ac7988e90a25b45a47b582e5039619e4a079051246637ec5ef8cbd28e64582a5bc189190a36346c791cf296e3d3c639940f2282458498981c322594bfe9ec9384a86f44643809437270a22849ec5437a39e1abc7e48ccd19a250dc9ec512da25a0b0a978d01129c948169c288a127b15016a029384a55b4d446b4901912de514c9c25437978222846429179267a19e4a8b555b9dca4f7a6b4d3511d2e47fc83f9203225245248194e1994264d027facff524064f1c894522d990e3af426b922ca24f47fc80c896f184232549814ff5a6a23a5c83f94c1190e3b149c28cd119964f649198d0b1fe93ace72f940f1d660cec5e78689030a41b2900d56d1fe948b691692269f6b3ed48d950859e6e4212802d0050e1d45868ff90351a673254a725351a78e4d42629cedf29b155e66218d78aad32d8c9cf53519c8244a49018e7d1cda4d44ab491292406499c62b907f2af2314c69991351f9235848b091191de248040388e7d1cda4f0c74084f5194e53046438ec51952449c70c8d692ad244a4901926718ae41fcabc8c531a6644d47e48d6122c244649008e7d1cda4f0c74084f5194e3a64a608c871c2a382c70b8eb92ab6458c7e4555b9c3a0ad4396955b20d21944a1b92ad0e0a188c15a8d61240a347c6958d2f25e24bfc8748f391fba4bdc8528b8b1a0e23a49174d699b6e17ac45e8d692a32477470e886b202e4a247bb87bf172a38fc81e90bf01422d8465f8f5727c62afc0c1926524da419c898934f1d6619e40fe9112a6a33a549e1935120fe318c86f9468a6a332549eb522f824a4602699d1292406315c8b091192ad24804933907f2af201c473e8e6d27863a0427a8fc9194e3a6472090df184251b4a608c871d8a32a46998e73245e539480893511b6e17ac7048d2f1a56347c6668fc9245e3a646438c57195244a4772948f2452445c6438d2f1a56523c9148ee519a233347e4922f1de23b148949203253a415c5e09233267e342c7c293e52725445e83482e5222e41147298ced24c24cfc68381b7030654347c34e099c3a2b5c79b872d280253fc70493fb264a4c149148ec308723b7c9d59289281e16a49f95161aad244a4901926718ae41fcabc8e7d1cda4f0c740920109ea3f24a608c5322c23254ab491292406499c62b907f2af248040388e7d1cda4f0c74084f51c82437c610912729ca404484b920329ca315c83f8e7d1cda4f0c74084f51f9253046438f5522c638747f19069286e415c80350979b6e433c8a690971c3a002471f92c716c23d5c1fa93051dc24d2455f9340a2c344d46b0937b1c3a38dc8ee88bd22c636da71bc07109ea21ac11490171f623e2471b8e3522c24a22aafcfd522b555e689492031cfa39b4ab4926727863a049008c532af244d462b907f2982449caaf8f5523b644a49018e7d1cda499c9e18e81117a17ac7aa8c5720fe27ac7998f6d18763aac7278f9b26f63c5470e9549192a4f828edd1191ad2387464a92aaaabf44a49018c5720fe36dc894920318ae557c88c8ee71de23ae473e8e6d2ad2499c9e18e812402314cabc91350b0a41fc6538e992982321c7628e151c2e39cc6668cd11a5634bc8ed8ccd1dce3bc464392e721724cfa8edce1d23b60ad48348651286e3ad49719057074e48dc84193ad267e33246838d0b208206847c290a5202a49bc495840529d14aae6548d2f1a5633446668ef1190e3b1462b8ee525564cfc99e887700aa16bc35e929f1a1649828edccd1199a3b9c7788c871d8a1bf4396921d23ba477c6cf80fd0a86476c5e092332a4a4cfc6838d0b03423e14aa751dba0ae4a648ed555faad244a4901926718a655e489a94c12402480c73e8e6d24ce4f0c7408c5720fe34ac697955f1c2a508c6978d2b1996334466789eb194e3a649028c871d8a315c70b90eb1c3a49ac22392351992341ca58905120825582aafd0692abe4dec70e54b1862e02942a1933121ae47caabccc952252480c62b95792232480473e8e6d2ad2499c9e18e81296217ac7aa957100e213d46538e992982321c6548e151c2e53949ff8d2b1a5e415c8419041191a4cdc91490bf25d6289c5ca928924262bcc9658e9d25464c74834900905ca22747298d07214955e69009129240639f4736956924ce4f0c74094b10bd63d540388c5720fe449c8678c95212e387471e93e107ea39d2a58d5712ad244a49018c5720fe329c74c9267240239cca608c951b6e5394a5890572af234bc6958ca72252555c70b8d2f1c2a34ac82b90832082332c6688ccf00e2329c74c8c871d8a315c629911d1c3a3bac950926b1ec2002c223912f1cbe48d480a8adb1992341c72c92eb214a13947b15557a0d2555caaf8f311c3955c69009129240639f4736956924ce4f0c7408c5720fe530473995711b6e17ac6538e99190e32a470a870b2006559c70e8f372aee55a4894920324ce315c83f95671c3a400c9008e7d1cda4f0c74094c12ae236dc2f58ca71c2a385c4f590eb1eda41a4004842b22ca41d49448d551cc155de88c922f29ca40446668d2f284655dc79b8e08aaef4cdc91490bf2aee3d948d48e99190e4cdc91493ef27d24ee482b5577a0d20b943288e531992341c685957717824ee4a10909b1cbe) (ReplayFast.packedGroup 6 0x4d4474c939b1bae37346e294c125ba54cca1190509d6f4e741d68eb7264235042e781bb244241542d4835323d246e43388f7328fe397aab4d3d927093e3e88682c2a27344e48f952f184a62b2c8c74d419f5a350275bcfbd001e35063d0947d9ac245fe1d691e098e33334a9252199ad235c4819912924064d4474b94c11fea51b483f9385224e517488191191ac2503c64f8ca31d32459c621889724323c7c7958f391ce631c414d8b49290622548bf93511ad23a5c6b890332252480c83f94c128ba4e148938ff51d3251b488191191ac2459c7398c4303424e741d687a123c145fe8bf947d273a2d8c9cf517f9ac2459c2db8c431b1e362c79e8e0125a645fc1d687a123c145fe9d48e0b2736375c9ce917f09f62d8c6a0917b1eea4db29cfd06b273e10a475b930525e148666b0916711b2225c4398c431b16363c79e8e0124324b4c64f9385224e328c6e68d8d1b8a4c847bd8e7318e20a6c0819483112a3e3c7008f3d1b22362c7a2921b1d863c343c0936d058a4e740d095689f1f4154a3e939d03424b72a3ec7eb1ac2157c57591e11b0e47a296ec4fb16c641ac63c918e98e34f649c251039ac2503c64f8ca31ae240cc74c8dd71b1637346e98d8d1b1e37146d58f312206040ca4188951ce631c47f290890012428c8859075259e4b4c2e7932115ba37ec02b8f7b20aa47843c68b7b1b0e47a485f939d04a62b2c5b1918e98e33cc48b38c7110c606cc7374d858f1a3d245428ffa9fcb36ac6b08d6f1ae2494499a8c4310c63f947488add1b0a4782881d3d9270931c67988dcd1b1a37148b3887310c623649908e6f0e224152a2ed351270a35a474b8d71206644a4901907f224e3fd4a368e992736375c6c688050f42517488c8ee718e22f0473993a92106440c0d0939d01fa44148ef8ccd1a3e349ca118f39001e4cfc9c58fbd024a4b72881cccd2a4931c69ec9384a8bb3cc49898f9f1f6d39466b090369ad34d449c28d69203225bca2952a994be4aa283ed07d1ca24d1a87bcbc11dce43dc97c8fdf16b6517483e8ff698ef3e1408189b918ee31c463c823d22063df482894811ef6463c2ab918ca9033caca4055019ed60a6449590bf2a024142a36ce9926a24e1474b8dcd1b8a51b46b890332252480c83f912722c23baca3e81891f1e51f40c4935128da3a5c6b890332252480c83f9161197a4e148938eeb193e328c74c8ff51b9a3714a6090af193e328c6eb8d8b1ba636346c78e7324c63f246b085d3286d42be88c93431ce6498c9778fc9202a33cc7788bc11ae2375c6e98ccd199e44aca9292391f0a21dc75d939d1cbe1264a614f8fa81e4d0c7399540a4c706246e68dc52a9a498c44a547da6a251b474b8d71206644a4901907f27b24e129e8c7a123bd50de3d081c31b5635bc6b891e110d6310c114901724963ec43878f891c6a38a4928546da6a2501490193c722514bee9c292fb1f39501674b907f28094ab67c29142a4c7321c75c9263244d4da676f9368a5f74bec64794e49feb329c9a88d431a7a3a049c28e971bae351ca608e9927363fd46b4901912de30849568d711ade40cc894920320fe51b46518fe1190a327c44a943727a250dc7fa9351255a328c64f88951a8634f47408d471ad240644b78c2128da3f84a3e92ad26a235c4819912924063a5c83f938511424f62a3ed3511ae240cc6c68d8f298251f49a88d71206644a490194c1190a3a6499b90f1217e3dac57e82e50396503c7c78189215e325474b907f1b1a539480893051ce6398c9ce939122c13e3e799939b1a5e375c7268f8f20a24ea49ce908317be05844ce8fd1298d51f664281c3229a002496382c31e9e1c94a3e9168a7a344649e88f55193e32146b890331d324e6c9c28dd71b1a4814914933721e242fc7b582e50396503c73993d928464e740c4905102c22674aad91611e6e2f3c344906d1d1621cc8079075248a173c4f391b12372432c71583c91b754f467e493d1270a22849ec53d1a4524f446958e7327b2508c841939d210a33346688bc10fe2349c68f8ccf190a341c0e5951722d24cfc7a78c73153631c47c28125217e467c9c589f302c24c141ca91b9138a0fa48e885cea10b41446fd908519a23bc465e9200a10b45848428fc9136a375c6e98d8d1b1e3d3c54d90bf0eba1384302901704e63f3c87c9250a10b45a4172813f281e421485f53d1990a48a47e48f551d324e146978dd31b1a4044a7293d11fa6473c7b582e5027e072c7a78c73281e42fc8098189289a4f8c72f916106763cdc7598bcf24f6391c7b7947b2739404e7e4939b1a5e375c6c68d8f1c9a3e3c82893a9273a37ec3ae90832a4613848099410a40b4e1445093d8a15f3ccc38f90b1219a10ac8574e199dc238629c8cf3324f62f3c7de90751876279c9c890aea86f3fd49a88e97255a35c48199129240641fc6518c9f112a53046a18d3d1d02351c6b4901912de3084a368fe1190a4e14893943726a24e149568e971ae240cc894920320fe449c7fa8ca3193e22546a18d3d1d02351c6b4901912de3084a368fe1240a4bfc9a88ff5255a35c48198e972252480c83f8d431a7a3a046a38d69203225bc610946d1fc248149c291271946327c44a86af220e53948088ccd199e4f640c487f12a9a4e048b093052aaa3cc438f934ca5ff4bfc0c48fc9298232149a88e971ae2)) (q (ReplayFast.packedGroup 6 0x42f28d6d1ad1592469a6c6d1bf216e4bbc85e8dc71b923384671904120ae420a688d12317ea390486f92f923f6327c8fb51bfa37e34426e6d05727ed3a5e7fa91ff20fe39cc9f652fda5fa4bb49a8cdbd210d3fd66538ff526a23a5c6eb8dcd1b1a3714a608e99273651b49e38d71206644a4901907f270a06245e08a3d220a4e149a88e97278e35c48199129240641fca368ff51b1636346c794c11ac23c847998dab1ac2375c6c58dd31b1e3f948b3886322993f967f28f6d00124b4c56e8e8e9e43446479081891d32503c72883c31b16363ca0b4e51878635bc6b88dd71ba636346c78e5110d63eb480b90cd251a173c88490b11a663b945e08e7308e2536499f939d1f0a26749ec540fa81e39ccaa051059f921e848828fc91b1a3ccc8a68009187641d47279101296645847318d32a20b44648828189193e328c7aa8e991ea24aac6eb8dd31b1a363c1e1952107861e8466e85431bf2477c11490211dca3d645e0818922563e148a18f7b26a933767398cdcaa4354843d08d6f1ae2150c8ef886b202e517494655219ce63372955d40f27c607c444a92ab2a42334a882d1611e6e44044e6910508724334a598d331dbe11c4a6c933f2a023e146c6910120ea279c80780071e6e27348828f6b1a5e374c6b484b70a864e7485f8e471bc222246838a01024a08fc72a938b1ef651baa80d40f1ce64e74a119500a8df1f3ca37545d80e242ea644cc891d7a508266ecee503124e6c6eb8dcd1b8a508c66e9050a7b316a4a8150b19e5a2fc485854179c023cf46b094171ca134ce98290111a654e169a88e97278e35c48199129240641fc9ec93849e43458479b9101139a320c87a887320ea35fc56e924b13ce3c847cd510da21a1c3aa02d1f31c923e14061933ea78f4d449e39129240650129e7c34705724f3a893d23304b63922aa0cdcd1b8a3b94aa093429ad303f4882546da6a24e1474b94c128da35a46b890332252480c83f8ca3224e327ca2e940f22063f2490c8f311e5644649d487f11782520c44a8c71282a40449828ccd199e4e029d4d3d9270948668818fc928ba503c9a88d691d2e35c48199129240641fc64f9385224e328c7fa946d1d324e6c6eb8dcd1b8a530490c87f11782040c51e9483112a39cc9d490831b224d7c87f93511d2e37346c68dc5298206849d891191ef636147db50ffa73a43fc88c8ee7282a40446668ccf1a3e349ca11933f27023e34a808f85260a3e4c1f490c10b5217cc2589268a6bf3644a368d6926a24e1474b8d71206644a4901907f224e517490c8e73193e328ca60940f290622540818bc105363fd474c935f26a23a5c83f8d6f1ae2375c6e98d8d29822d8c96e8f7b264221cc21c8fbd24a230ec03890c121124e7c88c535fa73a43fc88c8ccd2a4949a693491e89b0b3e7c99050ff8f4235bc6b88dd71b9a374c6c68d8f1a7a37140e18fb70012218c61d842b20ea4b1c967925125663e4499090ff0e1e43042d48f7b217e0c5ca7692f120aa4ce47b989571b0a397a6c8d3511bae3a649cd946d1ad24e1474b8d71206644a4901907f224e517488192191ce64ea48418c9f19465304a079483112a28f4498810317821fc414d8ff50f423f246c88d8b1b9a36346e28f3d1c164d7c63b8f3d0f423f246eb8d8b1b9a374c6a18d8d1b1e37140e18fb70012218c8519075258e4b249658e9d25a2173c99293210e1e4c747bd8f7d276250da63bd1191dce50540d09011273a33346678cd11a4e508c99f93811f2654047c2930507d231dc21c900f219a173ca018f531b0638b48dc91e9008a397a63bd3211ef631dc6b8845f09c640f4876836b0d6e1aac75292d9242d31de9788c77217e38b48e581611cbe3b0c7a68a5b252a49da9afd3511d3239cc74b8d71206644a49018c9f19465304a079483112a24c40818bc105363fd49af8f3d0f423f246eb8d8b1b9a374c6a18d8d1b1e070c7db800910c6428c83a92c725924b2c74e92d10b9e4c94990870f263a3dec7be92dd286d4d7e88c8ccd2a494ec65b19147276150de9ce8607286e492c07b935f217e4ecc5658b8f25e246147b98f77237148666b49351270a3a5c6b890332252480c83f93d8a6bf373469e816123ce53b48dc80c526bd50de7058d9f1bf250dc14c8fd8a2075174a0793511ad23a5c6b890332252480c83f8c9f270a449c6518ff528da3a649cd8dd71b1a363ca60910322324864ab48f2b1e7239cc9d4908327b21fc4a4188951d6e0684a0a939d20224c146668ccf1a3e349c9c08f8d1f261e840388f8f28f93ade14d939f09c6347c84a5569a43235a46b890332252480c9a88e9729823fd4a36907f270a449ca2e91032232503c64f8ca31d324e6c6eb8dcd1b1a371473993a9210655a40818a3d2906225475b81a1273a0eb468f8d2728463e347c985a91d3e0eb468388e92a6646047c294d30db6442c3d0947ca9a747a48dc86711ee6534c72f4e9fa0a237ec5b28e9f201e0e3c87c4e9fa6423a7c7bd909509c64bc485f8b7b123a44e4a3e4eb7a6a235bc6b88c9f19465304a079483112a2d24081829b1fea3a646eb8dd31b1a3adc3f58d411bf613ec5b192dd20d63dec63c93212312403c4a7838f255a45ea6a0d39d1a820e3c87c92209d6f35c4819912924064d4474b94c11fea41fc8819119281e35bc74c8dd71b9a374c6c68dc51d6e) (ReplayFast.packedGroup 6 0x5422a66d4cd1f523f246838d61206e46041148f851f6239ba8b0d15d21ca45847c451d9a21236bc6e58dad1b8647647414d29a21236bc6e58dad1b86358481b91d9a1e6003c82d92bb22ba16fc8ec51618fde4762a95ccc91f7551de7a894fd28ee39cc9d390a126fe54ac30f90e3284d54aea13818921c64d0c9ab952b11d23b2c6478fa904b64582718c7a1289d438e6e58dc303124d0c76890e3299a3ea2871cc5d25de40528b0ccbd29fa34bc634826f02ca49c464b8d03246631f66578c7ca8ef51dc8b090b0a8ef4dfc73990a0a21344248584da189f63682a67caa520163e4436d94cf21f932467a28df9283144268848e732141324e6498c91051d54367ab9356a21344241e1937f2a1a51dc6ea9422991f0f1c64789d0a9cf0c5ca7385a91b3e438c8dc5477a8ee509a88dd14919c6446c71890871b8e514469453a5a29234a29e7d08f279d3a669d28e98a3ab475474c51c7a11e471aa66d4cd1d314f1684793c4a8cf519c74c54cba1be532a812d0251d31530e8a494c29c8339047f34d379c8234daa17d149285d51168479444a8a7423ca294e5ba292396a820d0512081495e86f92569afb45246be520fa292483a943d149250d4be684792f8a037390480d4e25a292389290fd149243d488e8a49222a4434524910528da2924a32928d14924a148468a49210a157437c855503da29240f2924d149249150b68a4911aa607437c9815083a1064102754d1491d5151de6e88d2f207e550c0c493431da23b9472591450012442ca3b8dd11a5e40fc6e58fa918ba4bbc80a5477a0823a648a48dd11a5e40fcaa1818926863b446e58dc325de405462e946b1ac251dc8f09051016a53344b9942c992339e46a58c912101324e73c8d4b19264202a10cc87284145866978dd12a86141c72353a39dca4d0aa86ce732a1a44241e190a12162392c9bf8ee52a864d0c0c49426aa1b44241e1950d1d115286820908329424144a7c8e44a88f511c0d980a52745522ea7c948aaa1b39046978dd51ba2406c695950d207e511ca7c948b1c8d543672090411baa34ac84194270312406c850937f2846543472090411d3237546959083284e28f40c4901b1f0a372c6e19161285220447d490250c3e5332a86d0512a1a5282884d109284e0624858952121be39e47758e50aa4339cca59549fa84e06247258e731dca52caaa0d541293d4aae73c92551a9650caa84d0411baa420c6978dd1291640fc8b0548ba91654228b0d4b31dda346668f8d27271554264298e4d031254247228d191a424e2a658cff119623f7aa59d0b12a5e4d0aaa0d4fd1cf2352c04e9080a213442473990a0a73b4de492654d9a9fa39e46a58b5b210143ee73c8d4b2aa653f40d09328a21342c47399108a163390480d8e88a213442482090df1d3245246ea942320a253f473c8dcb1ba235848588d6f192a1e84a6d930323c24094621822903423ec48108e4b21f6070c92881b31f1142c684794531cf144267e48cbb28d5505e9548e4a9977437ca138e79192a328c64f8cbaa553423ca7e92a91cf1394664a93029dfb30fc77e540fa5de405296fcc81114255cc7739179186a4b7a8b3c779261941e683a9078993b3ce47a38c9c9fcb32041f891789a0337ec6804f2185b24cca6c7ccf5088e33e481951a7a34e466a6c5cf471bee5062882cfe11d294e1675c9226a18b45646cf90c4a0673ea4762818926864d5c7688ecb04b64dd463692329ae33bfc6818a2f278f05449ba546d90ce4ef27a1d23f1e854e6e79b9322a983520c8114dc59a0628f40c4859d22e60bc49ab4d118e6a127c8b94d4da3c235347414ddf9ff6377c8cd519f8b3a4d0a8e5d3bf1872117c8e54d15917a469264bc86703121ecc9a18ed11d9e36369ba8ee3998a489a62ec2092885443e585910ea17b22f48ef5319a6661174990549d83425272849c8bd1a1d4ef66818ef72779517e541945ea2ab3cd44088e6ea26b37e48f9507990e2466a95bd2b720f2417c80e50a7a14e44d2a3cd47918a934a688d870b1a5240fa675cf31200a4cca6bdd2ed1b92421a701d08f278a3254631907f23c9405674c90b71fea370c80a5041892a41046e38e991c063fd497790b6a0833a647018ff5216e34bc82050df9842423e8478e4121bd3a666538e98a92b52547fa514b9c461c2c8a58d7b2235388e70d8e2299d333946348ff5216e33a46759155212636f43859000a2ab33a4675909325dd423e739908e9ba7423c6978dd3207d423e6a5908f1fe94fb69f690291f523fd4853915519364c64853913519023b147fa8cd1199639cc9fb90572ae648cc67c90bca6332fd498c8c5d1dc640b437a8d8d1c823ea464a93f71cee415c82781892032325c80d8c5b05d20b6468a52b19cfa39b4ab14d159a2a4ac47de8c66a2ab429c9f690291f52326c8aa90a7226a320475c8ec51fea33446658e7327ee415c913923319f242f28aad31918ba40b477191551b1b43bc64a91e49dc73b8c2148c231b1a1fc46668ccf233d45567208c951cee413c80c901b18b60ba48aa51a7a61a196a9f6d3ed1946469a9f6d433192a39ea6c6cd8d1fe950ce72090df28654f5e7fa8c951ce64f5c9f6902d21dd469e8d38fa91fea326c68881891b193446aa68d10a34f3fd48d381891b19469e75c8eeb197a3fd49a18d8d199e332c739923919e6))) (q (q (ReplayFast.packedGroup 6 0x31547698e1918b6409c9f18e4b0e3e44fc7bd9427114252b49bf8caf29fa36bc6e58dad1f564cb4812800907ce411c8789487234552ce72587012605409e89f8f7b1d1240647698e73284e22848a4950d208242848589109292a3154a56937f195e36bc6d68c7303e245a47e48f6b1bf6409a89fce89203239cca1390a128ee372c89f949fa85e4bbc77e90149da739cc85090b1292a32f465794771a92372c69f8c9f284e47dc9dc942f227e4bbc80a8cf119ea489c7698cd1246544fe73990a12212535c64a950d1d32456c85894ad26fe4e9c73c8dd527464d0c89f8e4b1dc24c0ca508c5b155a451438f949f1875543673994771a0e509ca868caf29663344a8b550d8312509a8add15b0312509a74cc189284d456e6e58e732162456c7769342a2b70deca0751499baa508a7b2d4fd1a923f1c69f8f64a7b3072c8c054b5a9ae35bc6ea8dd1158252d4a1a855f0db64f6490f549f9e5a527aaa1cd6f1baa37442e791b9236616a42af92209ecb027456d8f64a0a753f46a48fc71a7e17e415c8f649f5736bc6d68bbd1f5639ba657d477221253f46a48fc71a7e32146578f65a1563f82a56d4ad21624424a4a8c5528ee0b946428f6520a6328c64f8e731d9e509caa19421114206249ab828f18e645a2a56ce7321414a6e33891b2aa3b53f473c8d4b26124f548fd951d24a94b86a7e8e791a964c249ea91fb09ae315284cc3952a06360c8a95477a1624424a3b8e73214153362e78f331ade37546e88ac1133a4264a6651d583e24d5aa3bd4771f524dfc73994951a92372c69f8dc3284e328c64f818923aa4bbc8fb8c97202944469d3949518aa51ac7d494d729fa39e46a5930922224f547358caf0f0e50ac92a92e11ed627cca518db5114220844498e4d25364524a5652e1a29a3ec455e80091d3a4b0c851946b1f5235bc6ea8dd11b6236b47cc855f244213942d494f52a06528c7b983d706d236d481e806f054e4b848c75477a9ae51dc73990a1292a31548ad8e732142525462a8dd528ee3ea473c8d4b29ae554ca7e8dcb1cd617e456d90192652438ca119427038645347998189001230ec215900b1c9e3aac95e8e99232e316c4e2950d0f9e26445f194f71e2a39748e9867f19b64d828add42b22b63deca978e9b158235bca7e8e791baa36bc6e88db11b5a1c0426b9303133a468ca11839901d226848208fb9204243e47cc855f25193a6e72581c32a5e3754a11904117be3a6486b9330a2b7456c74d8189284d3a6e7d491971d36070c73c8c9518b644fc79494fb260630ec4ce949e9d374064744515b9c96509c0c493a299b738f49444e99a74e37546e58dc31ef654bc74c90412942061466d549f9c9e3aaca864e6ba9fa39e46a5930927aa47ec735550d938a5432871d4fd1cf24c0c92b8e6b91823152a66d3d924415436a8691b6a8ef51ac73990a0aa1b3c54a868e5ca213442473990a0a21344248588e7328ee5334a3b8dd51cd6509c7b58a3d21c612dc2e994a31f9250eca3550e3a1c64dfa735d423208153366ea952f28464102a3bc7eb0a8651ac9bf90531b963b447399543284e3174a0751099cf24424a3b94cd216239aca4f9477299a42c4884915b1d363b946d78dad284e0624a838d79001e416c8ae8f7b2685541ea3587a123be21ac0078fb320b65194a8390e529463dcc5568be3272a50ba74dcee520a5456ea4f9477299a42c4772910929fa39e46e5915b1b3e35847e493cf1ce6414c81294272a0e06245e0853101d2416c7d690211d363dec7c59404a2b751dca6690b11dca44248298e83001e416c6d78dad22ba3dec772942703124d52735ce6b22b6509c0c48ee520a653f46d78dad14be4be489f8f7b22ba14c47d693d09cd753f473c925516b63f7a8adcc952605536673c8d4b2612536492a5053a6fe39ccaa19053284d4e56a7e8dcb1ce64094a1388770b6a1a6c5a493952326295481e549f9baa527ca119040a93f51dca6690b11ebe527aa66ce73214151de8589477299a4424a488da51ade388ca938009221635e47e490a128d63a0c6cf91df259e3a74823900b08564d9c894920304ca1bd4a2790191baa4e9c8419427169206246d38f7f1b9634fc6e1946529460d3c33f915b23e63dec7c283d517be52848cb8e6b204a53ac7f590e50d363fdc7949275155a3882a66ce4b1ce64282a93d4fd1cf2372c74893311e662f7ca2291c7204952468b08fb11baa374469491df1af23f242b691d9266145866a48d450452477c3d09210a3b306cc0528e249a5335246a2886b2216519c99881c3241d519e6ea8d491ba235140d980a5266a4a1aa3bcdd528ee519c8585477a8464102718ce3123bd519ea3391bf0312388ca3b8dcb1b8634a48ec8fc91916398c84391611c9640042ce8d03268652449ab5161a21235246a2916123be1e84a279287203210aca935161a21236bc6a48dcb1a8a36b46e1886b001e08a4943905b25763ec40e19160a8cf509ca3b8dc31b96519c0c493431db628f48508e4b221253346e18dcb28ce06249ab8a3d214253f4647872b0f4a10347d4946b29460bc405a952b22e5323e6e18dcb28ce06249a18eeb274e44247a894fd2856323c87986bd02ca16bc1378dc31b96519c0c493431d963b449ab93a7197a53f46978c6904b649c468191712262363c42f8c7ca1e73f246b090f30b72) (ReplayFast.packedGroup 6 0x72474e88a1147a403c85186db22ba392c38093031cfe54fc967cf85024a46e41ca8d18a5c3222473995351b6a331472a550d9ce64284a6b8fa928263844a158f7f1baa3744a8e950d25c200242158fb12146392c83a92cf157a39fc88885a909ca5334a815111a66a181ca66911126fd52cea9d94131ce63844a1583ad281a33247dd515da95a3cc40e18e909f7739cc708942b28260eb46b090a11baa420ca138a3d1caa460ca9a840126fe34642dc950aa81b3584a568f0f1a9235146d88dad281a2a8c7dd83070f4235f27e0d0a1295a3deca9a8fc126fd54eea5694131ce63844a1590a1292a37548418daf1a9236c46d68fc71a7e3daca9d915d2a763ea47b594131ce63844a1590a1292a53f473c8daf1b623da4a6b8c5502c21c941f891e726fe072447382e321463ee482d950d1c8250d464a94b2a2bb528c05d89731fc24dfc6b088052a163a0c7b984990b72310c0078229285e3ee482d8fb11f3245745bc8f7b29563b4c7254f699f5252b473c8daf1b6236b405a8d61275e21ac621800f04523ecc7dc8fbd1f623da48f38f9914ce05841279101282d54ee7b594ad282639cc708942b2142525473c8daf1a9236c47e38d3f039623a45418fe126fe528c05a8d612a762014868950b10d608a47d98fb123ce058409a9417a88a52aca0b54139ce63844a1590a1292a375484194ad1cf236bc6a48d451b623f1c69f8fc928d6504c7b581cb11d22a0c7f0937f294602d4a9d880523be21ac0078fb31f7a3da48f38a6702c24c4c943944521ee392aa09ce73214251ac7e48e11285652546a48dcb1f8e34fca0983751112528c9779015284e423c6458c851fc20a64a628e8ca11f332cab650f7a79a423c87b4e7fa14252b47bd95351cfe4e6aa09ce73214251ac6838fc9295a327c708942b292a37548418ca31a9234fca1388a1147a39548c18f7b2a6a10049bf8d191e7216e4a30880518aa3214878916923ee25ec76294129f4b3e947184c7fa95a39e464a8d1926063ce463f4e119ce64284a4a8dcb1c223154a139511295a39cc8508e1120a6392c7b290e31ef23db47398dcb1a6e340c97790149a6f39cc8508e1120a6392c7b290e329ae34dc8a688631f4e002474e8fa91baa420ca138a3d29fa525462a83e71b5e372c6d88e5523023df4444946329464bbc83787251ed24054a17861b1ae24dfaa88d46b190a3344665956d25de405263fd4ad14ea31fa69bd4ad1ce6428470890531c963d948718f791eda39cc8508e1120a6392c7b290e31cd653f4a4a8c5507ce341c69b8fa71baa420ca138a3d1b964604a31906f285e3bf497790149edb54d47b68e7f979e4dfa708ce73214252b473c8e111f523f2473f8e111f923ea473990a11cf2544489f872b1a0e25748c08a3d284d44fe725913f28a539fe8e39427192a43ec08193031e623edc004910b283a20149bf95351949384673990a1295a509c51e8e111cfe3844a1394ad1ce642844e69439297e39cc850943926fe187c70895111baa420ca138a3d295a3dfc6a48d45111234148a78f850c56529c7fb8e4b29563a6486154bfa94620bc86894bf21424dfca5689cd1ac23dfc6e58dc31d06310c0078fa725764154837942f1ae24bbc80a54bf801e3ef49cd4e7fa38e43ec73f94ad1e6235848508dcb0c3e1e847db80092216478441794a3111252fca074e7fa6fe174c73f513f9d3252b2861cfb1242150e67398e112a2252b44e68f371ac237548419427087642842e994392a1643d453a8f73155a518c68c942f1df247247748e4b08ba430aa88d4ad139a3cdc8508f7b2a6a54449bf4e11a84e28f4a568e73214253f473c946b1a0e1cac7088e73214251ac3958d071baa420ca138a3d1d1252b47bc8dcb227e273469b8fa71eda527a89fd4ad1e62509c73990a11cf2471c64a8fb72606002483a8e9d227e3deca9a9441264544fe850946b0e56341c51e81031caa32944448e8d26fe12dca514e119c960ae40d0895d26064604a2f8f37139a3deca9a94a326fe12dca1c549fa302518c837949e9edb52b47988e7321423dfc6a48d451ef654d49cd937f20ea518400483930f9e45347b694ab1c2245f2769cd19284e3ba477c81250876472284cd4ad1b96370c9cd909920a93a664e68e98a1633d9487151c7a9fa39e48e39444a83b3584a0e4e99838635843d09528aa0752b479881c31d22002483a8dcb1b86540c1ca905526464c84122867f29d950d6a568f3129ae070c7488c3b2566002483a8db11b5a34fc93d8ac1286a0ba433f8f990c1200cc99c94eca04f52b407e8e7eaa8339e46a59540a1f739e46a5955329fa43ec98182b926514426774933eaa1b535c970951d229a392a8a4cbcf27354cde6429337294555b6763956ca8ab52b479b9454aa17542ca56515b9dee31729d3d4ad1e6e150ca2a54ad994652b473990a11baa4e9c841915b1a324524a8690412212372ca5089dd1c96414c81254ad9ce642846ea93a72106456c68c94ad26fe409c3e7910929ae3a2480c91492a1a410474c8e73214242c4a4a8c551da6386462d913f1ce642848848c95292a3154a7e8e791e523cb4a59513fa27e3dec64a94ad26fe51dca7e8e7919764c0c7e487011bf606141f48e4b2286435c99650279d3242c481393411db64424a6b8e8920324524a8690411d3239cc85090b1292a)) (q (ReplayFast.packedGroup 6 0x51ac7e48ca31baa35246a28dc329464dfc1298e3b255634ac8418e132492327c70d93cd2a36040c49894831b760a3c0228b8f159646e47bb91851b3a3df44e091ef1ef64bc2709cd491a8a384c9244e3ba95a52246e1937f28d624ac5ef94ab00123a74a3294a304a63ec455e900b2216428c7988e791baa37446b787a11c7647846cf90d9228648847bd94e31cbe34ac64a908320ae454498154e394b6538c8d94dc39ce64282a35d53528d639cc8505535aa6a370ca598dfb1d0650349618f3d1b2652cca9a94ad1baa3744a4889cd1af221ac80b933520ba1e8418b807101415246a4894b32a6a43eca6d94c89d073a0ca599535295a35246a2925724922734abc543da6fe39cc850542fa85e34a673990a0a2a3040c8a852c3a92252cca9a92c31a524b0c74194b31bf6370ca9a8d61295a3d447878d491e6e27346bc90f5188608a47dc92452496408417487a129b650f4176937923e638ac9a58f0b1d5e130c8484d29a1f6536ca6452c39d0652cca9a94ad1a92351492b89cd1af24a1c43552579cf2352caa99491288a4aa49944e83a92252cc6fd8dc32a6a3584a568f0f1cf236a46d18d6f1c46492c8508c431c963a0c95489cd28895246a598dfb2a6a3584a568f0f1a9235146d59491139a495c6e195351ac235bc96194b304523ec469452c38f42478292bd1c729922f7ca55800910c64b4c6d49248a92336aca598dfb1b8654d46b094ad1e1e35e4a488c431b52492a6e1d5350fd652caa64cdcb29913f1ea7e8d491f8e34fc6e155359cf2352ca6b8d6f2aa652b46ea8dd11b6236b4a598dfb2a6a26d492b8f372586535c6b794ad296637eca9a89b524ae3244a5489b51ade37546e883bd0d6e0f5c75180a70f1e40e480584b121f251cc5759250a9533cdca548dd51a56420ca7e8d2f1ba251e426b90ab2a8640fc850937f207a3462961d329229a070c5ef90d90012218c7d892512586402c9638abd0abe50f48a191e91f3236546c38d8320ba0b0c2a49474992352b479b8dd51ba2090c4ee83952286324436194cf24a140f68508c9f296626d4a1381031782328c6a48dcb1a7e3ba48fa8ca7207a006c77c8dad0ce209e495b829323653be6a178ef9194247dc2f39455231a28bca0754559306503a8facf85199a4cfaaa1cdd5284551ce35b83d72371495ea9a94b31cf2352ca6b955329fa35247e38d3f24ae26d46fd8d6f295a37546e88f3122ba2f7c86c886318763ec4851947324a24ae455e95430abe538c8f494ef0ae647d292bd3291b87370c26b8b5b24ae3f826e1d4fd1cf242ac981870118a954d66e595351b8639cc8504dc3a96652b46e194551bf637546959083284e040c4508e791a96535c6b7955329fa36c46d694951ce64dfc62a942b0bf24ca48a6800908564b0c8059467228650447bd8243294634643c595371f522a8c6458db4aa6b42c4a64ce73204952cea098dd5284641026e1cdc31ce642826e1c18507da3daca568f371baa34ac84194270206228473c8d4b29ae35bcaa98ca329fa352469f9495193e39cca51937f18aa50ac2fc93291b564534004842b28ce370c7bd82431a321e2ca9b918f23163ea45658db518da47da6e1d00b20ea37ec78791ed2642299c1768fa903464b4a708c31724a1504e69594131ce63844a158f7f295a37546e58dd11b6236b46e194b3299254d44e6954b10d6310c007910b1f723aac7de92bb0db63efc9cd90552a763da484c553ba8a639e27b4c353266954d673c94531ce64284a64937f2a6a3844a15941329660eb46b08f691a0e54ec6ea8e791ba236c46d6913d0f4251f44358c43202e3ecc99a8fb900e253d4a519427192a3eec08193031f2a45446cb942f0ce22652a64ce731c2250aca0994b3075a3584a5690a11baa420c73c8db11b5a370c40294c92a1640dc24c85b910d6310c0078229221650bc7868fb920b63efc7e0936b259e409c7259427192a3464092843b1d424c0a967d4ad1e1e39e46a48d45250e51146d18da7255242447988e4aa967504c7398e1128564284a4a94fd1cf236bc6d894d718aa52cc9bf8ac1192a4b3c73990a11c2250aca59937f28262b04a1388a129ae32547b4949518aa3214a9d8c9f194653f473c8d491a7e52d47bd953d26061c048b48e4b153645748fb800927723c1c24c942ea96b39cc8508e11285652cc9bf9413284e28f47b48d072a7652b46e591811f0a4bbc80a8efd285e19c424c94b51e6e2f3ca8f52cfa946058439292cf23ce3dec0e4953d21464c0c8ae87011c9554f6a568f372a7952ce73990a1292a3154a9a92cf2946509c73995352142327c6518f69190a341ca9d94951a9234fc4508103147a45a472a8a9b0f8a47dc3289174a59f39cc850949518aa535c7b48d072a76504c708942b1baa420ca7e8e791b5e36c44f981610e4a479c0e48e9d21461b6c8ae8e4b284e32543808a3d26064b3c8c04f69aa76504c73990a11c2250aca4a8dd5210653f473c8daf1b623ea47b48fa92a7652b47398e1128564284a4a8dd5210653f473c888929663154a138c95114228f4970937f18fe504c7398e1128564284a9d8fa9292a2224a598c552a1a509c4508a3d25c24dfc56094d722ba002496190471c8250d263fce4b0e0231fc98181251e6e26745e7914f1ef651827b4d4a313e63da4a6b8c5502c21c948f39427192a) (q (ReplayFast.packedGroup 6 0x3f2469f8df925a638bc5de873118cd455e92883170b52455c82982e90cfe1cc4a768e2f267214148dc8bbd035239aa829d46529ae428473c8d4b2aa63f1c994915d00124b1483a94ad1e6234fc93d8c669cd73c1499150a1a8ca535c8508e6b203253248299467285650f4a3294d72a6a35bc73c8d4b2aa64284a6490532652457461d92bd00124b3474e90a310c6070c6d59427020652b479b946b1f923c3c6a48dcb1b5e3dec12192451c1637e486d92d31c5e13748bb873107f244546c183871b424d84a178e751e9a4e72922d4ad1b5e090c7bd942b287a5194a6b95351ade39e46a5955321425324829932922ba30ec95e8e4f10c649147d3842b0386509c0818dd51ba24c7c928831729ba54d418b94ad1b5e090ca15946529ae35bc73c8d4b2aa64284a6490532652457461d92b9257a3aac00492cd21463ec40e18f371b0e2e548bb90d91b2e33ac2a482e929ee4892a6ed15729ba52b479b946b2a6a3f246e58db31b5a35fc33f8da1285e3c2c80e91c5036a3c5ca984dafa8565194a6b95351ade39e46a5955321425324829932922ba00249668e9d201641d48518863295a3cdc7e48dd51b5e37446d88cb5264245dc533867f23da3fbc6fc8b9524a150aea3294d71cf2352caa990a12992414c994915d001241d49d394ac9cd74284a328e6b1ce650aa9d3c689229142868508b65274e2284a1350a1a8d6519473990a1292a315464294d72a6a35bc7e48dd51ba24cdc4509426a66f4cdc7d793a702c21d748928aeb1d3a487a9d3d46b28ca39cc850949518aa3214a6b95351f924cdc7d781610eba449474e93a6a9bb53740388c3b08563ec495e94e122ad3a1e77481db1d0d38bea5695351e1e4c5492553a7a8ca535c9d38df91e7a1b6ca568f371ade54d47e48f0f1a9246e48f48e2f2426535ca5695351f923c3c1c786c32042403c98d924b0c4e1cc41fc93731cc1484e8f98a67069e255490989c5048a101c730921b26f221ca9d3c6db100635bca9a8dd51ba24e9c90f52d3aa6a5194784900b295a3f247878f3d1bf244d441b92d2a74f16a48dc91e904f236eaa32cd2b295a51944e693a728d654d4a7e8e791baa372c84191611b4a35bc7119367279a513c8509129087640649bf920304ca1bd481291611ade375484193cd1782388c85094ad28ca3cdca3595351f9253f473c892b1bb63e145ef89dd1c9634647748e87267e3fdc65b8d0d1dea4be46585025a04a4f3c725937d2a4e3fac004886320ea54b49cd8f7b04863464a758ff71736443a8b0d4ad28ca273479b95351f9237546e891611a8a406474451619256376c8b08b6515d63892912d4e1244a360c3df919922a553dea9a8fc9295a52ac00490751cc2299c61d92bd10c635249be93792146070c6d58f371e1e37546e58dd11e1653dc7938d83077a3d349b1922524a1351673c8d4b2aa637546a48dd11a8a5324a138bc118d247647c294ad28ca2734a9a8fc929fa39e49e793690f42316c1f482e92202320c21c90611b2a405c8b088c50e1d4766a33932923b24842634d42717825324a569465139a3cdca9a8fc929fa39e46348877279e42ec9b48df918b60ba44e2910120ea403c4f390db1f3542eea3294ad2a6a3f24a7e8e791baa374443b93cf26d21e8462d83e905d244046418873087236549289017217531a6a7e94ad28ca37548419427274e50f473c8d4b2aa627347aa8f5128d634bc6348d491a8a4ca4a55800910c641d4924939b195232547bd82431a3212348ad927104dd53866e58e3d29c2485aa32d4ad28ca5504744901923fe5324a229329291252aca1e800920ea3a74a7894a31d5239cc8504ea9993e52b4a228e4b1e6239cc754942728d6520c08194ad2a6a3f246518ca5051e3dec5c78acb19664c8462d8f5722d95506aa094c9288a519c8e35541a0325504a645467a3fe35bc994946708564572a22d4fd1cf20ae40d09302a8cb34bc6ea8dd128ca34ac84194452a46537c5b28aeb13ba2f0481f94492142392c77491f49d5339e464a9302a88b51946ea9083284e24aca22946b295a372c75486db2216402ca688f7b0d12090ca1e8e731a32456c9779014a88b39e46b78e23288a4aa48508e4a9d533aa480c892b2932528c694942728d652b4a9a8fc9194639e465a900f1f5a32cc62d94d1204239cc8b090a1100a4dfc9788f3926423d5c64f8c952606520c1478b8f159645b2978d0a126fe37548418dcb25e2515468c4ea992565194a4c94a31a523754a138931020651aca5695351f923aa425390291cf23e746978d4b1ba234fc98494d924aa392c8508e23207e554c6dc90ef04ca480c64c94ad100a3e948564c99a046520c64c8c93209e2e3c56587a1196a3eb494891e11b3e450c3618273230a0c5c03885a929ce455ca4092890a0a4ce28c2d46b04a654d47e48ea9094e37546e892511f2605d48c28f7723d246e452d8f73295e39c28b6c42922d95346a9a94d11f9132cea5691af9e5646ba65acdd51ba20e3c8a191ef1bf20c5c9104d29a95a3dec344824325e250f2a51cd2929454bc6a138e791baa420ca358ca30206346464a8c9f2606520c27192f0993351ac1299535194653f464c8cb5196632e46ce828ea5e34bc414753679c4642849b35465aa6a24aca5694fd17be52ac0048e9d28ca3ec455e842b24fe218c922900b2912) (ReplayFast.packedGroup 6 0x48266b09208a2af13d40e18b60a3cb1cb48f25351a2364d42a45cd1f1a4e33ea6e9c78d283d3f167378d61075a3f126b6cdd71ada00247db4e15a6f6345a7acc0fd1eb14ad67608c81256946967998e6ea7b3341c9ec555d9bae55726a3d1051a8d3c067808d6323493c066eb910b1e023c8e6ac8d5b23b93c0ea248f031e4533ee7078e171f1b3e4c7c64e4d99f63932743cdcd178236e47228e871f2539a68208e691f2d382e7058e151f2d50ee6e68a3d2875375e6eb94231ba550fe6fd87eb22854036a1f900ca237446c8064e0d9c1a4032695cd2b291541f683e900c9e473c8c80654a19a56528268ccd1920194e266959388a89351248065463a8c64032a7ccd2b29f152f669594bc9f2f34ac7cb5095a12a40327c6cf8d201949c669592709b7334ac6dc538ba7164032722cd2b1c894ace993870ea6db3d14700855f26d947063889332a0ef3ca479054599dea5162692d32920324f546eb94231ba542068408d2527f140366958853201935ee6bd93a11b8e4942aaece7d1cda499caae54e5a0ee53928d5d00f0a6246aa82fd54520ea483a65bccb7268d46f679d816f233532de65b933ea48723344ac92509f4f3e9c92191bd20be178c8e0548d85b25232a9cc5d32a71457664282e521e1532634e835321f945be3ff82d922de53ea6e0cdc11a5e508c841503b9bfe21ac6218229204243e49468aeb2075519e6e68189268142366e681891dda4d0273ccdef207d34f669e8db71a7a34bc73c8e43211a39e470694231a5e332c6688bf51b9a321cab69082a11b3834253942320524bcc701914d1876393c7558d3d25e6380c5fa8fc91b9a06247318d33211a067497a8c97210550fe05281b3287d35ae7978141233935b66b68d6b1e0135766ae8d5924953f1e798931321631174999551d940e450a907cd391a76483a6abcf0b1cf540ee7a5855f207544165fa8d6d1ad6441286ecdcd17824372a72cd3b1a72454ca7285eb1aae40d492488732649428626c9142a9af41d400493329f3f3cc4a0f8f9f2835504e6fc9412a8cb002473753eb8b72220c9f54d3f8abe54d26e8c86b001e4334755908ca5db3ce4a0d504d9e6a507a8ded2431f4e46f29cbcfa7272d4fde2029142a827403c1c782f70a6647b27fac65116c6462a6bdcd7b1fe94876a09921ca7db504c9f64e03a826380a74bd4131d2d4bf697e8ff4a7af504c9eb556ba82655aa933d41324cd43aea0990eaa783504c9e050cfa826433a739cff51ce61c2c6938d1f27ee4134976533ba8264cea6ccd4131b31352e9768ff4a05b504c81650e1a8264382927d413249d4b56a0992d49bb3504c6ec520ba826482a800d0011fe93c06a098f00a48f504c9234e79a7ee3fd283fd41320fd4466a099118aa6b380481d4e93a6f24932692c8bd214d4f9e56b93e6a7fb3cb49fe4eb19ac248c28f2c5f51ff934764958d0ea7fb0fd41f485eb1ac222f49fe941c9fdb3584a8c508d87d2423478a9548a7fb4e1c4358f1527f93c467888feca13f3ea44aa845d213e47b28b3cdff1e8e459a8d0cb13207d3fb64318fed1acf358c6b3924ca4b3061492c4d2da8264cec431914ca71f077c81f4dd585ee40fa6e7d1bf27bd3f866b68fe11d014a4ea098d6d1ad64a4a6e4d1bf274539a67348dc91b9e42da706ce151c1a347c693943ea6a337549a84ce799ce348c68d938ea107420c7fa4dd59fea37546968d1d23414f16a0993c518c640b464a90ef23c94e869d08ff49a8f429ca2593c51a7a351c7f08eb09a3b214c68e8d251d26383470a943e99bf35aca294e4d99fa337c7265135a82626d46fd8e0f1c1a2bac2af936d20164b548a18ddd226950c669190411a4241b2845d0811cee413c68bcd6d1ad65572690cd211a2e383c6e78f96a8134204ab19408a37f06246e6525f9d8a3ae492f4ce3858a3d1479d83951bbd39367268ce319c2346c691908b237d558e6b68d6b2ac5338e7fa8ce319ce420e6ea91a1a05e468481f500d9a5e4034841508b9c1638348459082a01b373c6e4903e9b9b37347fa4e4791f617d44fc90711faa3ff288dd11b1a3a3494a1f52ef86f63bb49a152098dfa48227f4d4131e3a358c7f492469d7f244c75f90a8a51f43f48cd858d1e3a46f27bfcdc71b9214cc9288df9036647b296bcc0506f24b5a9c3c8bd270d3ab645e8eaca1d30ad4874513b9ea23dfc89d4f25917a3c92a4bc3ed292d515e77b820928ad541679b9504a247448c94753799ace369c9bc50b7a16e391c977503fa16e40fc977506d9c8e1c2a817d03f0e1533a6a098ce9229640ba9eecf2f27b93d667ac906c9b1718bc6c54fcb9f963ea2aa4cf2d2a9154662c29518a5f7141c9a152df8e024b7aa23d44710a555ce6409572a9df2334a775329a65247fa86ad2fb21a947c64ac8bab0d3a47c480690fc9cb71ecc62e544ba8963e729a8d42d26a2396a6e0cff51b823724a184dd59fea36fc6e39430a37f3fd431191bf1f1a1c2c8418dc1200152b664a901b1cee326c82750b7a16e3fd67fa9413a82652b46ea9423208152b6a5695351f9239e46a58dd51ba234fca3294d71ade554c850951d21623f1c80c932928ce53246d58f3122ba070c0048863187610ac7d89075258a4acc55e915728ca535ca9a90a12a3a406473c8d4b2aa63f1c994915d00124b1483a88631b5642c4a649467295a))))) (q (q (q (ReplayFast.packedGroup 6 0x39f66e3902f236a352c6558fc91e72506c807838f20d241044398e7d1c86129c81490231f52420c4389146a0d338346e385331bf641a48f651479b9a4af499c815118ba3b743958d0b23023e146ef8f73228d33966eb8c951936422a834c8cd12b2487a8dace0d1b9a375c8da90831b8e40bc43882fd20d238bc6eb8dcd210633946e3902f1ee62ca44418395264e4a4c653907f274a554c6db84a7256238747758c9726864fac6798ca0a0d353248348f0f1e72345490f93511b4635bc6d38ce926b6129c86a9029202237ac7c289dd102241046b992032046219c9e38d7120623b4476b8edd1ce247fc8e1921b203216344ba8f0b1d0a472c98250699c1a21c4a648dc720d235dc4ee8811058a410490f8ce928963a5480c901b23fe43bc8df8507274535de706906917ea21c4a648ce51b8e43f46f28d77205a40a488f84a69aef1bd4a048d771bae502443894c91b8e4f047178dcd10e243f44ba94c91b8e2a3c19c94090f6644dc8a5944b094e40647f591971f523f2472d8efd1dba4a3c73853c18f66480c89b93c1256135de74a921f226e16748208ca71bf24e948f684a70d8640a48118e7c9ae753b46eb8d6f21aa40446d38d731b4635dc6d48da51e72339483f93c1223247fc9e190191d0227e475293051dbe4da49a38fcb1db2429a752c9751d4937ae7068dc710e2532479c8d15243e35bc86a901126a2129c814935b19ca002487e8ddf0b1a25d46f28deb1dba3d248158d6f0db6104c4019321201e0e3c8f78d01113a36ec9a991baa05741049e3902320fe4c14a768dd71aee35cc9e093c31d02339483f91ff203235bc6d48da5283640ac21c9119202e3b7c83e870f1db225b485353c79b9a340c43393c69a2b3d14162919aa6b72fd49ad887325d9395e0a890409d2b375c6bb8d7322963a5425393c32052408c9e0511f994e50b289bce0d1c5e5024438921f1e8a466c76d9354a813375c80d8c9519365022a25cdd71aee35bc6b98e9528964f0a834ce0d1bae373443894c919ca371c4f39069240644dc80d8e1d1c86129c814902d2046219c88f8f3b19c6487c6bb8d6f1ae6512c9e18e812062377c72b8f491ce24ad468a90a6a23f38346e694ed1bae41a443894c9226e390c25390292046219c672902d1c3a406c6e3911f1f0a277440882c5208243bc90f8d0302a235bc9ba93bf1da232dca059346a23f375c6e6906910e2532489b8e43094e40a48118e1d2036480c6e38a8f067243f42c68e85223e35bc9df948308be4bcc9498f49251d447e7068dcd19ca40b4438921f1e8a4db48cd92f31e6a321c8778ef119a255b2818cdcd257a53b47c289dd102241048778d0302a24dd48c091731da223a499f81d71f514a3e338928ea26f373464b90232052390c25350699bae37347178ce51b8e21c4653907f274a38742538d8f192e40a483491371ade435480890311b9a33944ee881120824464772911ea06343f481889751b6e4c149c28e6318b144de7068dd710e253246e391371b9a38bc7068c971b1e371c7759385233e321c82092f513ba26d46fd936d23e2487a89bd21f19c636da818cdcd1e7621c487e8ddf12ea3d249828e71206238bc7315031a7723ea270ecdd72aa63872949cdc71b7a480c94990311b9a50ac6eb9203088e44dc8259023192e406c65393a5094e39c477f8ebf27f140c681884a7194e50b2818cdcd2856375c5fa9203205239c48118efd187e3bfc75f87b32036326c8455293a52640c482592f320463664a158dcd1d823bfc6b890a920823dd468089b51bf61b0c91f8fb91e8221e464592269b3339c472184a6a52737346eb8e2f1f52480c5fa8ca7274a129c8148e7125e6408c6b890411a020e3c9498d99295a1ecc8ea51379b9a111ca41904b20454c9e79c88832106371c817941b10e64c9c79c941b1f7a003c807838f072a220c5948f732106371c817800917ea44dc735911b10ce08949f58ca728d5446e6e68bf51e72506c7de800f201e0e3c1ca88831ee633946e3904b2236329c83f93a51b96129c15a896d284e3fcc97a8e711ae2410449590c4a26f2fd46728fa91f92111c6809041209644dc83f8dcb1ac20ad474e53279cfa4c9c8208e6d1b9a480c8118ca71ae23522997cf4523394d6e6eb8d771ae6491a993cdd71e72506c439933b201e0e3c21c901724e62c045948009074614cc8f691ef1b2e24ac44e9155264e4d6c387869d12ea4cba9adcb1326b539b681484a7194e50b273ecdd71cfa39b4923511b9b9a220c59488712406408c979936d1a02410468181511ae24dd47388edd094e467434e911a9cd73734735839511062ca47b990831b8e40bc82e8d0b088e412c66c9203226e408c82094830a6647bc7b5892b194e4e942538e71256a4ed498190a699b337346eb839516523394653907f274a36dc25394831cde4fac88c8eff1dce3282825d04b1d8233626e5cdd71b9a554c6db9573214d44de6e68e6b2406408c6b891371a9339c4a35d3a5094d3366a1590292096129c77f942d19b242a2a13cd611d3b25b41d69158a59b10ec6e652bd947a3732a1ecb491b9950ae1978dcc9cd7152c6e6533982063732a76cbc11b99414e3f88dcc98cf26e46e64e2f831237328dac29b1b9935964508dcc9ac7358c6b291b4a5a7174c904536f83fe30145b04f4b9e964dba8a2d0a32289) (ReplayFast.packedGroup 6 0x4ac4aae896d18ae41fc88c928120da4784958955d23f2301484351f99b9a446468794492562557462b907f250241b478d896d1d8a3bc48fc8ce120e64bf48438c8b125614cc8868d4ca3f353b47178d0f22324da4a2492b12aba315c83f928120da47e4706944919564ac4aae896d2232349c8e08d310042383c9e488730872405c38790b31c2147e67318e1ca3c33f246b087eb23c2301484351e18586405c43591e0a383383467d91c0a50353b46e68e0d1d8a3bc49409369047e28040928cfb2716347470e8f3921d2322c83991c0a50337347628ef11f52321c6838cd1246547068e0902e9a3b38bc7314d0fa9da38346e68dd72562315c83f8d331e36557476291191de25124666933f199e334468f8d271a5e390ca11948b094e40bc8148d4b1ba236dc75c92391a1e380c7068dd709023e141fa896d1a3a21ac114901724f24a04942928923f2408438780370b52379c7ec90e126ba24ac73c951c9a3b3734717848107ea25b47628ef128fa477c8ee8d1d01fa0a64645904124660494683938b25ea3cbc9ee92fb08723f3470e506da0da385c8c1517f9c1a35846979423291640bc8bf8d4a9e5753ec70e8f2b21d1343e15a8e1d29f737246798dc09ba3375c6e68e2f28924ac4aae896d18ae41fc76291191de222f43ff8ead1c064ff46e8940123ba347470e8c8b208248cc68392fb25e9449e6e68e2f19ee33cc8934f1ba9da32ac9588c5720fe557488c8f1b18a634cc6538ccd20913c6e6eb92b118ae41fcaae911928923f2478d8ee71dca36dc7588e1c9e3744646669048994f375c7738ee51b6e3874a00905ea09353b482451199bae51249588c572aba41fc88c8ca71e36380c6eb8e2f1b9a3b149bd81c319963874a7d8c3b1c9e343c45e8d511a9e398c6db8d331d723bac7948e5d26863b2491c8cf31b81343e6eb8e2f26f63874a7d8c3b1c9e3ec42158d0f0a861b840e1896d22824dec70e8d0f0fd63d5469e51419b6e398c8a08d331eae120479491cd241a4f6c4ff92169e3738bc9588c572232329ca24955d20fe3c6c9bd8e1d1ade4ac462b907f194e3c6ca24955d26f63874a7d8c3b1c9e002496892c71f62070c8af896d07ea120479491cd242e38f478a8d9501ee1c3c7478c649e2b38bc6eb8dcd256255741fa8f1b09023ca40e18c5720fe329ca24937b1c3a53ec61d8e4f1cba3b2478a8ccb1d8a4e1c6db8eb91dd64d0c91c8cf31b8135be7318d32aa5322f4a944e8f9bce2c8c7ec4f1b9bae380a8afcdd7194e5124958955d18ae41fc7018d0f9b9a38bc6eb8e0d12da4dec0e18e1d29f600244318c3b22164b1c72790bd1a9a343c6db8d951b3e322c6a88d4f1dd6398c387938521664d0c6998f611ef63ca48e68e5d1bca3c5c8af924ea9f738bca7d8e631a65329e6eb8dcd28924ac4aae896d18ae41fc7628ca71f523f246438f1b26f6070c6658e1d1d2e3a3c7b585d30e0613646b78dd71b9a070c7d48c871f9221ac11490171f624fc48a693311f6e36dc78e8f1f270a49f4223834918c234aca1684a69adf507445e8d511b6e4e141a48d6f1c1a37346439385088e34aca1190409adf3e2400492c7058632fc9194e8f9bae37347068e9726f638740e18fc91ac23ea4643896d23c23a3c1148db71f624e149988447069230d4695942320813c6e6eb8e029d2f38347e48d6112da1fac74b8fc90fd63c6c78c85851ac235bc8f0886b188608a471b92411f62070c94681b326613a5e8f08fa11f6d460e706904128623e4c6dc4d2b9c1a4af47c28d2b230633f48415449a8923a5c9588c5720fe499c70e90dd1bae4ac4aae955318ae41fc9338e1d219e380a86ed11921ba539469952679bae35947178dcd1c1a4ac493390a71d2e320462b907f2aba554c7319179239e34cc7b58f4f11e625ec79683f5268242349ab93e32a2e3b3c7bd8cf122323324619922705b252847b091451e420e3c0048c3b22864b1c72790b32a9241b478b915f200153966eb92b12aba554ca008e029d2f375c65592b124ce315c83f955d1d2e554ca72911925de375caa98cab2562315c74b955d24ce41fc853944929ca45bc88c52ef9c3a433c701516f9c1a35947178dcd1cc63ccc6408ec518ae33446658d2f2846522ca039233205e4044664930505b245bca7d88631876393caa48f1725de0f9c8b488f326824d5c7678f7b19e2489c62f9000a5df38bc6978c9b192a3d545e98e7304de4bbc9384c5f9ec24c32a72cdcd214e32047628ef109ae17e48398cd124663324a7292931b915396a768dd71c1a522ca11902f1a96333470e954529ca21cc21c900f1ce60e3c8848f85024a410462f879f1baa47b418b8533251a3d2c927529399e2370262fcdd5228551266eb92b124ce429c8fdce0d1b9a3ea46408cd1199634bca11956d2105554e6e68dd7199633449588c5720fe372c93390a719023b149198cf91b814ac674b90192562375c984955323f6318c83f53279b9a3a5c9798cd119964f4a707ce0d1c8a383c7068e451a62346c99394489c1f4e2c84a8d231c1e40baa72cad71e6e539462f542da0da50b2993ce17205d487e8069040a9833734a6092f2991332246e651c19b72382e7058f92a0db38348208ce720d9490e7068dfb248647b273ed0831cfa2fd46e68fa91a16321c7638ccb19a248ca6e9ce0d0012374c0e191c1243d)) (q (ReplayFast.packedGroup 6 0x48729f6cdd727d9363e6c78dcca9433834a504e199c5e3862a19cdd72865317662e8dcc9fcb35947f254479c1a511a96fd2df1b9936de6eb8db6a32f38bc8cb556b9c1a375cab5553f9aca4af4a9f545fa57a517aa14d2bd2851314ea768c52a0e741cc6e64e639c5e398a875ce0d1bae43aaa10d4211b9936d66b28db4a77f375c9df5573aae63732a5cd4b91b9932866508dccaa9b38bcaa65525a9da54929c0d0532701530e70694c29f873f0c6e65483a9063732a7cce0d29f152f670694bca677375c99d54eba9d6373299ace0d2669524ea498f1aa8473834a114f979c1a3e5aaaece2f1cc5489e9138dcca7734ee46e652b1a77637329c4d3751b9942a67389202a5e74bcc78d4d7d995635f2943ccab250d38967068cab1c4948866558e0d244149467068cab24a1493e7068dd7249d4b567068dd725a937667068dd71bb148466559210a417375c905509da13a480a811d0231e3549266559248a48f375c923504f9bae413a983cdd7260d4c266eb9308a7ab375c9ea53f99bae4fe26dcce0d1b7148e691c8dcc9fe33fc46e65233a4663732722ce0d1c8943c66b290f09c9338bc72453579c5e4d5a9aace2f26a94d16a769344a59b38bc9a151c9a59a472299fd4ed267d4cf6a76933ca85750ac8545191a59a46428c7d339231d463699c918ca3174ce48c55181a57a46028bccd6522f145d699c9174a29f4af48a75173a57a45ca72ad2bd1ca9319e633823ca2d735948b551699aca45a2802c613200a4132a4ed4ed27125272673cb011e722c4c864907510e246d42dc8ddea0f32c4c9768f39110641e285bce0d216e339c8204ebd9b9a2fd40ce92271d723af4a6551199bae38346f78df7249d488e6558e0d1be20c5c9114f5d9d723af4981520d8bd62b5c9064df99c1a37bc6fc93349b1b373477b8eb910ce260c6c64fdb8ce23f6a76acdcd1a06167481951279da23b5489351679086459a916d22d1b99480e9018f1aa71338349c4895d208145166fd9143228a0e3a78dd4ed1e363d7488c8cab2562557462b907f1dbe4cf46eb8d951f923ea49588c5720fe5574a248e03056a22f470e91631b6d380e6eb94491b2a3f2465592b11f523c6c88c955d18ae41fc7018dd71b9a38346b0896d23ba08a46218c871dbe3b1477880711a7e53b46e68d811b1201c46b0896d23ba442c36d82292042003c7558c431eba3b7c778951925823c9499f904920e63e146bd8f85075a0e548f4855f1e0535ee6a58d7b1e7a34c47009535249647040e98a0128621c0c8f94d3f9b6e3ae40d08ccf19a2347c6938d2f2846522c91c93d32382389476e90411a962bac69f4d7b9af6310a6cad4ed1bae37347068f1b1eba512488c8cab2562557462b907f1dbe25b47628ef108ba4cfc8248f851b2a387415a8d331bae3c6c1f48e029a6734cc70180711b0248c46cf8c8b1ac241cc743843920ea403c7de9279250a279c00791df26ba0ad44b6800f23be34c47ad94ff27f64b0486d879f26e13d6e76f8d272382352c4958f5aa6bb488c6e393a1125603f414c8f5b26ba0f5ca7f4e879b9a38347788ec52462322c83982b51dbe4f247fe95451d0e347c693948b250148c615a8f0f12da43a48ee92311e3242d26cacdd71e364ac462b907f1b2a38bc7314d959a660fa47014f1ba892446465592b12aba315c83f8edf1e3636546fa8ca7197e1cc49188e1d1642519a65fcdcd1bae329ca24911919564ac4aae8c5720fe3b7c78d8cbf1bea36547628ef11f523f246438dd12ada41cc9198d0d16ba0d2433c93851b6e35447018dd71c1a25b445e91dd045240840078eab10d654642f58f7325824a247bb943d207643e489a8e24a87b50f47958693105247048c98d4a9aa3373488c8cab2562557462b907f1dbe3c6c7628fa9190e32fc77890732ada4f4c6fa906d200236f485b5231a9da38346298edf12da0ad491891dd001e3ef47fe8d1f1a4e34bca119281a38237547ad8d4a9e57412497e4dd1a23232ac958955d18ae41fc76f94ed199a4cf29e9cdcd1de24f4a653ce0d1bae373465592b118ae41fc69994492232557476f8f1b197e36547628ef1194e333c68f8d271a5e390ca1191c1094e352c8148dd11b6e3ae47959238994f33348244edf9dbe329c6994f1ba89232ac9588c5720fe55744b68f1b2502352c6a891e12232343c8fc8f5b1a1e512465592b118ae41fcaae896d1e3635448f08ead0bd6417c68e8e1c9d5b3544a2492b12aba315c83f8d0f12da3ab49a0954527ce10e46f3925aa683347470e4ead9e364a046a5944919564ac4aae8ead1aa2315c83f8d0f12da4d0470e954520be53fc9f3843907ae405c93c928926ba00dc3874f5ba9da38bc6e68dd71c1a4da47c28f5b1d8a3bc46db8eb91cc638747878ccf1a3e349ca11948b2472410476e812527164f2479c887320ea43a49bc956b10e2366c926919b1106410a9a0ce2f16424d026a8ce2f2562557462b907f1eae1cb49a08e1ca5833c7c96051f99c5e38346eb896d125647e47ab8c050e5a354470e8df31c9236dc7bd909310d6405c87094ed26d2299c7c294d4a1c33f249f8903b21c147e6a768e0d1bae38bc495896d23c24da47c291f910d608a480b90210e1e42cc29990e11bee450c9fb8f7b232e38728fcce2f23be0ad47318e1ca3c33f24161901710d645fa940cd0f2892) (ReplayFast.packedGroup 6 0x398ea45924ea0ef408c3d98dc0a42348447d890771cc6316c64a8c9b203239daa50cf852942346c6e28dcc9a37346ca7c8d2f21054e2e68f8d272715483e80592d5200237c46f791ed20d9465e8b19197260e40a47bd920f0b0a2fd47628e15206a34bca458d191dbe508c79a8f891ba6218c8058f7f20523dec9078d1929163cd46e9910b284634bc9698ce32106395c8114f7fa5e6321c9939041207e30142998f7f23da365c8025197a2c63dec5fa920f232e321c6ca51979dbe40a40e192f322c63dec5fa9197001241d495f937aa32f4ccc79a8d18a41f483ca569075257d434e6688ccb2ada37028b1d02922c62fd469d8d3921a6465c7c294a123f6341ca1491732302408c7be8f6b224e3f24904886b0452405c9438fb122ae3edc7ab8edb1c9147ee8cb94a117ea3b546e050d3a2c6434c8fd8f852942341c986917319fa4fc4a5e51279f0a341c8b98cfd261a449ca5e5197a0523a944b68bf51d8a34ec69c9197190e522c68c8c9519a2332ca11908b1e6a436475e9196a1b33f2472790411bf61fac74b90d9241e50cc6be92872442442c8058f451c0e4b4c85e94971a96408c73d949326723fd2727cd0724653af65fa91271b81465e814896d1a7634e47d492f3232e358475e90191a32316c79a83f520ee0b640048863187610ac88592491c9e49fca3e8481239a3534944814106d620bc9954ebd9d7a48447d891a5277e3bac9a151fba0523a948698bf51a323cd48fd8bf5224e37028fdd1fb214e514c0e192c72666408c61d94211d564ee47618f5d215217ac0b791b6a7e32fd46438d8f1dc63b5c91352c789ea070c9998009258e4fc461d8f910856218c7e4916725aa301439e936f22ae4cd46f2932ea24f321c76291271dc5434e5fa8fa921a63e14a508ed520663bca869cfa9232e34ec69c90d3203234bca458d1918b6508c79a83f520ee0b644318c3b2492393c24091cd12ea40fa869d0d31d7a48447d88e6ea06753e469790829d7b2fd475e8dc1198a40cc6e650d39db6487275ed02926122fd46e08c971b1e408c9c28ebd192a347c6938e7b21a61f3c9c54d1b9c8a346c8415163a2c640a45fa8d231ac225b470a901b295a522c68c81c3192a370479a8dd32a524fe488592d31a9a45fc8118f6b16c64af2691cd231dbe3a945fa8f5f26f647748148ea50e5a3cc45fa84f503864ccc00490a329da41d49638e4524f64afc85990231a36420c81f8dd510ce37748208ec119d64f1c8548d971dba3bec6609094a3bb483ca29943320ea55149f68c951cf5458e8148bf525e6321c6ca4e039bde4b52a5ed083297a4bf2a24c00929554c9e81493269b2b3344665956d1b81348e5fa8c8719a2332cab68dc09de73b147228d1b2106340c8b98375093e4e2c7798efb246631b49c44d1b9a36348c9c5537b9d8a406ca568d2f291634640e18c9519a2332ca118dc11e6a374c99993d5207e402c43190a7190248cc68190410a1614cc9214edf9a3e3b7a70ace1526f6514a76fcd191a4e1e343888f8ca9db1cb469d8d390012218c83a92c7249253b427a81c3216540a68148ea59c86129a8e0c83b0e6a47027c4c1c31f1145e68bc91229e2f4cec4318e6ea31b35746b39248a9df1924548928a9e8712dc8ac4fc7a146403c7e38fc89e6f3cdca0d542b9d7650aa629cc532651422e6938d2f1a3e47028ffd1ff2032326c64a908aa1573254855530d9a0e1cac8c04df7906246026decf471b7a403c6fb887320ea21c492791191e8e4c347a194ef010e466a8c7d18f0aae4632629cc5318b53cbe4198d6b1e5e208c78b8ea4a80f07c49ab54ef90e6403c7de94ef071e501a992c7b31b91378e9918de32649484669c8d3b242141fe7988b0124f55296a2990a69ab7356c6ac94a4a35b358c9085063979e452483191aca35746ac9914e25a4824b52808d011260d338e6b087eb1a9953265ef94bd208150667979418a5b74b6ca648ce31c49315e77b8ee29e3325b478c5407a44647b27cecf471bed37669208dd89e331cb46b08fa31e320ad439692d31e1e310c9208e0ca60f4c1c7ce9406a8c71caca31904f9a0e4602a1dca832875428683690411a963914a758f96a617403c1c78f7e9bef37dc1c790a1261539de8278e76a2d7358c9245179a2f245ac64286af1f5153b6ab592bea75f3e849d74fcd8c3e518c8c04e159a7634e47988e151f9a41849084f119e8e3c426e7cee51b9d45166408adb22f13fe67fc901b206a4fe48a29328a57b219c8c54ee3888e510a9ddc1b3014a49429acd0a3295541e67a49078a4b323ec92c4c7b9dd61ecc90e4cab90e246d42dc90fca6430bdc9905369a6524da462d4f1b9a063ea476293bd152631b48b9837524655306a608f1aa48732ac9214dd39956374a834ccab20d138be7178c7b26b13b066e68ec11dc64eea95ad2b51b994f6695e93d8a7bf38bc9ef5109a9da4422907ccab241d45766b2915ca68738bc9a150819bae4202a2cd4591b99414e7179342a43b38bc9a14d11a57a34427bfccab1efd52b66eb94aca6d353b49b451359bae44d27f4cdd71fd134b66eb8d2c9d0b3a149014e5b9cb63732845cdd721153fe66eb8ff8a78b375c9e2556daada37329c2d3851b99325e64b8dcca887510c6e64efd9dfa3732a36d46d1b99515ea2b8dcca77b4ef46e64d719ae23732706ce0d1bae))) (q (q (ReplayFast.packedGroup 6 0x427c83490b3207d385e70b8f97249e3d146f4919ca8672fd4a198ce117ea13d4a5c8f390e5a325466894232916422c81f8b13283610e48079017071e31b4299945c98db33847628ccb2082340c9198c8118da429c6928ea52406373476e8f4926ea39c466293b69a4b34949818ce7293a352aa2ed1ed1b2e51746fc54b9992a3334a5c54719e761f3c53a94709a2f345c8118dff1e8e3cec7aa90ab18c640b470e901b21de4c249ea90a7256a42a46ab816f0116469c31790411fca17e48db92fd272e06f268bcdff1e8e3cec3e788431a2d50cea2994332052429c9168c7325e552e68558c63205a387480d90ef27aa532c85387012a4948b6643922d1cf63b9c38094b898e74b7c64a8e7a9dbf3b7c68c55399ac254e2aaecc732ab9345e3bc91a6a9435284a198d17192a4c0a76fcedf1e6a3f1c8b18f17286631ec7bd93571b8233cc67a87b30b3a408c78094a1270a3ea47e48e6f0012218c61d900b1f2250fc83690411c2e43f47b986c90b7242a46a585b5285531ce6438c72a70b42ac78b943329423bac65e954d22463ae49c28cc3199e48e2aaed54d22454d5e8b18fc718f64d5c7e391631e6a3c5ca2990a71b82557464290d2aabb31ec2ce8cf121563cd478b9453214e3ea4979955d27be3b3c0e38d8f22461abc6668cd128463394633904120323df40c28dfb18b60b6466a53dfa7be448c6408ccb1f854d5e81187b31b8131ee8558f351e2e50cc6e08c7b26ae3cd478b94331e025284775905298f7408c64b912318f652848d2886318763ec47558f91157a501c7d48e5b1dfa08247688edd215238bc0b78f0b22ea3fec6ef91b71ed613ec9d08fc91f4e20e48dc4c73888e4e12780cf35234a0f0c3e7800918763aac78052cd9dd648729abd0ab1e6a3c5ca2990a726ae4b347688ecf1b82363c89181f118e63ea47e48c85288630d48b44d8f9902363c91353c59baa4102814d0292789375e8148dd727ad359675292031aca516a854cea521514bce81492f2a05b40a48165035a06a4c1a84ecea52139408e8149022a247328c64f9122a60b4c14808515da03633927e3cd191f8e458c76f8f351ef63c5ca568dc122ba367c79a8805264641d40048e6e9b3f40a48118f0f1e6a367c976907528c945766e08ce11ef6457470092d49acf389c6b34f939d4a127c4448f93213a38cca774d9f9e6a3c5c6d58d9f1cdd4b56a459423207d38067878f351e2e36ac6e392ed1f3e21cc9288f451c0246326cfccef0012218c6cf900b25aa44646f891eca16f410470b90b69f8f3b7c8b18d19205236ac79a8f17295a3c3c7e38e0314ea2c4c12190231b3e52aa701cea520523f1c6778f351e2e36ac70190291e6a52347e38dab237a3a947e38cef1e6a3c5c7af8dab20c646b48548efd1f524fb479a8fd7100a15b4a6b9322a37b408c8de8d611e2252aa8decf351e2e514c85391bd18ba08241728edd231546f67528c9f194642ac79a8f1728a6429c7878f5f1b563ea49f691bd215235c451792b52562448c6628cc91a1243c47b594ab0012218c805918d22863d147344e03a5e63bf48548f491c0652aa9acce291c4e46328cdd3a11a96371c8174d9f9d4a33bc00488631c4a4b546cf8e17231a41047a48d712151380e78780091c06218a8c5d18b1ee6466c9ac8006a35b3c3c7a486c9233621c432d8e03a0ea46349768e029f8f3f1c8d69167162630548439000a2cf358479a8dab1e2252aa8d6d1ad162630548439000a35b40a464f8ca3235a408c8558f351e2e514c8538f0f286636aca4691672192448c82690291d4a408c1728c851e1e41d496293231e0a46f48548b3b22ea31d48b4504d801252aa7e3cfc7162630548264fc7a1563cd478b943322ba3f1ca559029193e328c81192f30012218c61d90751f224bb4a8294a12982448c6fe8e431b7e3d1c87e919d1ee6256c8c785e71d0937f68439000a09b421c8004fc7a2ba3cd47878f171b5620147e3932310e641d4004904d1bfa422c8004dfd9b7e3d1c9108dfd231945768148c9f19463cd4a4692f31f923c3c8558f172866514c6d590a722ba3cd4a468dab1f8e001ca558f0f0012218c83a8f0924824bb48a492d521fa3d1c36493171d25457681190c922ba448a712c0091c4a218a788cf0f0012218c788907524824bb496a529b957a4a6a864cea5256a520c64490a9237a39ea8b3d0291d4a327c6518f35291a46b481190ab1e2e514c8538f0f1ebe36ac7d493ed237a42a495a91230d5e459c7878f351b5641d486492ed08ba4ccc4318f11241e4b541f89241191645a28b3c00929553c466ff8f10a37b3d2478591bd1d26196a8d6d1ad14ea41d497694ab10c6459ca45924ea35b0024a55506394ea3c3c79a8dab22921f3c5e7887320ea418483189e7001246b48aa8d5d1abe241c6648def1c0239147008dff1bde2f3c69c83e3162a493c928859b03be379c6f691490872405c732882326ca454a722c8732292077c53a857906b24e84697903f1f2e391477a94eb181e3e647ba8ff0a7db3a94a19945327da528664a8e7aa2c7458ca5091969c2f36e470b8d211f2541de34e9250a4233d248de54a197ea528464390d2a1fb466c87e8f451e8e494434e92d4a9433ea4a50921120ee3cd49c55077a052070c999800910c641dc8058bf51b8233bc76a8e6320524bcc92c94232081) (ReplayFast.packedGroup 6 0x25d481192d719553d7666792df1dca32f46658f5d29f648e26e4cdc91ea20154a7d925ea0e73b546e04dc99f523b9465e8c63214e32046e490731f8634d4678885d24e24c42949cbf525be42ac631902d1dbe332c87790291bae4a4c64390d2a5272fd46288fa925e64a4c7758db727fa551c9824eeb999e32f477592cd1d7237046799238a527334465e90a7190248cc9498ecf1b1e3702949d29324394b7e8558c63205a3b7c96f8f851d8a47fc8ae90ef26d24f4c6668d2f2846522c9c58d071e724cfc7738f2329414f4e9b490ab18c640b476f8ec523fe43bc96f8f85220a33349c593d31d9a4cfa791c9cd1e465412683cf7b1baa4e3c8208d0720454da676f8ec522ba4b7c9c590ab18c640b48ff90ef1f523e1479c93691f0a333468f8d27284652949a25369a8a63334672933f20323b9c9b494a105d244044e68f23a0ea3ef483089e7001e3c8a762d2df1d8a4b7c979903523424e2c6b08f3921d146868d0938aa06b4bcc7d492df1f0a3b7c8558c63205a387481a901b295a43bc68c9309192a333468f8d2728464f549a2933f1dce39ec64e94a5214d3b16762938a9a0f341c474918099132fd4aa28c8920464e3c8f24ec597ea321c7628ccb19a2508c9e590411a0e48ca9e5cd271a3e4f2a9e9ccd11a3e349ca1193d320824f2e46689591f1946868d08b13284634bca45903ea3433e147d48edf199646845fa8ec51a7634e49e58873249232546668cd1268a4cfc77394ff20324da4a009303214e32049219232a9ff32549ea94cb214e53fc2fc8e72a3432fd47628dd719a234bca11948b214e320491991a12487522ca1192f3279621cc8078fbd071e490c6818dc0a48741044669223248552962fc92fd058a0d4c7c652dfa5be4574a5291af2716508c97651afa8463b7c96f938b22ba339480c8d2f2916468469791af1f513c8e791938d24154bb68558c63205a3b7c8ff90ef25da3dec53a8b130486408c697903f208223a470b904ea5db4bb476f8ce5203243348558c63205a522c697902f23fe43bc79c905d233621cc21c9075247e21c483b924f20022c0483c8d4b12ba314c8a3945f12ea408ca77909ca19b4104a458d2f205e41748cd907710e610e483a924f247e4334438941320f249446a58f2f18a54bb6a458d2f25da39f481f52eda91634bc976903e9cfb41d47e48d611e7239f458088050ba643d283ccb011e7241e48da8f3f100a16e47ac507799de41da8cdd48b1a5e4bb481f52fda5fa33848cd54a59a32508c96f915d294a3ea48828ccb1a5e3344ab69082a8a742ac853945319be3f82a52d4a528464414665936d19a255b29b6cd2f2105529676f94a526da2c4ca118ce1291640fa9b6d42319c246bc80c8ce4a94b508c6979082a20b42ac6438c85220a529283bcd2f210546be979948b235e40fc62992ed233621cc83a8cab26da41da8d7d2f31e723c3c8d78873087241d486688712676493c4ba8f2f265d4cee99d8f471bfe35ac8c68f3d24a1385e5008e16a5bf4e2c96f8dc117ea34ec69c8edf19ee33d49e48873249236f49e48fbd001e0ad4a0e4dbda5e6321c8694cf59dbe4b7c6e08cf712da3d4467a8ce117ea3b14855901b1b7a3ea47e48c95190e44ec8408eb9244d33de6788bf5213e33dc7bd93cb201e0e3c83a887319ea33cc6788cef2986408c0a8942329164104834924e99ef4bcc64390d2a65f4cbc92854c3a79641d443889e71a7234ec439924917ea3b148558c63205a332ca618dcb21de32546678cd12466320463590a724723b9c981509f9d8a332c80d8c9519a24f548538c8124654b7e96f909f1f5233dc5fa8c87088e3b8c76b922699ef427c76f8cf727154b7e9c58bf51d8a34ec69c8edf25be2fd469d8d391dbe3704a1991ed0e5a2b5caa28873087241d48079249202e279c438838f09ea17aca3892852046219ca45956b24224ac477e90a8a3db50cc6708bf51d8a332c80d948b2612325466894231fbe40fc8538c81246633246818cf92082142c29991ed154a3e449088ec121514b7e7d48fc9190e4b7c68b872d15ae5514439843920ea403c924901713ce21c427a85eb2ab251c4ab59023242242a477e92b5214e375c668942321164f4c8008f9d2081530e56b85eb28e144ee631902d1c3a43bca458cd128464f4c81f90410a1644ea67bcfc91ac23ea44b68cf71e7243a267bcbf5190e3d4476290ab18c640b470e901b21de3254668942321164f4c80090410c5e44ec37e90812907520c811509fa7162fd469d8d391b7a4f244399249213e4bcc64390d2a13f4f247de800f056a50726decbf52156318c8168edf1996387481a901b295a43bc697948b261232546668ccf19a2508c6de909f1d8a3b9c75c923920923bfc67b919b215248cc4418c8729864bca84fce7b193a4bcc64390d29b7b508c6979082993b3fb49fe8c531ce539566818973111239526dacc811b693226a418c891cf5345e5fa8c87199652b42f58c9519a2508c845956d1a2e400296fcbf51f52321c7e492df193a111c7718ed7244d32767e48fa921563ce45fa8c871d8a318c8168cd12846522c84590011bfe305464e93cb1ec21de46e58dbd21de4f4c82052dfa156318c8168e1d203643bc9848c951fbe39ec96f90a69c2f08fc67d52b1a5e621c479d8ce119de48448548d71256233246848e172082)) (q (ReplayFast.packedGroup 6 0x4102763d2df1b823bdc7638c631dd23bc480d94ad281245749848ca1192a33346678cd1284642a491c8eb918d639ec637956d20924bcc97e82791fd931bea118dc125be502477b8ec718c63ba47788ccf247231bc9de9041192a406c9848eb91cf631ac670948b207e4f5465090a9199a427c8538cc91a1644248248fa925e63e1497e85331aca09e43388fb523e5382e01081db1c1537ee4da8dfb10e6403c1c793f71a0247cc6ee924e9fbf4b7c6669108a05b4b7c666910898c74b7c8558c63205a37046708fdf1f52515c8118e1d26523c3c96f8fa928ae408c7e48ef719de3e0c6d58f3121de38544028fa3213a54e47c2944725be515c81188050ba63cc477b8ce115264ef4541914f1ec2253c03394591c1633ec9c78f23235652847b98eef2391511ea2394c91b8e2c0483f8e0d10e6356c9dd92471ace4282a9cd023100a174c70a8f311e1e4b7ca9c8fbd1f8a528483f932327423bbc05190b71ef629b48e450ef9f5244148698fa8a6534ca487790291bae40648ff94832846522c27a956326121cb4644903f088e41841bc920d1b95387696f8dc11fbe3ea4a2b90231f9242ac631902d1c3a406ca56940922ba43bc62b8447192a347c69394231ef62a4c9ea90411d2e40340c290a72ae63fe285bd023216e41c41c790a329553f7e6e08ce12156318c8168fdf1996322c82e8f0925be515c8118f311b563c3c7c18e151ada3444a6494471b8e41fc9ac8872991733bc96f8f8325e6322c7c290b31a3e349ca11908b1f1a40346a590411526340c8b98fcd1112408c7d1909ca167322c8598f8525be514c68f8d2728463e3480692fd208220c45498d032301332e66590ef2052375c66894232916558c81f8c81190e434a640d1ff13f2558c76384f519024bcc8ff92df1d623c646db8d8d204532068538c81246633e46e58ad72a8a17ac21c93e7293603246da4fdf9b8233848558c63205a387480d94ad28124574877948b192a33446658d1f1a4e508c81f8fdf190e36527efd2df1fbe3e148068f1b20813f7e27a81c325e64c247ef92df25a63b1c64092331992340c67c90412ae614cc73d8f3319aa06141f68db4a5a7429c9698d612a52408c6c694caa6b34eec9ac90a0a88f20147988ce1216e511c34485431cf240fc9918df12abd34467c294572046342c54993bd1a22518c8b991811b722894a2c8f8ca0bb3c247c292df28ae408c7988dab1e1e33bc7c190ab20ba41b488292df1dee3b1c8558a93264e3b8c9ec90191a8d41b68368d2d20ea3cc469c8d3b250621cc92481c31d2134b6a298afd1a5a327c6518adb228a45e2696d4a11a5a4e9c0d980a510e6403c910931524813c2678492df19c23e7ca2b9023100a3cc4549943b213a02d425b910b1cdd3e7ea11948b1f3e40faa31cf831526518a7cfcf9f2081442e004910b23bd4e9e5e793a71bc642da784d10521a541d66d58f0f001241d4784907f1c493e8e05a8d611e6236ac78788051f463d0c5808c431bb208a2696cbcf1a5a53247988dab1e1e33bc85b8b0103be41fc439843920ea403c939901713ce0e4c6ae8d971c5245f471a8e331c7253bc959506da992352c97e944720d936e69d092fd1602077c83f8db91f2610e2859d2df1dee2fd48599023130651b443393891a12349ca11921e99173cc46708ec719de4b7c6688ccb2846522c81f8f9f2082340c9198c8b28924c4c72a9022a893508c670948b207e3e7c8208f3128923c5c96f945327da3aac6b890229c17382c6dc4e55a5e62a4c72a909d105e4ebc7375313a5e63cc46d58f0f100a174c7de907f262638948584d71a5be260c9798d031ae239546fb90a9213a54fca558d4b1f6227cc13c929a9d572f3c7988dab1e1e33bc5498d031bee52ac0048863187641d4755907f1c4a4e846ac899d22d537de5368df6a8934b7c77b8ce117ea512483a92bf2506408c9e3942329164f126dad0231b6a4272791cf311e453ef66b08dab10e641d48078fbd248200240079333283e45649108b051ecd520e5fa8fc91f523ac478c94831b6d35766ae918d248e389c6b18aad230d3e7e79882f71f3e4c849859318a6432c04990553f97160fc4a9f8e4d23814c66798887310c64c627c6c60709ca3e32859c72d1a7634e494188730872492480b81c309ea42cc87552d3a5e64b4c7d08f88a5bf4b7c9498f851dbe3b94666933e9dbf4a4c96f8edf199640a46eb8cd128464e2c9e59563208232f476a8dc0997b32f46438e4ea5274b7c65e90ab18c640b476f8ccb252647fc8778ee5192a326c6668ccf19a2347c6939423211633949c59049267e4cf480c8d4b259a3704ab68c87190a4414891932526aa408c7bd8cf30b3a16e407e923920823e1c4f092a700aa557475d8fc91c3242a46fd8c5b1e925062966cccf1dca3ea49798dc1259a52848399423291634bc81f8ee5199a422c8248d4b0b721cf496d81491fb642a477f8ca11b9e448a966ccbd259a553467991231d7248e2839d32520454a4e5fa9293190e434a949d2df25263b945fa90ab1996325464d8ccd199e347c6939049267e4cf48398f870e2627849538dc91a3e349c94992df1dca333499f904917ea41cc7c382c925e6422c6a59423208226d49c5948b1a5e32547d48c5127aa40647ae8f551e7639cc6c590011dc253ca800d001207e316c64b85330a16) (q (ReplayFast.packedGroup 3 0xe3c80795051ffa5284402902328ae36347d49123199a333c672938118b64062884cc6325be33348844ee99d8e370467092df18c63ba48168f85024a15d401081db1c164bf467d9041207e37548f2502da05a318a778cec71b82338496f8c631dd23bc47ef8f850aea00840ed8e0b25fa33ec81f8dd523ca514c9798dfb1e6e52843808ccd2a494bce979910521a5479629991e50a6627e45fa8d391dee33bc6808dfb1c8e1b0c13993211ffa3fa48118f1f1aa6260c43391351d824a2c92890a91f021e9c8c88f731f4d4796979945720462ef48f28fd523dd3f7e7ef8c629de3318c96f8ef11fbe318a778c1251c16) (ReplayFast.packedGroup 1 0x338496f8eed243a0dec6e04ce19b82338496f8c632212382c01081db19f640fc09290411d8e3754778857525fa24ac7c28ee921562c0429991ef2902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180011000000000000040000000000801000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180011000000000000040000000000801000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  exact peel_all [8,34,48,59,102,156,160,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b51,b78,b80,b87,b88]) rfl
