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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 812149115899473287231209766920)) (leaf 136905372803273)) (.fork (.fork (leaf 57056031) (leaf 4292993)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 52828443) (leaf 2698708711537573147103288501221146424141955106)) (leaf 67627146567723)) (.fork (.fork (leaf 4571549) (leaf 70922862534689)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 48933972287513)) (leaf 135805189939383)) (.fork (.fork (leaf 469013799703) (leaf 56302275)) (leaf 56351433))) (.fork (.fork (.fork (leaf 57285435) (leaf 66526963769429)) (leaf 461765157637)) (.fork (leaf 4227417) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4505987)) (leaf 114912858284177)) (.fork (.fork (leaf 123709622493337) (leaf 4407755)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4325665) (leaf 1109252612881106658073752371264)) (leaf 45631544647683)) (.fork (.fork (leaf 99509359501333) (leaf 47832447000599)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4407683)) (leaf 54430456635395)) (.fork (.fork (leaf 136905641205941) (leaf 47380054034)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4440523) (leaf 67626072694811)) (leaf 42336097181701)) (.fork (leaf 59928820162629) (leaf 102814874558491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 54628696190)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4587973) (leaf 4342041)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 54139323) (leaf 43891023967)) (leaf 4407783)) (.fork (.fork (leaf 4489725) (leaf 106115288703129)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4571565)) (leaf 4505993)) (.fork (.fork (leaf 113811198697607) (leaf 643)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 76424849481731)) (leaf 4210959)) (.fork (leaf 70927023611969) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 688339999733882083300511727622)) (leaf 434515632827)) (.fork (.fork (leaf 72022507954179) (leaf 4243781)) (leaf 55433817))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 124807791796355)) (leaf 629)) (.fork (leaf 58384693) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1158785629216065251710269030484)) (leaf 40669405231)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 713101823203226734181224775704)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 114912724066501)) (leaf 91819355463811)) (.fork (leaf 55530505150469) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1242968575345848894931856703606)) (leaf 100615985488007)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4538831)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 131403384971407)) (leaf 136905775440087)) (.fork (.fork (leaf 138001260109979) (leaf 11545744547843)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 138001528610971)) (leaf 136905372803303)) (.fork (.fork (leaf 4473321) (leaf 124806046703747)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 1188499817268455153417153937504) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 132506252353681)) (leaf 4309317)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 55040553)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4424173) (leaf 4473337)) (leaf 58384685)) (.fork (.fork (leaf 4522431) (leaf 841863304062557166928214392852)) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 54712833)) (leaf 98)) (.fork (.fork (leaf 464852542219) (leaf 141304224768237)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 46574649350)) (leaf 841863303177095435342177665044)) (.fork (leaf 64327403610181) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4538829)) (leaf 4391241)) (.fork (.fork (leaf 140202833862871) (leaf 30239724216359)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 39058595863)) (leaf 53332555767885)) (.fork (.fork (leaf 53332690018337) (leaf 103916265447477)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 43433863553039)) (leaf 68725718556749)) (.fork (.fork (leaf 132506789404841) (leaf 1168690358751333829216279134296)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1084509830141125496230477217846)) (leaf 861672762837928402911926845468)) (.fork (leaf 112711552868493) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 123709890863261)) (leaf 68726792233005)) (.fork (.fork (leaf 42334217707533) (leaf 57219891)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 42145980485) (leaf 52642485)) (leaf 141303419347153)) (.fork (leaf 110511187435657) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1025081454921766890906921844766)) (leaf 57088803)) (.fork (.fork (leaf 99516339658901) (leaf 89619258433539)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 55220799) (leaf 53221707)) (leaf 53332287332425)) (.fork (leaf 121506572230797) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 5014111)) (leaf 473846227747)) (.fork (.fork (leaf 85216110829595) (leaf 461630923525)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 4489629) (leaf 53331750363153)) (leaf 45501833335)) (.fork (.fork (leaf 66526426865689) (leaf 732911281978543932467369508872)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 85218258280459)) (leaf 105015105904807)) (.fork (.fork (leaf 123709622509781) (leaf 443777786579)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4325761) (leaf 85216110796819)) (leaf 445254361817)) (.fork (leaf 4260169) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 47782756376)) (leaf 4227373)) (.fork (.fork (leaf 130307497500845) (leaf 64328745918563)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 990405230067978467210733617168)) (leaf 4588001)) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4407779)) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 56695539)) (leaf 137997233119347)) (.fork (.fork (leaf 99509896388629) (leaf 137997098901595)) (leaf 58384727))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4211019)) (leaf 137996964552795)) (.fork (leaf 48856629288) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4473271)) (leaf 80823433846787)) (.fork (.fork (leaf 55614063) (leaf 44535522664463)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4506029) (leaf 30239321546759)) (leaf 114912455172233)) (.fork (.fork (leaf 66527500738601) (leaf 30239724199943)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 118210990497927)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4342103) (leaf 4440525)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 66528037642341)) (leaf 4456927)) (.fork (leaf 458543538941) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 128108474425541)) (leaf 66526426767385)) (.fork (.fork (leaf 51407077454) (leaf 121510330736797)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 134702859460661)) (leaf 53330676293649)) (.fork (leaf 52212482138) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 92919001391241)) (leaf 35736342749201)) (.fork (.fork (leaf 95115071037453) (leaf 57432909)) (leaf 4456919))) (.fork (.fork (.fork (leaf 49796268086) (leaf 42334217674757)) (leaf 4424093)) (.fork (leaf 101716973494325) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 96210421866511)) (leaf 123710025162959)) (.fork (.fork (leaf 4588021) (leaf 58219437)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 460020114175) (leaf 16084238292916330507)) (leaf 4440573)) (.fork (.fork (leaf 136905775308983) (leaf 16079760531812474907)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1143923699357457876775989264462)) (leaf 4456887)) (.fork (.fork (leaf 106115691372719) (leaf 693292363247137775041065943048)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1143928535577249675704961974350)) (leaf 96214716899343)) (.fork (leaf 100617059360903) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 226)) (leaf 4522421)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 58384737)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4563499) (leaf 841863304062557166928214507588)) (leaf 51944013910)) (.fork (leaf 114908697059465) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 141303956283609)) (leaf 44535388905541)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 455321920243)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 58384741) (leaf 72019286745091)) (leaf 4571537)) (.fork (leaf 130) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4440499)) (leaf 4309265)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 577)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4506059)) (leaf 16480616639220310139)) (.fork (.fork (leaf 439213826761) (leaf 109410601984131)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 140202699579599)) (leaf 132507192058031)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 4211055)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 970595771292620742025836265480)) (leaf 56892171)) (.fork (leaf 99517816021045) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4538781)) (leaf 5014110)) (.fork (.fork (leaf 53205321) (leaf 86322064891931)) (leaf 4260225))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4440477)) (leaf 141304224555201)) (.fork (leaf 68727597867061) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4227401)) (leaf 4588031)) (.fork (.fork (leaf 139103322218653) (leaf 56515293)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 822053844696854088489839919116)) (leaf 67627280851043)) (.fork (leaf 1163737994057491022556762914902) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 56335047)) (leaf 665)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 16084304263614980227)) (leaf 671))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 123709085573325)) (leaf 56171187)) (.fork (.fork (leaf 4374789) (leaf 4407695)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 136905775325399)) (leaf 58186665)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4366867)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 4407727) (leaf 1163730740281207899548793618518)) (leaf 1188499817268446144018875940960)) (.fork (leaf 123709622509721) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1134023806189564056888371396682)) (leaf 72019286728707)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 56875785)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4506097) (leaf 55531042054213)) (leaf 46843117578)) (.fork (.fork (leaf 4432411) (leaf 4276581)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 16476112489837125755)) (leaf 54876693)) (.fork (.fork (leaf 4473267) (leaf 54843921)) (leaf 4276563))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 119311307448473)) (leaf 990414901474535384244131266576)) (.fork (leaf 30238247673863) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4456855)) (leaf 57449295)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 15971647750865510403)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 95118293082253)) (leaf 639)) (.fork (.fork (leaf 135804653084887) (leaf 4587999)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 96210421899279)) (leaf 29140078370853)) (.fork (.fork (leaf 100617059377319) (leaf 4456841)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1257824460501553204927940493436)) (leaf 653)) (.fork (leaf 16079734143533146123) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 50467438656)) (leaf 468879565591)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4440501)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4489723) (leaf 85222151577731)) (leaf 110512261111943)) (.fork (leaf 4588027) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 42280214599)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 44) (leaf 4292941)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4571585) (leaf 4555237)) (leaf 911196409186092209084383756336)) (.fork (leaf 4506001) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 476665144109)) (leaf 635)) (.fork (.fork (leaf 35738356211743) (leaf 1242968575382764907675556167798)) (leaf 4440493))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 70927023743041)) (leaf 107211175518211)) (.fork (.fork (leaf 443643552467) (leaf 1262776220732490710621275799678)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 96216999387271)) (leaf 457066963705)) (.fork (.fork (leaf 461496689413) (leaf 4268551)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 54352341) (leaf 443375084243)) (leaf 4399639)) (.fork (leaf 62127843385361) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4211027)) (leaf 55401045)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1247920940039705221737177874552)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 58384753)) (leaf 4522491)) (.fork (leaf 4325697) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 132506252353741)) (leaf 4440531)) (.fork (.fork (leaf 64328477483107) (leaf 135805726941411)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4424185) (leaf 4227369)) (leaf 4596271)) (.fork (leaf 4424105) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 139104933028021)) (leaf 86322065793051)) (.fork (.fork (leaf 4227361) (leaf 827006209981051255601953849414)) (leaf 4456945))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4473305)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 31339638497305) (leaf 585)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 42951385169)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 457201197817) (leaf 18144022454287)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4407775) (leaf 66524279136309)) (leaf 4596271)) (.fork (leaf 4211023) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 432904823479)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 623) (leaf 141304358904033)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 130306960629963)) (leaf 469282267927)) (.fork (leaf 713101823203226734181224742928) (leaf 57730333745223)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 141303956250849)) (leaf 105015105675311)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 132507057823917)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 40132468775) (leaf 130306155323469)) (leaf 70926889394241)) (.fork (leaf 105015105871919) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4456911)) (leaf 69827243729007)) (.fork (.fork (leaf 56122029) (leaf 2163392811492445440261135065858036871672676356)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4276485) (leaf 127004935774343)) (leaf 443509318355)) (.fork (.fork (leaf 85218258542619) (leaf 127005338427527)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1208304440340565946931072008296)) (leaf 62129453998121)) (.fork (.fork (leaf 16516610251866202171) (leaf 53331750412305)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 136904835670185)) (leaf 931005867666333555936184696888)) (.fork (leaf 56482521) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 133606166782051)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 56548065) (leaf 133606435217507)) (leaf 54680061))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1148880900271092483464258715728)) (leaf 114912724066449)) (.fork (.fork (leaf 464449839883) (leaf 4506065)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4292929)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 58384705)) (leaf 4325717))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 87421577420827)) (leaf 1049843277800734667185996464168)) (.fork (leaf 133605897822307) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1183547452611514839356069363806)) (leaf 69826572574767)) (.fork (.fork (leaf 42682916941) (leaf 649)) (leaf 53582199))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57809787)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4473333)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53689057392)) (leaf 57645927)) (.fork (.fork (leaf 96214716899367) (leaf 57629541)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 55941783) (leaf 118209782145159)) (leaf 53942691)) (.fork (leaf 655) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 134702322327605)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 4473317) (leaf 53025075)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 51809779796) (leaf 40266702889)) (leaf 67627683438675)) (.fork (leaf 135801968418967) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 713101823203226734181090525200)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 117111747322053) (leaf 99517815234611)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 4506083) (leaf 767577834835439091427274276902)) (leaf 4227333)) (.fork (leaf 138003407855771) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1124119076801887445271303995462)) (leaf 437603017411)) (.fork (.fork (leaf 96210421899303) (leaf 140204578889967)) (leaf 48932092911641))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 55974555)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 58022805) (leaf 458677773053)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 136905775440055)) (leaf 645)) (.fork (.fork (leaf 42686259806) (leaf 119311441272983)) (leaf 4522391))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204444672215)) (leaf 85214231765019)) (.fork (leaf 96218744217647) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 140204578791547)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 136905775554777) (leaf 138005018534011)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4260137) (leaf 119311441764563)) (leaf 87421443301511)) (.fork (leaf 123709085556881) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 72019286777859)) (leaf 98416693764227)) (.fork (.fork (leaf 137997233119323) (leaf 110512261243017)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4571561) (leaf 4358445)) (leaf 4358453)) (.fork (leaf 140204713140347) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 99513654517813)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 57465681) (leaf 4563499)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 140203773255855)) (leaf 4440557)) (.fork (.fork (leaf 4588017) (leaf 112705378295877)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4555249)) (leaf 46732801122309)) (.fork (.fork (leaf 55528894341157) (leaf 464584073995)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 1138976170440675999679115264076)) (leaf 1109271653573455062324326301760)) (.fork (leaf 101716972740661) (leaf 16512158879041937563))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4342021)) (leaf 4407759)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1208304440598833875863278780520)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4243717)) (leaf 138004616012003)) (.fork (leaf 57416523) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4522393)) (leaf 70926620958785)) (.fork (.fork (leaf 53330676293663) (leaf 124801751212099)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4407791) (leaf 21442020302851)) (leaf 119309428007063)) (.fork (leaf 4358505) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1010224359954776731096469012504)) (leaf 101716973658265)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 128107668906181)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1188499817268455151218130681952)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 57105189) (leaf 1188490447982663666200514658400)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 141304358969585)) (leaf 99517413531813)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 106115557138605)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4522495)) (leaf 140200686117039)) (.fork (leaf 141303956250817) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 17044242358287)) (leaf 58384647)) (.fork (.fork (leaf 107211712913411) (leaf 70926084202601)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 881482221023039860632889884708)) (leaf 4407743)) (.fork (.fork (leaf 136904298930329) (leaf 4489665)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 906244044492249402425136169006)) (leaf 129208120270947)) (.fork (.fork (leaf 57662313) (leaf 125909316690019)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 1267728283084220674327277469824)) (leaf 129207851311203)) (.fork (leaf 56908557) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 132506789404873)) (leaf 4538783)) (.fork (.fork (leaf 53017886822) (leaf 1124114240803434059977488121926)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 67623924949019)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 96214716899371) (leaf 657)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4465183)) (leaf 53778831)) (.fork (.fork (leaf 44535388905489) (leaf 66524279119897)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4489645)) (leaf 101717107974313)) (.fork (leaf 70926621089897) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 124808731320451)) (leaf 132507192074449)) (.fork (.fork (leaf 130303739125805) (leaf 117110136348821)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 58384681) (leaf 4588003)) (leaf 4210999)) (.fork (leaf 130303739076653) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 135805324288227)) (leaf 139103322218701)) (.fork (.fork (leaf 58384725) (leaf 66528305913909)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 43435608825863)) (leaf 18144022437905)) (.fork (leaf 4473315) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 125906229502117)) (leaf 455456154355)) (.fork (.fork (leaf 44964896879) (leaf 53331750395921)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 48934106603545)) (leaf 58006419)) (.fork (.fork (leaf 45636067449) (leaf 105015105872015)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 679)) (leaf 4407703)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 58039191)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 35738356146207)) (leaf 58383297)) (.fork (leaf 132505178595533) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 137997233119339)) (leaf 4424165)) (.fork (.fork (leaf 7194383321030331514884) (leaf 137996964618331)) (leaf 4301323))) (.fork (.fork (.fork (leaf 56679153) (leaf 1049828770395719859609753681960)) (leaf 72022507970563)) (.fork (.fork (leaf 4243811) (leaf 4473257)) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4309289)) (leaf 140204578857083)) (.fork (.fork (leaf 99515801968661) (leaf 1158785629363652716749034913876)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4342099) (leaf 4538849)) (leaf 139105067163771)) (.fork (leaf 4497955) (leaf 136905775554793))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 827006209981051255601953849358)) (leaf 132507057627309)) (.fork (.fork (leaf 53565813) (leaf 131405666967751)) (leaf 4227445))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 762606125262424593148619816980)) (leaf 136904298930377)) (.fork (.fork (leaf 641) (leaf 4243805)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1084492905179650891422031331382)) (leaf 99509627953173)) (.fork (.fork (leaf 4473239) (leaf 4465183)) (leaf 56859399))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 5218508)) (leaf 99513654485013)) (.fork (leaf 53959077) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4407687)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4571573) (leaf 53332287234073)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35736342749209)) (leaf 122608365592731)) (.fork (leaf 437334549187) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 648721082183211673325238550535)) (leaf 4309253)) (.fork (.fork (leaf 14844279480323) (leaf 1129071441495734758279226654792)) (leaf 681))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53328528744465)) (leaf 4210991)) (.fork (leaf 57039645) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 54319569)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136905372803241) (leaf 673482905652448238364382052364)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4456951)) (leaf 87420906365063)) (.fork (.fork (leaf 141304358969569) (leaf 123709085573321)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 62129722662957)) (leaf 141304358985975)) (.fork (.fork (leaf 4227437) (leaf 4260135)) (leaf 4506063))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 67627415068771)) (leaf 114912858317001)) (.fork (leaf 138004481728715) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 54430590853123)) (leaf 134705007239381)) (.fork (.fork (leaf 120407060602907) (leaf 46734412161093)) (leaf 4522465))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 451026428647)) (leaf 4276521)) (.fork (.fork (leaf 4506093) (leaf 4456849)) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4211043)) (leaf 48934106603603)) (.fork (.fork (leaf 4530727) (leaf 836910939368709853920291733522)) (leaf 172))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1218209169838954549289179250796)) (leaf 4456953)) (.fork (leaf 46734143692805) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43354087511)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 17043571204103) (leaf 4571575)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1238016210762704572061983604852)) (leaf 439079592649)) (.fork (.fork (leaf 53823291506) (leaf 926053502972490749277473914966)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 66527500738633)) (leaf 138005018599603)) (.fork (.fork (leaf 141304358985951) (leaf 138005287166179)) (leaf 4538755))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 53286355050)) (leaf 111610833232003)) (.fork (leaf 136901614297269) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 116008879808643)) (leaf 141304358772929)) (.fork (.fork (leaf 47834058006599) (leaf 4505991)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4325757) (leaf 53332690001999)) (leaf 130306960629957)) (.fork (leaf 95117218521101) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 53385567)) (leaf 121509793849421)) (.fork (.fork (leaf 4522451) (leaf 141303419248833)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 625)) (leaf 467402990357)) (.fork (leaf 4276533) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4260121)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 4424109) (leaf 105015105904783)) (leaf 4473301))) (.fork (.fork (.fork (leaf 673) (leaf 132506789388489)) (leaf 4587989)) (.fork (.fork (leaf 124805644050563) (leaf 136904835899561)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 62127843434569)) (leaf 70925010313305)) (.fork (.fork (leaf 124802288099427) (leaf 66528037642313)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 62127843434573)) (leaf 70927023743073)) (.fork (leaf 58399683) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4243797)) (leaf 615)) (.fork (.fork (leaf 123709085573265) (leaf 72018481422339)) (leaf 4268551))) (.fork (.fork (.fork (leaf 54696447) (leaf 139105067032699)) (leaf 47833655336967)) (.fork (leaf 4358441) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 58384687)) (leaf 134705812644067)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 633)) (leaf 4424117))) (.fork (.fork (.fork (leaf 122) (leaf 4440571)) (leaf 599)) (.fork (leaf 4555177) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 38521659407)) (leaf 80814775779332)) (.fork (.fork (leaf 4424177) (leaf 141303956119769)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70926084202577)) (leaf 4292939)) (.fork (.fork (leaf 52232104501263) (leaf 62129722695761)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1138976170883411369896697168012)) (leaf 464718308107)) (.fork (.fork (leaf 53795217) (leaf 140203907735783)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 438945358537)) (leaf 30238650343447)) (.fork (leaf 583) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 467671458581)) (leaf 54303183)) (.fork (.fork (leaf 4358513) (leaf 812149115899509319876720754696)) (leaf 4243821))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 57072417)) (leaf 4358509)) (.fork (leaf 1228113899115946189564484649072) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 138004750229731)) (leaf 123710025179351)) (.fork (.fork (leaf 53008689) (leaf 4260113)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 469148033815)) (leaf 132506789159081)) (.fork (leaf 70926889525345) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 124801751228515)) (leaf 35738356211759)) (.fork (.fork (leaf 70926889525313) (leaf 4424089)) (leaf 54122937))) (.fork (.fork (.fork (leaf 4506095) (leaf 931005867666333557035696324664)) (leaf 44532435656719)) (.fork (.fork (leaf 131403384741935) (leaf 54499815)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 70926084087873)) (leaf 4301323)) (.fork (.fork (leaf 141304224751841) (leaf 46173003905)) (leaf 5218911))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 70926621089889)) (leaf 985462536780692576485103419406)) (.fork (leaf 76425118900227) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 59930430972003)) (leaf 138004481663099)) (.fork (.fork (leaf 16480603444543774819) (leaf 1109271653573455062323789299776)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 470893077275) (leaf 133605898084451)) (leaf 4260161)) (.fork (.fork (leaf 4456905) (leaf 55531042086981)) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4489709)) (leaf 132505178546321)) (.fork (.fork (leaf 575) (leaf 132506252353737)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 107212249784323)) (leaf 55056939)) (.fork (leaf 4424129) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55810695)) (leaf 123709622493385)) (.fork (.fork (leaf 135805190037703) (leaf 136904835915945)) (leaf 5218380))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 441898509007)) (leaf 35737953542169)) (.fork (.fork (leaf 127007083520135) (leaf 53975463)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 693292364427837482149534138376)) (leaf 4506061)) (.fork (.fork (leaf 58203051) (leaf 53762445)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4522453)) (leaf 67624193450011)) (.fork (leaf 132506789388457) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 48933972287557)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4292909) (leaf 5021876)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4374829) (leaf 55237185)) (leaf 436126442177)) (.fork (leaf 1158785629363652716749034520660) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4440541)) (leaf 52822711)) (.fork (.fork (leaf 140204578660475) (leaf 1228113899115955198962762645616)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4391269) (leaf 454113813233)) (leaf 112707257376845)) (.fork (leaf 55204413) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 96218744414351)) (leaf 35737953558581)) (.fork (.fork (leaf 44535523156041) (leaf 127005338443943)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 891386950410734484999266664520)) (leaf 4555181)) (.fork (.fork (leaf 44535523123217) (leaf 70926889590881)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 54155709)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4555261)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4587983) (leaf 727958917284696616160911966214)) (leaf 105015105904687)) (.fork (leaf 4473335) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 58384719)) (leaf 24740152582149)) (.fork (.fork (leaf 54663675) (leaf 1049843277800703140339202981928)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4227393) (leaf 26)) (leaf 1158785629363639204299945443412)) (.fork (leaf 129207986053219) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 137997233135739)) (leaf 124808194449539)) (.fork (.fork (leaf 127008828317795) (leaf 118207768879239)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123709085556937)) (leaf 4555235)) (.fork (leaf 58384761) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 472235418401)) (leaf 56531679)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 139104664461493)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 78624276406403)) (leaf 136904835801289)) (.fork (.fork (leaf 128106594902153) (leaf 138003542139035)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 66524816023605)) (leaf 4587977)) (.fork (.fork (leaf 647) (leaf 4506057)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 53926305) (leaf 140202833862863)) (leaf 131407143362735)) (.fork (leaf 473577759523) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 911196409186092210184164016176)) (leaf 139100905971885)) (.fork (.fork (leaf 92918464454791) (leaf 4473303)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 911196409186092210183895384112)) (leaf 4456879)) (.fork (leaf 121509793800269) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 136904298930391)) (leaf 66526426865737)) (.fork (.fork (leaf 53332689936415) (leaf 87421711769627)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4325685) (leaf 67627817787491)) (leaf 85218258313243)) (.fork (leaf 4432411) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62127843418185)) (leaf 52883652708)) (.fork (.fork (leaf 136901614280873) (leaf 445120127705)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 478275953455)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 15940171481205268579) (leaf 7129)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 460154348287)) (leaf 54494462076)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 140204310323383)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4456857) (leaf 56154801)) (leaf 62128917192777)) (.fork (leaf 53331750035473) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54893079)) (leaf 4210967)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 990414902064898750246649167888)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 137996964552763)) (leaf 141303956283625)) (.fork (.fork (leaf 29138736029701) (leaf 140204577906811)) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 127008962797667)) (leaf 58384717)) (.fork (.fork (leaf 140203907735727) (leaf 130304812884013)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 14844950634499)) (leaf 250)) (.fork (leaf 55073325) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(limitC h true)⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 29140078338053)) (leaf 16516663028425121947)) (.fork (.fork (leaf 31339772813353) (leaf 85221748859011)) (leaf 4260129))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 99517816152117)) (leaf 4530727)) (.fork (.fork (leaf 55761537) (leaf 473711993635)) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1005271996146404661023355322390)) (leaf 4407731)) (.fork (.fork (leaf 4276505) (leaf 99509896421429)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 43431850270727)) (leaf 134705544077493)) (.fork (leaf 67623924883483) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4972590)) (leaf 102814739554331)) (.fork (.fork (leaf 453979579121) (leaf 112707257475149)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4588005) (leaf 109411541508227)) (leaf 822024830477183337389646970892)) (.fork (leaf 631) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 67627683438643)) (leaf 4522397)) (.fork (.fork (leaf 50601672770) (leaf 119311441666201)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4538769) (leaf 92919001325703)) (leaf 96218475782191)) (.fork (leaf 1223161534459014884902752075886) (leaf 130306960662733))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 66527500509225)) (leaf 68727329169461)) (.fork (.fork (leaf 4440533) (leaf 96211495673871)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 101717107974297)) (leaf 62129454227497)) (.fork (.fork (leaf 4235779) (leaf 4342031)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 475188568873)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 70927023349823) (leaf 43433863536647)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 57990033)) (leaf 55958169)) (.fork (leaf 140204578824383) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4473299)) (leaf 139103053652125)) (.fork (.fork (leaf 58384665) (leaf 48934106112023)) (leaf 4506085))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 688339999733990172990103502854)) (leaf 663578176264681548157429039108)) (.fork (leaf 137997098901619) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4555259)) (leaf 55253571)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 437468783299)) (leaf 53002939))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4342039)) (leaf 123709890928845)) (.fork (leaf 4555201) (leaf 4342085))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1168690358751333830316596068440)) (leaf 54532587)) (.fork (.fork (leaf 67626206978075) (leaf 34636696870927)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 53598585) (leaf 466060649233)) (leaf 464315605771)) (.fork (.fork (leaf 57613155) (leaf 56924943)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 123709622395033)) (leaf 4391267)) (.fork (.fork (leaf 4587981) (leaf 4309347)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4571523) (leaf 4489713)) (leaf 64328209031237)) (.fork (leaf 83022322917507) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 131404458745903)) (leaf 53331750395977)) (.fork (.fork (leaf 105014032031895) (leaf 1010224360840251973481320742936)) (leaf 4506089))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 131403384938543)) (leaf 4473241)) (.fork (leaf 4506031) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 673482904471784551806394269704)) (leaf 85216110796811)) (.fork (.fork (leaf 112707257344069) (leaf 1105924)) (leaf 4522493))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 141304224686305)) (leaf 56138415)) (.fork (leaf 48933703852101) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x342c5878c0f180e0a9c0ce87691a2535365cb8d4d1726315c62d8d4b0d71353662c8ac09a97350c3c28279154e18b456f4d49806234fa6a3c66f0c6e12b45e8803508120b0c1958147194a15d41114d4594721a9c16c4d4394da350c5aa8b5713a2151404684e69a8734244b8810110ea02344e88b5d0a8935066858b0f054e06743b48d189a7f315c35c4d398e1e08cc69ec8eb04f229b469d8d3d16ae2d7469c4d3d9a7a0bec3f688eb06e609e4560808d1852151269ec10109ce25c46848b5513a23084611854515821b7c1b987ec9a772d645af8d3995fe34244e88d3790ea25c269ac31d081212b2699c57510f534c612a88649a5f2d6c5b087c7039134b61958ced06d134ae4bd866f13f621ec6914d2996b62d8457f8d0913a201944b888751a4f11842a24d25830213c437185751a47103c64c82229a43299c68e4d1f8dba347640484789a37346c5c78c591581346e62b86b89a33337c6728d17891e30044104d159806302c689c48f19ba2082688cd111956337c4d58c05091d34461958bd5180626ac670848e9a1f2a4c686ca191a172c3c1cd4d098ebe191a683c76d0b9d34161cf85ce9a07068c2e74d01943a173a67fc6950b9d33f615585ce99f7122c2e74cf98c32173a67bc03b0b9d33d656885ce99e71cd42e74cf184ca173a677c5cf088e076a676c5cf14ba076a675c5cf0d9e076a674c5cf05ce076a673c5cf10ba076a672c5cf09a6076a671c5cf12b6076a670c5cf0ba6076a66fc5cf03c2076a66ec5cf07ba076a66dc5cf0956216266cc5cf019a216266bc5cf1556216266ac5cf0e222162669c6410d95334612486ca999f10cc3654ccd80b61b2a665caf50d95332642c87530b9d331e42c838b0b9d331642c88fb0b9d330e42c857d0b9d33061138858997f010c42c4cbd95aa216265dc8e310b132e64348858996f136c42c4cb58f3a2162659c859079a1342658c859128e1342657c8590b861342656c859039a1342655c859149a1342654c8590d7a1342653c85905ae1342652c859109a1342651c85909861342650c85901c2134264fc8591586134264ec8590e56134264dc85906ae134264cc859119e134264bc5cf03f203c264ac5cf07da03c2649c5cf002a03c2648c5cf166e03c2647c85910c60f62646c85909ae0f62645c85901e60f62644c85912c20f62643ca830d95321607883110b9d320e07888910b9d320620586ca98ff1b2c01c82e498fb1b2c56782e498f71b2c1b182e498f31b2c13182e498ef1b2c3eb82e498eb1b2c03a82e498e70f64058885898e30f64548885898df0f6437d885898db0f6418d885898d715cc0784c6984fe03c2633c3f101e1319600c80f098c703c44e6895698c303c4321895698bf03c4125895698bb03c43e0895698b703c421a895698b303c402e895698af03c457b895698ab03c443583d898a703c426e83d898a303c407b83d8989f03c44b283d8989b1e0c3654c4b87621b2a624c9250d95311e1ec85ab01e131161ec8a2f01e1310e07f83d8988325bc1ec4c3f8bc20f6261ec01707b130ee59c83d898731e441ec4c37877e0f6261ac93707b130ce1ec814f000130c61ec89c7000130be1ec863b000130b61ec8243000130ae1ec87b7000130a61ec84290001309e1ec8057000130961ec8af10001308e1ec874d000130861ec83870001307e20681da983b076c5a785ce9837076c3d185ce9833076c4a785ce982f076c2e485ce982b076c0e885ce9827076c52985ce9823076c36185ce981f076c16e85ce981b076c42985ce9817076c26485ce9813076c07585ce980f076c56485ce980b076c39785ce9807076c1af85ce9803076c46b85ce97ff076c47784d097fb076c2b684d097f7076c0be84d097f3076c4fb84d097ef11c41724bf5813a0b925f9c6eb05c92fc644582e497df134428081da97db134408b81da97d713444c581da97d313442fc81da97cf16fc2684be5838e13425f1ca4909a12f8635b84d097bf0b542684bdd908e13425edc4d10c8a21625ecc25109a12f5e2688afd10b12f56268875d10b12f4e268868510b12f46268829b10b12f3e268880710b12f360ed814912ad2f2e0ed89c112ad2f260ed863912ad2f1e0ed823f12ad2f1626886bb00012f0e268884b00012f0626884c100012efe4ab83af03b52ef64ab892303b52eee4ab85a703b52ee64ab81b303b52ede17280790d952ed636882e497670b9417486ca97630b9407386ca975f12941724bad947e255a5d5c6ad12ad2ea64218956974f2ad44ab4ba58e9e255a5d1c95708de03c25d0c957013603c25cfc95714f203c25cec957061a03c25cdc957111203c25ccc95709fe03c25cbc957022a03c25cac957131203c25c9c9570bee03c25c8c957041203c25c7c957004603c25c6c9570ede03c25c5c9570b3a03c25c4c9570a8200025c3c957139e00025c2c2e506d61b2a5c1c9e905c92e0613882e496ff115c1724b7d80021b644ab4b7b80020bcc4ab4b79830600025bbc9fd00012dd6338800096e71fd40004b71803600025b7cb1100012db6000851507b12dae00089a107b12da6000861307b12d9e000803707b12d96000873307b12d8e00088dd07b12d86000855307b12d7e00089d907b12d76000865507b12d6e000826107b12d66000844507b12d5e000807307b12d560008a5b07b1) (q (ReplayFast.packedGroup 6 0x1ac0ad84c50b8e259c3f18b5b193e0bbc31080c3123a263c4028af91b8a2ef45dc8d75157a390c25d85b90cc210dc4bd84df14121fcc1e7816d0f66213c6b88aad11a22cbc21f85130dfa162434880bf0b260d846c58da11d193a3e1b48ce910423904487869106c2144c44f8b2f017e2ab43d987f312f616e439084370d022824282816d0ef235c44138d8b026a368433084df079e213c468843f0b123a362e683c89d17137c3d081e89a97315c62c8c5b0d72352c5604e898b9a30e41704ba783222e9c14b4e879a722b02731ce15190e2d2c1f28ab3059618540048e629d0b30842a24e81912a09dc3478c4b1b8a0e9c3968e8103ad39467288b529d07389417689c51b7e05a2740c3db1cde073a73fce6b137d39f606283f707a939ee1ef815913a539e671a89ff0d622b9a693cdeb12a534ee5b18d271a7539de34789529ceb1cb40e74e7393663472738cc27185a350a737ca3d03dd39b66258cd309c60d7445d4e6b87a62d4a72fcc4b191a32245278e5f137939a64518aa89ccf07fc4bc8ab30f961612732c3f708f9398e4a085971901398651e83de9cbf2aa44518b4a9cbb16d42ec4e5b8e5a22ea72cc86f1a39395e451821e9cab1f2c4e98ab3147a25e41ef81ff1ba21ad2729c71f1ca30f4c0074cef96a60f4c5a14bd7954e18b269ccadf04f1346e3038d1b132a06dc69c4d1b9a36072413c8d67984a30ac6a14d2d9a5a359c42c824709a1359e6b385cf0a72076a6b3c4d10dda076a696cd2d1ace134418781da9acf173c46281da9a5b216431f84d09ac335846968e4d095a08f46b08d671c8208a4061891d131e201457c88c9148a2f5c4d58c9b194632b46778369180e391c6ab85b90e4210dc34085050ef2209c09a82ef17a63442696cd2d195633bc1958c1306d134b64d58bd5182e34b25ebc229018624744c7880515f223245228bcf17ae301460b836919c6123c3488513165e2ab42128d2b0b721c8421b86810a0a1de4413813505de393e64f8ca71a23103c11189fb0215359e6b38ce719de208460783689acf26ac6068c17104233a41b44e4d9c9a1e242898bd5181a359c18e84091a220cac3488ce51a6539364d58cab19c2339c7268e41104230046058e4a9c9b1e2428982a70d220c742048d109c97123c1958d0b1c930c742044d339c8220826b0c229018624744c7880515f22af42dc8d6113562f3c5eb8d25078612ec21b86810a0a1de4413813505de327c6538d329ac308a4061891d131e201457c8abd0b72328c6568d611946326c5e98d329ac30bbc09a88270ef21414340843709760f0c6b084f09c8f0a9c18e8409095a109431b8aad13562cbc6708e458a261a442474e438452030c48e898f100a2be455e85b90cde355427883c3097610dc34085050ef2209c09a82ef17a634aa720cb0f0ed1342e685819c9a1b34340594e3f924e34e269ec9bb1a7938f63af8a0c9a3b0a7468e4e3b814e2a1a71cc6f3062538de44985089c6b046c4c84e338c0a084a718c405005538be591877e9c5b0eb44904e2b8b4a06c2714ca2d0d3d389e15b882a9c4b12740634e2395421c2a710c3331169387e292813a9c3b10540244e1b95b61cf270cc36f11c9385e2b081709c2b27ac3314e1384ea1f9a708c45b0111383e07d896c9c1b176c0fa4e0b966a1e32704c3bb1261381e51c86a69c0b0b1c41d4e038b5e3482700c1bb1a4137fe51b8d209bfb1a8c6904dfb858234826fcc8351a4137de3af865c9beb1d7c3ed4df39a4211dc3654df19a4202943654c87990e34826f7c6011a4137b61078d209bd7100c6904de9804e34826f3cb211a4137963bd8d209bc70eac6904de1923e34826efc5a31a4137760d78d209bb70bd46904dd99a4221b468f4dd79a4203e468f4dd59a4225a468f4dd39a4207cc68f4dd19a420fa468f4dcf9a42004468f4dcd9a422cc468f4dcb9a421e2c68f4dc99a420ee468f4dc79a4224bc68f4dc59a42204c3654dc39a42120c3654dc194c634826dfc6d71a4136f61788d209b771d7c4dc4db98ebe18aa6dbc75f083536d63af853507b136ce3d78d1e9b63107c68f4daf809e347a6d6cae31a3d36ae3a18d1e9b530de468f4da79a3e00b41724da59a3e1e041724da39546347a6d0c70d1a3d367e19a8d1e9b3b22dc68f4d9b8a4e347a6ccc13d1a3d365e4da8d1e9b2b18a468f4d93845e347a6c8c4171a3d363e690878f1a3d363669083bd1a3d362e4998d1e9b13347c2d98d209b0f347c1648d209b0b347c41e8d209b0734842598d1e9b03347c0698d209aff347c5578d209afb347c38c8d209af7347c1a08d209af3347c5768d209aef347c15e82e49aeb347c41782e4975f2ebc68f4d739a3e0b4c6904d71897a347a6b7c7231a3d35b61a78d1e9ad71d7c1014d698e12167c2ff8805052a263c0b6891d138a125403f4d679a162c3c1538769033a30146068d129acb003c6b1c3d30afd343e6878d0b161e00d4308831d06560a9c0ce87691a29346e69c85ad124e2a9c3168adf1a3534ce2078d33044535862ba82229aab25ec6538d549abf0adc4158c8b191e26126aecd0b161e067418e8409095a18dc6ac85b911922af452283691aba33a43d98821155a1da459786910a2535761008ca91ab70a041114d599952355e4bd8d5593f6088a6a9cb5b16c22d945b387c69aa32fd40e589429a9f) (ReplayFast.packedGroup 6 0x3d9e29783e49ecb31c46378c2518b6315c3fb82830ec238142c34f639ca2254a7b0c8e91a4d3d7e2668dd314a93d7670788e91ea13d4e70a8da51ea53d6e45386d302553d6600482cb028a3d5e71a8ccf059e02645734f559c6a333c1678a7515cd3d4e4b98d9b0c913d466e189531ca23512752cea508f93d3e7a08e531a8939be1ef8e6f1a8939ce4378e729e9b381c31181909a472f3c6914ef38aa23bca7a5c9e710c93d2615386fc9e8f06ac4868a569e8b13c47828ca304453d0e64386b502aa25027a0cc891916091279fc345169232d279ece09115d3cee0ca8a889e73385464389409e6f0f4c4a84d3599ba3394673848f1a6a0caa76bcb5b16ae3b5a73dc4390fe20d5274ace9512a13c4670a8c8715d639ec7884f359c2a321c2c18099059e16f45738e9300113cce2868e3f0d713bc66b18b429c9b2f447264d479a8e3bc2784cf091802391a760c4c51d820f22798c3f701893cbe6df89c50de13cb620482a706393cae6d88b509ab7356c1004f298a261214348890f1a2d393e65689ab1962329c1008789095a18dc727832b165e088c5568f278f660a02792c805023134ae69585b89e4725ec2dc4f21976219ca72cc6271cb13c7e6628cc90ce53c766448c8b0f713c0e0368f029e13346425684250c6e2ab474d89ab1e120caa78dce2516a1355e4bd8d570fe6328c7774f19965e033a78bc5b503c93c0e6e186b10bf63c0c0284d559aaa16e278ace3710213c4e340888f04d13b1e76389aa9e232bac2c24e7b9cf61ad2787c0bf091e342c37e4f0d8fca376a785cd590b713c265978ce71e0f144c410890f090934662c982a7063a1e24204851306561214348890f1a313bc62788d410cde103c64d8c9d1de134962968c7f02852ff67128bfc9a1f343c3524e4d9c9a349275fcebf05a135066a086e29e0b39342ba4f039cfe0b82688cca11952344276dc5931db53bae775899e9c9f2f447274f01955a2cbc1954eff85de3bf631087e299b3335466c83669df70f4c30d4ef99bd61bc44a98ef791fa3bd629780029de72fa45f78bb49de30cac4d584091d8d3bbe3d989aa9ddb247424a4eeb9042243c40a4bfd97f22ff40024ee981ae3b9e0ac83da9dcb388c62a4ee389c21a1c1164ee187a61c7a76fc815155a267c4964d158b261214348890f1a293b762898edb890a1a444878d129db32ba414082229daf38743df4ecb87a629da723ce470656337c74d86371d96123a76ac83711593b4e18a87849da305b403f8581056a14143bc4ecf8b02141275bc7791d6d3b361658ab69d971a4425685130f113b263d987f29d8f12b431b4ec59be62692693cdc31a4d3b0e0ad806b0d113b060ad806b141d347e7088d1e9a432af457c4d1f88ba1fa468f814b1a413afe59f83031a830604726ce4d0586343e01a8d0f1a820c7275ec779104d3aee34085049d73355c49f80409d6f0ad403f4d0d8812343405f4eb5947a22f2759c5b50ea93ac65698dd90e6d3abe42788d09d5b13140ad806a992b0fdc0c24d359356342c69a863698ab31546478c9519b2078a755c10b14893aa640580e50c9a2c1a753c87b0b71393611e81471c9a12b2752c3f7078d3a8e10d8c809d4333141f74e9f9c6a13b268dc08307ce1b0456282570ec611ec68d4e9d95fe274274dccab1a5a26aa74cce2910e229a43544e978b6a077274ac3d3137d3a4e29781449ceb312c73a4e919b86075a6cbcb9d1ac2390c62f83689ac33a34256823d0c6e3582746cc15182230243c485131d1a30646088c091b2e391a746c32b19be33947464d979c821024410831d19ba342c2474d4989462e446a44e8d891e208472086909d1f259c2e384c502b601ac34483151a972e545c88d4a996f306c2264dd58d1201ac0ad84c50b8e259c3f18b5b193e0bbc31080c3123a263c60a8c9d0656306464d89ab1b8a32646048bbd17722e746c78dd51b96374c6fd8dff1c0632dc2478e8f07aa0d1406285911d1a38dc6cb8d0b063a102425686370cde13c41e1880515f235d46748cfb06d22af472184bb0b7219844f3843712f6137c50487f3079e05b43d9884f1ae22ab44688b2f087e144c37e8691017e164c1b085891b1636746d088650792173467785bc9b2f28540cd8e11018222ca746cc19193626ac60a8c9d065630246ff848f1a160c7420484ad0c6e19bc27883c31c0637ec6e98dcb1b1e171c4b387e316b6327c1778621018624744c7880515f230445de8bb9173a35d47468c15193a0cac60c8c9b1356171c4b387e316b6327c1778621018624744c7880515f2232452282010126014c19f83b7133e30246ff848f102a380c6fd8dd31b96363c5de8bb91aea3904487869106c2144c44f8b2f017e2ab43d987f312f616e439084370d022824282816d0ef235c44138d8b026a365c33085231d153a364108ce906d22af472184bb0b72198421b897b09be28243f987a102da1ecc6b88aad165e144c37e8691017e164c1b08d8b1b2e148c0f44e8f982a32741958c19193626ac344806b02b613142e389670fc62d6c64f82ef0c42030c48e898f100a2be44648a450402024c029833f076e267c6048dff091e205465b8e031bf6374c6c78dc518222ef45dc8b9d1aea3a3c60c8c9b1356305464e832b181237fc2478d0b063a102425686370cde13c41e18cb71c0637ec6e98d8f0d12))) (q (q (ReplayFast.packedGroup 6 0x34fc18a81c89a9730cc6138d4b062a07227d3ce1111653e963968c4b1a893e8e70885229f43381c23183070d7d348e5a18c870706393a73bcdc31c1e09dc73b4d61999e26f2721cb431c7f0f4c4144d1b93263d4a68bc8711a493936143830b1a613dee2ac898f0f86201274ecdb507ee23025aece1f02453a1636f82fb09ce3a145ae8b571d393a167428f7a9e77213c468843f1e753afe1268ebf01b60f0c726831d1a2e13c468d866e9ee33dc40e481f114a203943268b071016143471f4d4d9a9a35847214d0b9a9a342c18e8e4d1a130f0c25d4d4d98be2e741b44d579aae328c1be8d4d08ca088a6abc37d1aae024c68485eb1a9a11946914d579aae1d244d54d5794e235325b5c7571843028c69cc5ff1dfb167c747c70916c32d8422a8f711d1d346e60b83689a9b0fcc684c6b31a12054c3ab80a30bfe167c3848e8f184a2d8422a81f114a203943268b07101604846a64d0998be0da40a98757014617fc2cf8709008a1f8c6848d1b065e06b41068a810a7e0e3268dcad91a353a3e0e48b6108aa07c452880e50c9a2c1c405850d1c7d2d8602287e308263422697cd2f0fc618846188b6105dd34be6978c231d1d34be61781c89a1334246978b5b15fe3a3a684cd1305dd34563c48d150a2538fe5c88e3e985b30b477e8d08985b30b469c82ee9a1334246108e8e9a1330ac0e44d379a6e34225b2cb67027e128c1d983151a5d2d9e5b38b6196b62d845b2843a9a732d6c5b080649aa3354469c8b6b16ae35626a8cb631a522b026accaff1a85356e6578c191355344e6198d129a5334a46ad80f1140a0f626adcd5b12ae24640784d5b800228941ec4d299a52356c000869907b1356e4ab83a501e134a6078818b07b13df67078baf1462364c3274b6796ca2d9c7be8d289a5f2d945b38d2e9b2f38c41a188bf1119357671c82de9a7739c413c8c31185a1d0456f89f11a762b0276dcdad06121632720ce3114f9393e70a86b49a6330cc68987e3008a1c242cf85ff01461d5c62f8b9d06d20d345228d311832393c2898e410d2230242474d319822208272dcc8d1912396a7b6ce1f0c15351e7128c8f191205346fe88e09a3b312462f8c5b18b2370c7038c831e8a34742448b1312921e7c5a583451566230432b86151b6a32046568cb119ea33c268ece0f1b863d444a98f630f4e286c27a8ab310de185468e8c810c4e27d44d94f45912a1a3c7b14e4d89e235047268f451e0a348c6a389aa9ec7383c6e18e071ec625226a4cc251856350c13c8c2f15822b7c6378d491eda14ac1e48d271091304e703800f137e1afc1838050982f305c6098c0f180e34627cfcc191c0e33b414b8f9f17b617046ba8bb917762efc6048c11176a1f641338a95090e151c33c810d168a35ac6c48d83128604bc4558d311db635740e48e8f1b2e279a676cd7515f62a543ec8bb9177e2ed274dce1113d93b6e7cf8e3f184a0724286880b160e19340728a5103e22d6c61382ef0b8235d45e88bdb17722eec5df8c0918222ed47bb87d904ce154454a84871db607c422a84130e12167c2ff80a30eae3a6c6768ce519be32945ce8369069a29146048c111ab2356a76dcedb0a8e19e40868b450656144c6b58b2f1b12360c5568d51025e22ac62f83691aae09bc6984f9f9aea2d6c5dc8bbf182a2ed4224831f11962f62698c8651a6215a47cece3b0ff93e6e70582929f172f6c6ba8d851f153e666d2811d04a93dc661281f114a2352c0728f7102413e5e6378c6d041637b42e64c559c46257462a4f959896333c39681cf06f63e4e75a81ee9f23200c6e88a7e9f1f2f345e38bf30b8215ba7c6cadf0ccd3e2e4a18d8303ce35ac2ca83049f132a543ec8bb49f0f023c7c2c6530a953b0e2a5865311993df67be89f09abb30cc6a982ef184a35746a58af902422014405898f160e247432680c301ca1884528826f03e13db65c88f6c9a93259c2e38d49098a3b0c44b4f839866354c1778c2517222e545dc8bbb1aba352c57c8121100a202c4c78b07123a193406180e50c4229443f181f11eda09bc1e488651b3234c27c0c805131d34465d782589d1b30cc6a982ef184a2e746a58e8d06d20484688880b148a2c1c1a6864d0eae03940518a510bfe07c42cf84550e12104a686cd0d06553dfe6748b6116d20bbc0e48e8f0fc61884061891d131e201457c8abd173a0da2777c51d1b061c0a7b0ce0f1ec1396e6678e5a9aaf0114384859f0bfe028c3ab834d148a2f4c6ab85b9157a2be4402898f123a030c31082ef194e32b47778d5a9efb10745604f7b8202139c4b889d116aa34227bcce3911ea14447af4f7797a22f3c68cce471a6a34ca68acd151a313dd63f884389ee718841374f718c9a2c1c4054f6f97b6383c6ba8b0902ba2a544be87991ad636244a14d4f8a262f1c5e58c07181e353c76d86fd05c602fc6d681de9d5b3ab43444f6d985e2b046158c251a8609e456f862d12ce171c262815b00d6283c0908d3e9ab31ecc76fc48f1042243c76f4d3f954e1e1469f4e3f9c7e34fa671cc871c2a2502724cc131a9e39241954d13984e3a3c0e44d0b982230241538d0b1c82344a746c6371d1a12b26aeccaf183226ac6598c15065630446048b9d1aba123c66e8ce306d2208455e8e410b72391c6ac4f6b80de36144834d1799d2338c1538d0b1c82345a7b4cc950f3d) (ReplayFast.packedGroup 6 0xedc3894f2d9e5a0caa8b0c32b076e0cfa684c40f008221ec49f4d41881e0da46a08d089ee3103c0208d410f293a9e753840e9d573aac2074c2186d215646108abd00bd3c961b484f11a113486690836896d72dac1a683689a7334e414a816c9d9f05b475f8ece9dfb09a47928efc9ee70bbc4328f731ee13af61778ebd0269457e35c81210f09457601886b8a2b7123c05f8691113d3bae775848e9e933d2405f51598fba01fc5b08b1d0929455e3ee8b1d01853a3e74783a90fb93bb603f8eed16c13c9e4d58f270445343e4d588ad1a1e18da764cec9135545564d580530125454e4fd82229e0b3c141115151808213c43ca514f808225ec49f514d915a24b40674bd98fe22afc5ec4bb58fe219645da4d6b8fe213cc6b5514b8fe211428a4c7f111a5451e329872517b1362e32983eb1b154516329810d1ad5450e32986c4a283194c3a8513f8ca60aba678c15911be33c265ac1590bae32d2786c1591e1932060ac8517190144f60ac8716a27714bc0f68cb4a27314bc0948c8096d314bc5358b689b6b14bc4208db4a26f14bc08351358a5e19fa899c52f169944c62978938a25f14bc01f512d8a5e0dfa895c52f0f9944a629784a0a24f14bc253512587a60f8c65a4ddb87a602146ed512387a603546da512187a60e5a88fc3d3052144761e98934a2370f4c42f511987a60aca88bc3d30195445606f81671769444e06f83051ad5444654280dd17b1443e54285dd1b15443654289dd1769442e54283fca2132a1413d5107950a1ca2882ca8506b5440e2ea82731bb544062ea88a1190143fe2ea81bf1b6943f62ea8a2a9f930fdc00e8fc8a1f70fdc32b8cf0a1f30fdc2908130a1ef0fdc4398b68a1eb0fdc0fe50f387ee06d2878c3f7148143be1fb8770a1db0fdc2a150eb87ee124a874c3f71609439e38088cb17b143963808032a1c71c041da50e18e02272286fc7010e0d4376380844ea1b71c042d050d98e02215286bc7010ac5435638085f2a1a71c0437b50d18e022ae2867c65b06a62f62866c65b0026362a865c65b12fa35aa864c65b1665431e32d885aa18b196c3a250c38cb62982860c84905760ce285fc849094614aa69ec849154e34f27c6cac10e4e10740bc4e8595821c9c7c68e84a17b228c4ed8cf0a177228c0068cb4a173228c5328ddaa16f228c30a8c80a16b228c38e8db4a167228c47350b191461352857c8a3038142b645187389b4f05ac6d350ab8f52369a854c4bf17b1429e0fb8d8aa14b0d846c550a384ce2ed2850c4491769427e2a88bb49fbf110c7ef509d90fa35aa84dc5ed1ad542660388d6aa12f13e47e4509593063f22849c16519e142461b28cf0a11f1554678508d92c632d2845c6db1bb5422622c8ddaa10f268c640504588464112842c6ab1b69420e4968aaca1032ba43f9507f8402291283ec91d018541ee26f83cea0f3259c2e35077894604fa69bc5671a6d41d64f88d3788c234da68ccc11183230546048d189edf30644804c139c6a304a7a7ce1b1e9d3e2e7c58f6e9e07383c7814fb59c1e3ed272fce071cbd3eb66d68fac9eb7382c7ad4edb9c723b6a5d3ce07174d3cbe7058f2e9e5738947954e279c4e185a839ce25000941c671484b4a0df38a441f506d9c6a2b9a835ce350f6141a671a8746a0cf38d421050659c5e0e42831ce1f0a1d418670f8898a0bf387c4cc505d9c162a6282dce29156141667188502a0af381c2e250559c0e293a829ce070d7d41467038948a09f2edc4e5504d9c621bba825cb850abd41267148284a08f384409c5045974223c2821ce0711fd4106713801ea07f38444d8503d9c22189281dce0b114d40e671c858ca06f2fe411c50359c4a155a819cdf103fd40c671288e0a05f38940b4502d9c5e240a815ce0b08e940a670580a0a04f38bc2c250259c5e2c0a811ce2707f140867138110a03f386c215501d9c362bca80dce1b0489406670d8058a02f382c37850159c3618f25b4cb6909c9404e63980d0a02338440b9500f9c7611b2806ce31122d402e71c86c6a01338e407650079c1604aa802ce2f0421400e7178602a003386c04f4fff9c3611ca7fece1b14f53fee70d828e9ff3363c4954ff79c3e12a27face3502093fce71a85e49fe338ec4e14fef9c5e1df27f6ce2f00513fae71082da9fd3381c14b4fe79c3620027f2ce3510ed3f8e5ed89429fc3381c5054fdf96d223ca7eece070d053f6e70381909fb338844a64fd79c3e28d27eace1f10653f4e5f487fe9fa337140404fcf9c361ee27e6ce3500a13f2e70381ce9f93307458a4fab9b4a3eaa727cc871c9d3f1e6498e2d10593e6670a8f989a9f38946a74d119c1e344278ece1b1e393d0670d8f409e8738547a14d279c1e349a66cce2519b13ac67128eb09ebf38e47af4cb79c163e426b5cd751ad5369e6d38cb69ed738e47b54eef9c163bba7e2ce2512b236242e84fc39c6a25da694cd2908753f067e08fc30b9e10bc0784fc39f86076c14685ce9f87255c58c80f09f833f047e189570ee603c27e1c1db0cfa173a7e0c5cf0f7a03c27dfce1b08fe072c53d4fbd990e379c7274fbb9c6a0dea7dcce3116113ede70f8a9f13c6085c3504fb5975e367c5844fb382da28244c74fb18a5e1a2a7d7c4011b6d3eb67128a4b09ee2d427d5ce1500ce0a7c3244fa99c6222326a3cdbf1a8d34fe69d862d1866)) (q (ReplayFast.packedGroup 6 0x391417c82871bf23c346ed91c318fe46d28e9cc111812474a8f1cbd709d2478a84bcded1d1146b66f68e76a44b2d645af8aff1ab52dae62f8b6aa25726a47f151bb9b663f8a648cb831ae2426263ecc6518ae317467c8c7d192232cc6398c6d195e30946508de92376393c3cb8b431e2e42cc85e90b92232358c71f8dfd0b06422c8958d19244944ae8e48c97059e44ac1a1902b235a08c44ce9096a25737a467c8c6518ae31746f88c5f196631cc6368caf18de31c46128ca10e9621c48958de919f231fc62e8c5f196632bc6128ca10e9621c472780090f2e3d9c77a8e932252413c85e8f97059e21447d7512b9c9e00243cb8f171d2644ac896904f217a42e416785830ce631143e889b720d21f4c84b522590e2333c67c8cb3192248249059221241a48946598c912412482c9108f011bd232bc67c8c5d2376393c3cb90bd168638fc2c18c7318ca31f463690b91bfa00248968ef52406489c0b180ef24521d9c37c92131ace354c6178c3318de31c47c08efd20fa24f477f8673241e02a483b921aa4533c2c5ce908b18ae47945eb8d53186634847c08d3920fa3bfc83c8b9122be3aa49148c6f22f23b5c19b8e311dda17c47fe89451d1948a67608f7d22c5489e67c859318123912912ced51812392a911c0a920a9486e5ca8f8ca11731cc63781271f4546ee6f48c6518ae317467c920318fa2edc6489209241638ac60c8cb318e631b46578ca11c760e0c3a586e7217a43ec3cb8347101a16a48dd908b19c615ac4ba87ef1b1e23642a784f510fe486c7638ed51e1648349108f011e52480c67c8bb71c5632444aa90ab1c8a34cc607842d1a423f947fa8f81031a1be47768efd202a2d7430f8fc69e53164c79452219952328490fcbd1243b454c755521b8f1234548558e4b243339146058d329f5f35147d79068a42f3c148a85215a0e63cac2658bc4a4272e7468c8f0b1a4148460b18f7ca41f41e4756889718ae2e448ae51e5984a35448f28b5916be356a906d14f1952454a905d07f183232a46578f26a4132e745b55207801e358c3cf90eb240b36f462b8f9b23ba47d2901ce73009a3962900cd9123a2101c0ab90d7202147fe64e8cab1d923aaa8fece0300fa177c81751fb979a2f1c8ed9156a3f32f1c5e490050f56400a8fbcd3d18ae3b4a8facdbd202d47ce69d91e5217547c676a91ef9e5a30a66148e4aa3db303c60391eb9e923c3c614ccdd1a65479661791e49847315c7694e859d0a308c393874102f1308e6118c291a8547a6285855d20a235947cd51e79b7a31346938f5d0f4e19ac8e251e59d0e359a8f1cc5722bd47866f29178a3bf315c8ae90bf1b7a3e6c80b91dd953a46b28edc17f176627e28eccde5054a0a648ebd17919de338a8eacb931a7d38f65cd8b971a521f1c1298e3ca3a7164c76e4e7b98b631647438d589df3312c3b28d449ccf2e7c6f88e669c1f383c6e18ef89cab38546438e549c7b2bfc0328e3c9ea719a47038f531cf623fa7a8ce0f1ea13c467178f109d03381c7078e80a0eb01942a289d11582107483a4d3780ca15144e88727009634da7aecdeb1eb947466d28e15080e192279ace351e6939e66668e78a0972dec3f8804720953b1660d8159152e3b12827ccc30a5e0d2c8274ff999aa0f4c5968ff8a0672e7c2ea83012065473e66d83f7095e404a8e6cc1b1146146476251cb99aa228c3c38ff8a393330c451853d209d471e66d88a31072404a8e2cb9f114625e48194fe39aee07647f151c398360c8476251c1983602d476251bf98361bfc76251bd99aa08647fc51bb9986054482751b99986231c82751b7973e17a481951b5973e21e481951b3973e042481951b1973e13bc8194f919c161fac2ae8f909db7368c76d4f5591aa3d527bcc49111ee3de27c7c80f17063e3a7a3cdc31c1e15947a351af98a238241964f3d98a23cf28d6cc511c1204ca78accd71e2946ae66b8e370335386670c8c8b035146a66458e191445469e70c8c8b103946965f58e331185468e5f58e33069146865d78e0f0f9d467e5d78e0f1611324e7168c93019146765be8e05092d2f065e08e1701e9466e5e38e2b0b6146665e38e2b0379465e5fd8e3716552f0e70c8bc304492e1e7048b8712bd46567048b8710c1464e6d28e150f9146466d28e1500cd463e6d28e15087946365d78e0f1611462e5d78e0f0c9d46266d28e1504a9461e6d28e150c9146167068996a307383430451819c2a321c2de517f9c2a321c5234c839c26320c1274ea19c663a828bece2d19260ae28bdce2d1926127a622ce05188a161a8bccdc31c1e254a748ce0f1d213a267078dc31d1145de7078dc305c13b5e7078dc30b9939d67038e74992f38ac64881749c3b323470e8c971089388e6468e1d192e0b325e2cbc51c462e245654d5b80ca15144e8874120e93e5e7078f969beb385c6448df49bef385c6448df69d1b3f047468d5a97db2fb45e68ed69fa72edc542857b1fa545d65db865b0cf63f4a8b9cbb705163f4a81bcd8f0c6640da7e8cbdb02b227947e8517197b614bc32f8fd0a2df2f6c1e9826d1fa145b65ed88a30fc23f428b5cbdb08a63f428b4cbdb02de3f42757c3c91d5e10fc2c44ed383923b4c35c4f339e66072279dcf3b0391459e0e48315076545960e4850d0b59458e0f4896712953c661958f191159355e19588ad1aae) (ReplayFast.packedGroup 6 0x11ac2bc929aa5b3461c50f90429b7736ec32592d8a5df2e041518fe8a4fb49f43259026a5db461c6c0909ea5d73134438928525d3449c8d852e7a2fe0be4972c5831a614b8e23585791a614b864ff8a751a614ade95b9026a5bf379472752dd90e231346679285057e20c48198eb51bb23d547628d30a5b704dc82152d9a05a409c4db82f91a614aa62fd88bf255147c660c8cad110e47c4687921ea5af221c76a52d598be49d2969c099030e0e0c94e4f1d898e379478e51f1a4d6497465883a1110e17d48f84f1d8e7e3c72968d167217d49d693a8efca59f334c69852cd9f6a3aba965cc8b191a02a495652c99b3646426b0cc4b191a32243968d60a58f4ae450852c5999e4902961c5311e354a7e5e48bc7200947568ea8c5f1a41344e6898f4b045241f494f8f80a5834acc83b8c571722457295fc3830416460467792569e3b17ec947d28f1e39390e721903ca57b35b45c192649e072b746678f029a6b41a473f92569f5736747d591911a66008469a52bb9f02198483e8228a5733ad483652b79cd21f2a5c7cacd0faa2e048218bad026e2e3c8c38e732092360c84c52b5936e34c2959cc33251a3cea958d07d255f34847c04b8f96fa30c46138b8f045641d2956c6b120c54aae2cd83fb130e47aa954cc8b19124a3c80f52a78f763fd2952cd9f02c649ac6538c9f231606e48a982531d5635b45c183e121314a8e6b68252a5433cb494dd29b1c954a7e5ce8fc11a414a767878f492537300469952999a6639127bbcc19195a49c47638d15159a49ac6538c9f1f5646441038f771e0a342294bcc8d1912333c45d52959916322480f852920294a4e5f987bb1d3d4a465d38fdd170204dc72c528f9dd245da76ec5930bea0e8476e528da0f64a2e6a68660a5132e44943cc3320f63cec62b8d3b22ba42fc6cd8bbb24da2b348c35285991a322466788d5117539c66188e71184e4a0e7c68b5916be2d8c69b52818016324293fcd6d24c949f64eb8dbaa4f72e448ae52799e0a3a9a6ddcecd2252322c6448c271e82405419b8dbaa4ef34e493acb9d1a41487e9358ca7193e487a939c6751a6149c69358ca722a6453a937c48d1fe549b6935925d196230548e98f00a4d72e745b55269991e32247009034a4cf30246088c1523dd49962e09098a4c735e48e75261a38a2d2c828525f9b8637c462588e9238a46c48f38b4b2272205c828525da0fe30646538cad1e4d496e82e9259a27e233292bc2a51dad40866478c8b204149566318c61216948be3378f2317a648ba929cc991d4d3de66b7903aa1f337b450b924b07aa3a5c87790f9000e3de28d4cded1dad3de67bc91a8a4a31f5484f88a51fb5493e5949010a49b160c8c04db598b631646da4e7ba17e39ea925ca171dad49266528f049a83101c8c44c178cde305c5e78f0519323502923cd4d1e9549166838cff20c9490e6f588e918fe35147a28f51054a481a809cd7919b60f4c1629012a09f402474a8fbaa4831ac483652159dda3e0462f8d20a0932dfc59e8ba6a0e73c6c839904909960e0486c8bc4a0933c6c83984cb209148fe8f28b9116c3315c7994ed1868647aa75fcebf03d61e6c7684d699ad22d828f1cc2d1dfe2e647b991e3244a34bc7438d431ab2479483c8ead18be48fc7548b911776485433491f7248241e475691e323ca3aa45c8866923ee306460a8bbf185a2e649128d2f1d0e35645bf8d751a8636948a48bb5209e3b046cc918d17ba2f62920c355231236648278ec0a42b2e745df8bbd17762e447548e5916fe35d483c8ead1b4a463c566815706aa23348e991491eea452c5da92391a42315c76992151c0a22c440c923d1d8249047c08e8f189a37c45df8b7f1aea36945da8bb71832305472c8dc30d1e37ac4f791790f4e0f5485b8cc90b2e439c7988e0b1dfa2dfc5aa8bdb17ca45146c190dd22c61cec81e90f719ae02ec85d52419a7a35b46cd8d6b1fd22f946c5521596fe410a91fce59247e2dfc2748993026e463c90a8354a47f315c799504f9b7a37c45ce8bbd177635d46d28c5f1a5e370c3478deb13de4654693873b0f4e458c8e38d91217246246c78acd0a8e43348e98d71247234847c08d391d1e29a482751958d1e37ac4f791791dee3e6a6c5d13f200e362c1e89194a47b36648c552019c121cec9009162a4772e745b58c151822302464d8ce119ce3aac7759161210148e668c8c19182a3c8c8a98ca3246f329491952359832305464d8c9d24673c0476452319f023bf40968eeca32b0ffc5e050dda1ba435c5de8bbb1722404474d807b232948567ba90429b6336c490a522f9d4e32648a9522d9f663bb2786cbe917de3e22909cd9b200d478e8f18acd1cf9478e83c8da518be2eec8c4918f1b1a36046ce8d911b32366c274856923c63aa476091631f2e2e745b58d19182a30446048bbf1966484c906920b1f023c0478691d2a457410c40c921b9b32462a6b3ce311dad48a60dc918aa44f42dc7d7cc6f184a2a943d391791dae0cdc6dc504f989a471273ecb91182a2e748e98f9716d632cc780920a9f2f2f5c83c8ead18ae3b4a8e1cbf3213d3c366598f0118e631c46e1920f217e36f47868d3319ba3c3c72591c31f2e37c46e18c6710e23a3c5c090b7176e427a7cbd1c5170a313484f8e8f17e61d6c76a908b1cfa3e5a8e1c4990eb6422a786cdf11e92)))) (q (q (q (ReplayFast.packedGroup 6 0x4c863ea933518be4abc72c83a10bea13f48f59321072649d44588fdca65730646588cad25da4cd462f92af1962499c99f52eda5da49c4763932b1a2a3cb45668faaa67f49ac92e8c19195a3b1c76a92dd24e135366589266a55f3a3c5ce92aea0e74cd46898d4d20e534fe9338ed4a65730646588cad1d8e343c9958d0c9a9b49b471d8acd1776463a976ce3b24d649746588e4d25c23b5468a8d0d159a36748c85073a0e6346490f5073a66a344c83992ed1a9a49b2976d3351a2641cc9768c5f1a7e4cfc4cd880f03f62cf493a9287183232b46de92b524e23ddc7248ec6a67f49b494392ed1c7a34649384d3fa0e64b047388d3f0faa49b2985c8e923cd35364438acd1776463a943cb91250e3534330533b8e7e3d3a95ac35d10e231346468c89238a46c43e5912720ca39b495a4e3d9b7a03bc6268c5f266a2db46468c8910e20d748e291b11cce1f2c8938e29117e09041c290651cda4c6c93b8d31149626dc93a8ffb192209ac4f18e3d18414aee99a8c5f2576344a69fc19917023fa2976ccb124d6497478093352582317c60c8c8b195a32349768e71189234fc710868d1336203c99d927526363b1c054927120aa1e7c5a58e5d1cca1524831893d1a620be48e290271ae637046de8e290a6649dc6a78d211f0241f4114866117224a1a69fcbf31a7e221c9854d3fa4da34fc4aa933525824bb47388e73196249ac92e8f0118be3064656933f1962499a99fcec724e23f5499f4d3f97224a1c6a68660a61749b47398acd12aa463c0d28ff49fab49ac6538c9f04b603a493a931b25131eec6d4d2f324394bb65f98b81033249b47398da50faa2b347f08a1f114a4bb2839d26b24ba317c99a8c19195a41cc7638ed51b52313494492711faa1cb4985860d25f249d2985d26b24ba41cc76a8da9251230646568ec724e23f5499a8d13261634fc936530ba4da317c99a8b9b24ee49c462b8d13256634ec12f8b9122ba42fc6cd8d6f021e401a5cdcdc114d2396a69fcacd1a7e296462f93351b7a396c534927708be34c4715872d199e313497c82cf24ea41b417b833d200a39742f88fa506e24c6a69fcd3f177636f472d845f1a621cb4667928d059e41b419e8e5d1f4a23a47578d99230d396e62692e91cb53f569608e7114262e0493687d51fd14a26935925d20e63b5496e8da8a5772e7469092bb251136a6935925d20e63b5460c8cad1d8e317c99a8d131b5231247ea8e2125f249d4306821724e24c6c97d8b9a9fab36a4935925d20e63b5460c8cad1d8e32c478093351a263f549858cb124d6497478091d524d94c2e5c892871a9a19827ead2711faa49b25cdcb91250e3534330531b973a48528eacc49251a315c62f93350e4210dc75d92b302c62b3452c91d510ae133c7398c5f266a1c8421b8ebb0ca2131c93a8b9b2635475698d8661045241f47c091d51a424c2c5e48b93178e47e46a28fed22ba38a45a584fd1e9e395c8f693191d6d4c6e56681631b7a38bc6248e73251a352c756930b1776302460891871b1a36746c88d9923d63a2c75782a50416349c7b187a71d2e0c1c72b90b3238a0cf498d90669fab4cd462f8c4910a24be493a8e7318ae4acc69d8acd10ae3f54428933e9fab2e44943915d0cc242fc1148d9b20fa461c7c081a5143e34845e48bcd1fa92e6e330822920fa3adc5cbcf811a422f245cb8b9b179a47ec7db85c104a54cfe6de8acd02c631249468d4b26162eec6048c111a8a461c0078d8d1b3a358c8f58343202d36a6935925d20e63b5460c8cad1d8e4cd49608d131ce236a450982a324e249b49608e71170239cc62b92b31a761f54566933f159a2e3c69f8b9d251a4cd490a8bbb230e36346cc933ca67f2e448ae90bf1b36461c50f90429b534b047388b811b5249b299eceaf25532b749544b8fa5822e3a6d4c7d51fd141ce65892669c93382c6268c5f266a32c47248d211a2a0b8c6c28d831b3a41cc68692771ad236a299dccb124cd30a679683a10bea30a299ccdbd0686399a99bcf050e0a342298dcd4726354cd668c8d54a5373cb40c3809925354cce6e891c4a6630a64671532f9e5a1b9c33a929aa4e71b9c939532d830e0264698532b8ff2220c69853299ce6312c72c866b0a9a47146de90bf14e6043c9164f598012449c6258f58a64f292c6484ea5a0c63a9472753259cca24f483153039f7641a463f9302a64732346448ccf137a0afc4188f171d6a45fc43f906ca64331346468c89199e26f44188eb520da0b3c6988df908be3b1298fcf6720a14c766b191f4a63334ec53985f1263242fa95cc65125953586667872d1ac2397c418830725713d663968e5b1eb24c4a98dcccd192d4c666a38fb29b53370453493151b514c5e76291b4a62b40cc28d531388be34c2855c71517ee2c5c8554da9991e32246e08dfd206142ae6d490aaa56f323464492b71a494c3e9878f2ca623278c129530f93fe29d494d530d9aca3512985ce7311d23abc6cc921b016e461a984c8711a2e4c1e97a82bea60b292c7fe5303860e4152810c99d20414c064aa81631d3e0ab48d052ffa026376a88bce55204d348e6138de91c9e348c00491171cd63d9c6a290551b6e17bc1058ed6a5fb370407e8e66a5f7214445f83711e9d4be696592f78152065c72e9054a5e34bc479652f59e2e40cc6e88e4ea5e72fc40978e9ea5e3) (ReplayFast.packedGroup 6 0x41b48348bb71c6246348d08d7f037208745cc905b04a5396e9898e5aa0b72e0c84f4d5fa66a4c6c96a92b3172245745ca9073265a3124717825f1a76329c6f28e4f00121e5c5a183c71ece3bd471f8ecb223a448487991f9217e29cc77792a31fda38249458d3122f60a9492b8299207a33347d3820b2356372c6af91cd0116416a7f6d0730b06379499a8b9518be03bc12f8eef1c124a8c94582a524ae40f471880af1fda4002951ceef1b2a0f1495190069f433ab46a551ed9d5a41cc9358ca7193e393c6c68de51bba4a2c7578a312656344294acd9f2315324e8138c9320c92e5e05e918c979b0dc4474931b260f49bc7574fb7a4d6329c64f812f2439411e6458c8d1c661eec96a80a920c538f6739926b194e327c074825b26364b543dd92f32439365e756917f1c9e0a646f2928b1efa3aba97dd0531f2641a27eace49256649ac92e8cb11a963ab468c9267172249c48ae8fd520e64cd46a58d1924e24b8c9598b9122ba2e549468e491892317c077825f196249ac92e8f011a764b744288e7325f249d48fd80091ece3a4c82a830720da41a46668e31173a2e6460492fb217e4a947578f1d04164c6c6cb8f0e9fab3b547ea907325c64acc5c8915d18922e7c12f8d3b191a3224613835d10e238f488b92f51caa419485f8e29057e13ec7368d31248a340c8bf87971686471488c8e3f1ba235cc6e491af208e401a7eacbf3266a2e5468c928d1c92312462f895502c641cc658926b24ba3c0469d8e731faa3edc0048f671dea3b3482a8d45015217bc93a87bb1fea3a7c1d18e31260e4cd48fc8371179a3aba983d0bf260e39cc42b84cf20fa2e5c7c0931b1a424a5429991eca60f08a4330930717323b5c7d04fb7a0e64b8c624917f1c9e160c27a8dd11a62415417c8fb6a08f411c6ca928ba5163a2a7dbd1c51695365e6d184692002401c4f192a2a5f721448fd80091d2641cc97192dd1ce631247b39055060e41b46668d3120d238c478b8549226a3bd462f9335194e327c8fc92fb1b2e4c6c97e902d24ee08c45258c2103423ff28fdd07325c64b747398851189245fc727858309ea374c6989055199a0be47b391be979b123498d51f991d23d842f79050a50f368440f918c9c9339249439335258239c4509890926361d9c935925d196247e49338ed4a633393c7a181871e513fb61358c2096f72ee484f5287a58239c4943926d1cb21f547f48b9516f62dfc12986231fb947e699a92af189a41cc996815f26412e4e8e287a6a3bf47648ef51d582be17ec7dd5297999e41cc6268e4f1e6a0024698912708be4a5a6d4c7971ae64712943d2c11ce22e047f487d524d94c262f89276a593292c93b4e499c9234649384e499c924b249849287258239c4964926b24ba32c40cc92671da93d066458ca71912327c7669135202a3d0419b904ca60f3ab46f28ddd1d5e3df474553099c4241cc9719308a50f39248398aeb250d39269648e49266a4b0473892af033241cc935925d19624c1c6d44e499a3249c2983d2f115d63b527bbc57921794b269648f7724da41cc9719306a59334649384f779eee41cc97192c924d93dde68c9270a56b26bc1295309a0e631346468c8926114a1e68c92e524e14c8683993231cb14c1e4aa87d5196249ac92e92e5258239c462688711a32499c76a930717023fa2983d073266a4c1c6a64e79a0da409c83286b119254b968399285989a21c497a82bf250936a69608e711b5249b43ea8e21266a4abc9608e71024a317c93a9335255e2e049728e05208536a699a92af24d64974658819924ce3b52964c7d5266a4abc739926b24ba32c49608e7117023f847028b7d1162188c4528c5f1a32499c93a9271259225543ea9335255e39cc935925d1962329c64f92c11ce22e047f088b10b32317c68c926724ea1f445858ed51b524c6a964d2e51daa2fcc5ca8bb9259136066c08d7f213d4b968398c8b191a1ac4831819714223c5c75a917f1cf24b92992c8e91ec54abe62f92aea5772efc88652b79f263eea963d2f90d624b2c63f92c69f434a947574c138e7e4c6a921c8e92486304c7d09178a593094c6ba909e9f57366c8c3532b8a3e4872976ca7513fe3ca25cbc721086e3aec5cb907c9ca339448bc4c9389f6324a954cdeb25513e864bf85ef20da3e4c8294c139d2e39ac19e800f18263e848365073a66a344c83992ed2656221c7d552eda66a344c83992ed24da388499a8c5f255e313462b92b31a7630646568c8d1912097c56692c91962499a964cec724e221c468b82bf206635cc6de8b9122ba42fc9648e3b256e38a490952eda4da4cd468990732656317c9578c4d183232b44aa92ed1d8e49c44388d4d057e40cc6de92ba9cbf02a472f905519a61e7c9928d309a9b317c9578e5924d6329c6468c89193e345c4eb8905263649d43dd92f324394bb66589266a6574cac68c921ea6574cd462f92af189a4b04935925d26564bb46a68cb124cd353676a8d4d1c764c84566926ca5db30646588cad25da4cd462f92af1962499c99f53219776463a6a6ce21266a4abc72c8c8d191235846678e71137a2a3441892751d6a4902995d32b1c763eaa995d26d266a317c9578e5924d64974658932b1ac2499c76a532b959a1f549958cb124d649747808e59258239c46a68ed52642463c50f8fdc9f5749b45668bbb231d)) (q (ReplayFast.packedGroup 6 0x4c5c9368d1923f615a49388d9718be2e5493b932704a54c5e689932d1f794b9678991ed91623f6a97ccd191aa93ed668a81631c6210048c68e6f9b423432928d2511a323552928d2c11ce239cc5c08e2124d6497465892512636499c93687d51cde49b43ea8e731c4201b496a88b11fb539be76a8bf325d14b3685f8e6397224572974cb9517322efc5dc909f1aea3d3412952519ce62e04710926b194e327c68c926d0faa3f6c7a68b7d172a094c6ba85c12132361c9288bf522a63aaa990cd1924ce3b549368bf31b6e1f544aa8e9f0b323f6a939ca4b0be23ff2979c8ab20e72fd47f14d97991e322407e82411d6147e66f38c4911d2348c8ec8ce3240e002477a91f8a3f730548fd5335a4d6329c64f932a9c932ebc0b1909f043a462a7dfca731f7d38f6710835d1c7947ee62b91faa3772fd48dd521da4d6329c64f8705243947ee8fd8e49266a365c9578c4b1cb24acc935925d1a762f5c60c8c33194e32b464f9073251a4bcc7638ed517224574769926d02c649cc936895502c64cd494692af1896396469d8db7264200249748e63259a42fa939d31b24e639bc85f8eaf26563ed2737c73f1cde398a979ccb124cd47ee68c93351c92365c957854d26361d9496a872d1c423964935925d194e327c8fd8ed50f7649b44aa92f3243947ee6589266a643396499a92af189632346448f67224e3ec482a89bd208e02a45db92d511363a7a839d335255e41cc99693209b2f365c8fd868d24d6497465892f924ce3b5297cd3351b2e47ec30692d51c92312471092f8a3f749b47248c491b2e38848399335256649ac92e8d3b1962058c6a58d1924ce2e44938915d25c647ec80990bf23da2e6483992e3172a4a3478e92e51d5e4a9473951ed9daa266c96a91ed00123d9c0549054a3db4a348f693171ce547ee62e8e21266a49ac92e931b042e203c96a8ed51f9247ea939cc4920e636f46f38371202635149719273169607bc8e28e61227a40c2809cfbd06e239ba7e4d07325c631247de80091ece488a6cbcd9724d941c66718f431a39398e8398de51cc6393a818cf4319ee3fc27dfd26b194e327c7df902da2a63aaa6dbd26b194e327c097921c9a47379c62484f50532481c8284da7a292369a63dc2f9192547ee8fd80091d2641cc97192e51ce631247b39055060e41b46668d3118f613d42f78d451e2e15245a1911d22520f1c3cb8c871862309c64f8d231b6e3794816903118ca03f401791cb20e23f246ed80af202540b66988e3f223241cc9718c871862309c64f902725fa40b463291cb0462340c6ed91af1fa940c683291c51f4308c46e090709fab40f48094fd78eea3f5a7c5c7051f15365e6cb928d1c9231247ea895514b2058c12f9335256649ac92e8d3b17ae30cc6588ca7193e3e8468c926717223b548ae8ed317e640c4935925d19624cd49338ed51c92312462f895505c6097c39084371a764c24771866b0a9a27d498d92a30f2e47146b98dc11b7a4ca493b90bf0a62292c78d8d85200d4c26935925d19624cd49338ed517e62e5468c928d1c92317c4aa80ef02c6097c7808d3b1ce64c2471d92ab23da00243cb8b431ece3bd472b8d631c7e3bbc8398de91ce64a3462491f91d5e3b2c1b8871b23e93b2e7399335263612349804eefa17e3bbc7578b99254940c68188bf3251a31244aa933524d6329c64f8ecb00123d9c7d88d45208e3a7c7db931b0e7e497a765d28d12aa058c9358ca7193e47b471d8e631fe64cac75750319ce640c4004879716863d9c8938ef51c7e3b2c82a8d4501524b549648d311a8e296499a8d3b11d21cfc85f931b14e64a7c5cc8fec9a8f3abc6a3928d18be3924658926b24ba3c0499a8bcd200a4aac5e48e2d12d6308402a90209a8f42fc6cf8d46a0632fcc9468c4924d6329c64f903120e6321c99a8c331bca393c6718f431a3a34c439f8cf519ee4a8c98d50319d5e4c5c71d90309a8f4cac8c652c9991a322422f8cd3117540c69958ff2a62f41cc727917f1ba2374c2c18d3108be334c98b53079b3e12348c652e9a0e64ba47de525fa6563aba951cb9520e634ec9518bf3251a36f47de925f1c764c1a951d0bf14e62e649518d5fa5164cc66ee93309ddf41cc658926b24ba3c049338ed5255637a47248eef0a52357a777d073196249ac92e8f01266a499c76a92ab1bd2323c644931b14e62e6477792a31c124a2c152925705323e9c718903d1b9637247fe816120624b226afc98d22ed4c269358ca7193e3fd47f987bb22a64b547558441025e4c6a802cc4918be4cd46de8371238a4c6c7158a6926124012974d073191a32246de8de71e8634c467a8cf725d222ea731cc4920e6370c6f28ce31e8613d4698905519ea398a7d0cead1a95365e839932d251a3f547248d3b17ae30cc5c88ed31b2e30cc69d8bd7266a39247ea8fa117223b4c959915d172a3464839932d1c6a4a346248c5f14b20b8c0b18cb124d649747808e150e5a19442638e7325aa4c6c5ce8b99181230446af8eaf254a42fc6de8fbd0f2e395c8e28e2b250e47ac6a392770be2292c8028fef1f8a25ac8078bc5228628026cbcd9718924be47d09073265a3c746f292971ce62e745cc8d5e9b2f3abc6cb8f59252e45fc6e885831cb5365e5d78c49186634ec5eb8b911da62e54839932d251a058c7398d9700123d9c7499055060e) (ReplayFast.packedGroup 6 0x1eec4828efc9ddf2e448af53299c763b743ea925f1d9631346f88c6d18e24ca47778ccf1f6d351e754915ea4bf2c0427492f89f6f42dc31a4ecb97323fa47ee8b7f0c462e543e34eef9c420c5c99492c51df94ca660c8caf12120e54687920ca5472e447cb530996fa3f564f7868f1a4d40c64f78d269f933bd46de8c4d10e246c25bed0791d822df2993c3cb21314c5e6d991109f73332466190b6a02b458c7548b7d97223cca954caff20e94ab61e590caa4e72f3c9884b7591622dd2915ce592456287c05b9043247a3e140304edda41630646598caf1a2a3b1c910920d1dba3c02790cd9123a143766c990dc9eaf0e647d350dd9efa43744ea4c91a0fe424c6528f269b2f39c48e98bb9177a35a438d8d71246a4292915cb7f1b3239648c3835522923dd491552f99a322eec7cb8e7d241a2b342b491869c9b2ee45de8d751ae2429295ace71250a058c8e94ea59c52090469c92eb9ae24baa86eca3121b94a166cc8c19182a30446049287231a12343828f9d228e2802816c7051d194c468a7866f22a632646844f2b9a2a0b8c3c48bfd1e363cac6d68f0f19be3432991cc05181a3c340ae8679250e46348efc48d1f393d060d38d32a66f30646548caf194248347638d1502c64cdc8c652eb96ce0f2c6b5909b0d9a2ff478d8db321cd4c966f59324a59f461c935c7ab231135363f58deb1e894b9e1aa914902ae306460a8b67231a1c148734e71a29e346491bd2371946454a91bcd191832305491b9152a3ff474c68a8c19182a41fc76a91ff24763c648aa5235a29e34643378c11181236b46d991eb246a3422960d2251d0d3e463f58f911aca4142742d2251d094ace7478f8118be2e7469052cda3f632c46468c89259a4acc9368955258234646aa52c1a5824abc68c92671ce231344f9866924e2344c97192e7267e0afc6a68e211a2d4ace96692b31a323552959d2c11ce24abc8fd92b324d6497469d8bd7186632c462f928d1722457476990bf1b7a49b468c926712aa4b3c6de92af189a49ac92e887125d646c47a08ed5224e4c6c1ca8d4ca59f49c41c785691a26379c967845f14d234c493b8f4300122d0c74991191ac6477c8fd85691a260e3c93680ef0faa2e545cc92af189a3964667932d26460b3c1c9815f20ce4b5498d8e31116217c47ed900116fe4c428efced523be47ec1c7926d01de34649358ca7193e36dc2f88ffd128a40b28efd31b23be3abc99a928496eb0c5c7ed527d97e23aaa942c1630faa396498091a117664ba640c8fdaa59f31346468c89238a46c43cb91271e864b3c11b532188be4712966d1fb24d6497465892cd2642382c974926d0faa317c5cf8c4d250a34646aa5285a51a4b0468c926717322e5473889f30cd22e049388d1310e24b8c9428ed503323f6c72a92f5057e49f48fd8b8124da1f540cc8fdb0cd2344c68c89f324e203bc0b193071b6e49fc75782531bca2dd4752803d200149f698d89d724fa419496484271a6249dc4db9281256a4b52982c88126094c8696691fb256649ac92e8d3b17ae30cc6589321258239c47269321258239c496692b31a764be46cb92cd258239c497c8b8124d6497465892671daa49b40cc87d5174d365e8ae90bf196249ac92e926d01de1f549338ed5033234645c08c5f17322e5462688711b7a46cc77d8d9724ee3d0498d8a4b1b6e3f6c6488fe716ea094a726cb9122ba3b4c85f8d1924ce49c41c785691a26379c62f8c4d1b7a4a347268c4d265a393c00487971d264714335845f1eae34c2726ced517e639348e2845f14d234c493b8b8123f60e3c2b48d1317e649b407787d51a323f6c7028f211b6e49ca790d31b1bce3d0c5a18d6322320024896928d24da25540b1858323be3abc99a918d23423a7c6c08e0d1c663c82928c00b1921477e6f392b31a76309c56e91de9c9b1e5c3d38de724da255468c8fbd1c763fcc7188db7266a4c6c7578add22ed3a9693689550faa06645f98d191702322c6468db71fb6499474f8ff31c0a094c7198e3b135e4b544828ea49e8321c46268dbd2362275c45f8dbb1c9a3d0297cd2b31a762e448ae92eb217d36ee71788bf1b7a399a975cdbd25d54c8668c8d54a59b47ec935925d196239cc9668e0b25d24c8468c8d54a643499c9608d191ce249b44f9866917021f549388d1318be2e645ca92e3251a4a947578de51c9e002477a8e9326424c6c6dd92f90bf641a44bf8ed69b773b540cc8f4d1fb6094c458928125aa49dc58584271b754c863ea8b81054649fc7a68252a5f338843e88fdb11624b52973d2e31e2e4b9c97a52e9a3f634ec5eb8c3322ce3b4c83b85e31ce14b369598d3b259a39cc9608e71170249ac92e8cb125d24be4990931b1ce64b047388b8124a247ec6458c8d1a3249b43ea92ad186634ec5eb8b911da649b45c08c8b19124aa445f8b7d1a26379c5758f111c9e002476690151c62379c0b18e7305f24a346988eaf1e6a2ebc7dc91a1176e4c5a956d271071e15a46898de7265a393c0048fb11fb6381445892ad25a94ba69338ed524da2fcc0cc87d525d14c5e10e8d8096fb49b468c928d1d5e36646d28e73170249ac6538c9f1c92454c5fa8eaaa64339cc9608e71170249ac92e8cb105464c8497c92c11ce20a8c7398b8124a2322c646926d0faa3f6c7a68e0516fa22c496a86b120c6065c4068f171cae))) (q (q (ReplayFast.packedGroup 6 0x4076626889520a21e7c5a58d9b1be22e745b5901d189a22546cd8d6d173a2dac6e28dd724c221c45348d3917763fb280ecfb9216e33446698ccf203a32946728c09182234646998e450f1234dc8418ed51dd64cac903501d992a225479f90fb161a0714339520782c6463269bcd2d194a3c9c83f4fed9fda49660bd810f230e49649094fed9a3219bc7388d0923a636cc726532998ae4a7c9948d2f185a398c5cc8fed184a350c69b8ba323ca2d9c77f8c25173a317c6598c6d195232bc6378c7119424acc72c8ea51ee6481c6f58def240240b490a83711be236f47208c4d0a9a422c3cf8b4b001e32548778e6521f6471485b8ee1223e333c2b58975209a40747e78aef234e02a449e86731a0e2d72903d1e5173a481c1b888e9242a40b490052079be231c46368dbd1c8231345ce8d21240e422c6a290511df23e94710835d09ea3bf489e8e6b1a92366490a8c4d1b7a37c4904920b18e631b46378c71184a44646b18e3f223a376c7cd90171c122a7471491dd18423e8c1358e3704ba3a648da8c81176e4cdc4b58e270d920aa468a8edd221249bc76a4d49972a352289ecc4d1be246cc3f790869fdb2d9c77f92b31fda2e8c6f38b9918be34bc6168e59173a4a8c6908dbd189a3a149608d591a861fac44a91e3245649848288b7d202a38ac438845f14d21e7c5a5800f03de28c46c98d3921e239948798e691ac6398475a913d1ae23e6c80b8ce31f7a3d0c7048ad7188238a4709887f1f8e3fc490a83cb1af93fb65b38eff25663dcc72c8b9918be34bc6168b9d254634846de8c4d1d0a4b046ac8d430fd622546a6926120a22df40078d6316aa3fb46f090dd20293fb65348d391ae238ac6ba8dbd1b4a3e6c7f68e090e762dc480a840714623df44ea815d21ae3c345fd8d1e97932f2482850219b323df476191d09c5b312c1ae8d4497933d9c6f3800919c5401672280211e9140b66cc91e51cfa058c816918ca4032f5c83c8ec11722457a69bcf8d16b22d7c69b508b8a9a3512903cc4d1b7a37c46598c7318da32bc6128ca10f3e2d2c00792071e6243ec8e290b90eb6422c900531fa63e00227f8c54d0e36417c7f88ccf1f9a280c4de8cc71c393f4666886d51fa12f362fe8c4120313fb66cc8dbd23ea3e6c7148e090e7640542038a311afb3df44ea815d21ae431c8088d7d1e354a7e8608b671dfe4ce674e91e5241e42fa74ed0791d5a2e448fb5329971a315c62f92b31cc64ca474e8ba31d493a765b38eff26524acc5d18b991cb2317c6978c2d173a4a8c9608dbd1ab2350c5aa91e316fa3a748f18b7d16fe2e746908b55189a36f46f38c1921ba405414c873b19c61e5c5a191c51ac638ac534902b1a7238a49754e9da42a05dc91590dd2029440e61b902a9d4b32cc6398c6d195e31c46508de7190e36f46268ecb1e86390484890932066440475291029c83313422f8cd325f332048da4ecb989a31cc6368c711942321c0048797168644e48e290b919a63a9663e920194d23fe2693c73b1ead4ab66b892ac97f72fec5b38a691a7207ac873522b9bce0a6439d8ce31de23e6a6ddcb7f16d621c45348d391ae20f2c956909915f63fa4484925fa3a639c28f1cc4d1b7a379c6438dc30d1e40c43d38e6b1dea3ee48e28b431dde117c7a1908e9cc708a4330907b20ee483c77f8d531e76398a994cba326522d9c77f8f732566478c5ce921518be348471d8b991cb234bc616925f173a485471d8c4d1b7630946de8aff16fe2e7490a817718be348472c922b15fe2dfc6ba8177184a2e745b58da50ad22c045df8d191b2e39c48e98163213e349c77a9323233148ae915920116fa1f1457d8deb0d1e441c8188f211dea405447e873b205235a46b890cb03d61f143ea8b6b1812474c6768ea51fa5480657f8b7f184a39649158fe925b6410c5be8f331c0a28a440c868f20623aa491883d521ee2ef4900525f9a864b049518f03173a2dac92f8edd0faa4be476552d7a41632cc68c926725ae48328e3cd79238d3bbe66a8cdb2111475666791d4a62f474c68a907f1832455460a8ed51e3232947934f03989a36ea97cd20b19662f5c83c8b911a324be4933915f241a36346cc8887151a3b0476a8f031df936ee43889d71b753b9e09682a121ed3a964438e70a3333f545be5323a31a2f749884d279ce2474c6268dbd11fa46c480b8a691bde34e491a8e4ca653317c959932916ce3dcc77f8c5f256630945d191e3173a34846938fc9261238bc57f8b7f1aea2d546128da516ce39646cc93231b7a31344388c0921ba4a148e2901502ba063c6f0873b219240ac8cc8ea49a4f30945b38f731dfe478c6938b9d16d62bfc5bf922b0ad24ad2693cb7d13de1a3c6938ef50d1e37ac47e8c4d13de349c7738dbd15fe2dfc8da91f51c5629a47148d391ae20f2c6b5909d0d9a3c6c5fe8c19262d4ca65ce8d2117462d9c77f8b9d16d634bc5cc8c2d1a864b047b98e5923c64a8c9948dbd189a21c48e287cb236e46c46f88fc9173a2dac9058cb318da32a46578c6f18e2328471d8d2f173230b46a192c117ae317c89c8bb719a6333c87d8eef1c420c5c83289b71df93bbe7778dbd189a21c48d89135236e38bc6978b99185a350c9608e1b20f239046cc8b991a5e30b46a18e9d258239f40b1902d2319390673e92671d82255476a8deb1dae38c47208e9f2672) (ReplayFast.packedGroup 6 0x317c6168f3f064e43dc704925b02f6341c4388ec51cb21dac6648c79169639a43cf8e6521e23134438863116ba3872762d2610c6233c46ec8dc91c3a3b1482f811f0832406477c8f3ca03b39645ce8d6d2566313444a9051182230245de879f21da3cc47b38b4b1b3638546f88d2116d6407470983f51fda3ee485b8cd119a6469c66b8ce519b63bbc69b8c831b82420c81f8d391dd638244d6825f1842244c81d51a79cb20fd47098f3f21f60c9c3ad90f7202a38248d34f57a42a3d5c5ed8bbb182a30649739189230e1eac94290e713a93d5e5ce92152566313444a9051169639a48568d9b20f23ab45b28b6b1eae31e45dd92e72312461c3d592b506ba21c493087ad1b8237d27abd2b3189a22548288e5d0a9207bc5a58d9b1be241e47568b65173a34845b5901d1c26302460892e71fda46248c38fb9216e1eac66992b5250a0d744388163248a3bac67890831a6d48d65be868f04ee366c6d28c4d173a2dac7b190511ba2377c6f68b4b238a40544388a69080e34e492c8bbd1ce248d485291d29fa73dcc7e982770cca30e461d8c3716fa2eec5de8bb918223d5c6cf8d6d1aea31346908a311efa27540ae90d721ca43348088e9b168238dc610917b1b5a465a8bdcd391a922d2c3cb86e90b5241541ae876522f641027abd0150532377499880090f2e2d0c1e38f67225a44d471f90551e3e3d5c81e872d2422372c6e491c508be1fbc37090fb024e2a3c82c916f22753f4e6168d2f17324a8c9608d43112a35649598c4d18be41440078e6b1fa62e746908c4d112a41445a58d491a7207bc7309331202a35b46ba8e591b3e28c47be89d502ba435c8728bbb177a2ee460890111d3643345a08dad232d3f4e5be868f23c1452e7428b7f22963dcc5df8bb9182a30647e98edd1fa630646088c0917722efc6168d2f17324a8c9608d5916fe39646ba8d43189a37c462f8b9d1a422dac8ba8edf13e634645dc8bbf177a2eec72c8d9f257e382462090d5079634e46a487972662469c80a50d59b3e2dfc72c8d6d1aea2e7490a90d502ba44148618f89219a28845f28bc12075435670b8b9d16d63df48c690151c622f8499893110012275c86a4edf96fa370c6f2868f23c21e9c7358fb916863d0c6718597210e2edc669909f1dbd45d660c8c1518122ee45df8bbd16fe39646b68d75189a37c483c8ead16ca45d45be8dc31bca1a3c8f091d90f4e39ac80a8d491686365469c8ce303d6165c8438bb719da44348518fe90fbe362a76ed09b219642740ae910d176e3b745be8dc31bca1a3c8f087a71cd642dc5a1859719c536ee13b8de51e8946168c68bdf219d34fe6cf8d6d1aea444c84e910d221e2f8c8544cb5835617ec0128cb519be339469b8d33210639148ad8eeb0f122b3476a8113231145ce6cf917316fe35d47c48be5219d45ce5bf8e591aea057457d918b231a20645f08fdb228e439c8518b3b22e53b7e76f8c90a1ab3b347e74fd3983230546088bb9177e2ef45dd8c2d1a5e2e6495192c11ab22dfc72c8d6d1aea2d546a190791d5a2d945ce8fd321aa30dc5de8c4d1be2317c5ce8d211a5e396495f8b7d1b8637942b29215079634e46e08a691a9246cc8db91b50f2e4cc47a18ce3239e165c69f50d5a136444c865909d21a2434c86a843102ba443476e8b7d0aca48548738be317ba2fc4887861d1b2a3ff48c283170a0e468c1024fd3985a34bc5cc92a3258235646a18c19182a30245dc8bbf177a2dfc6b68d75189a41e47568b6518be2e746908fd3185a34bc5cc92a3258235646a18c19182a30245dc8bbf177a31346f890791d5a2d9462f8b9d1a4239648ba8b7d1b8637942b292151b76389c1e58d391b8235248d991b7236a1e5c9988e4f1e86338c8e785790b2e368c6ed4fd3a19642740ae8afb221a3a647f48bb716fa38842b292151b760e547e98bdb17c6443c6ca9015266200243cb9127225e408a76ecd9f231a2f748734d3f9bb639046d152bf93e6346460c8c1517722efc5bf8e591aea41e47568b651b3e4afc4ea815d1f122f9487352bf989a2e745b58f7d231a40545f082991bba4cc49888797168621c48e28e3f1b923d5a811cd491bea1eb26d1cc8119aa330c678517596fe35b46ba8d9f1d32057488290c31f1243343e28a2117ca45d47f49007072a2f061e88bc09c4f30245dc8bbf16fe35b46ba8b9d16d61e6c7138da304be288434b881b23a644347ba90231ce1368e6f28d190cde306460a8c11181241e47568b65173a2dac8038d951b46405414c90cf15f63fa448483951ce2453c68491eb1936327495f8d3f1d91389e53983ff1ce23fa43ea91d29d332dfc72c8d6d1b3e462c40c90430eb22bec67690e717ca432a811d1750ece3fa287ece571bba33648178dcb1c023e9c85e8f3121fa02bc1e387fb204633f48c052099b2a16ec82e514b96fe35b46ba8da50cd2366c5dd8bbd230e0d542a388cd1eea452c6b590cd1fd22f9c6c54f53826e264c7a95041a0462574820517ba2f6160c67e917e9a9331346e08a69238944f66048c111dd549666cd9258a42330446048b9d16d6335c66f8ce519b634dc7d19083202a48447754ef999763e8a92dcd9b24b6461a683cd190cde2ef47388d0923a6058c8528bdf23192d764db905ea34f28c47be901121ae27527f6cd9b1ada31346e28dd724c221c45348fed1a71)) (q (ReplayFast.packedGroup 6 0xf84850d0e72141469e6de8e7324563df480a51cba17a326c8e54ba797020a8c5d34fed9b7a3cf477c4f099bc23c2277ccde71e853cf662680090f2e3d9c8e2866b1a8949f6673927d19ba164c7238c051c893c1e7dc8b4aa433300c90c50578fd636f48d891c51ece063c82b91d5987a3e6a98eca6926393ede6678fb723a93c2639d8f9aa60310949808e479c8e300c7845301981a3c1c9804c55a06a3154817527d884a1e24763930197aa34b47804e999d3241f45ff8f8096bb364c5ae532ba6564c048a9927ca5f337c46de8c4d25f12d765188d10a44f333c7abc4b91f9936fe6df8e0b0482383a7e9d28d1e754b96710858b25c94ace83f8bd117aa3c9c76492b29e6343ac7988fd2a03b31b46388df319a642da812cdf118da31c46698e41227237648df4cfd91023de297ec5df1be237046a492fd236e39043e590fb19fa40927bbce4f1e863dda894cc6f1dea3b148944cc1a00e297c82e4ec39686358c71f902b1b92349a8e8cbd1262149ae203926b23a1408681087ab080e3df476191889c3323f48fa50f7989a21c498e4bef8d1e45e298ecdbd263a46ca743cb9d1f823482960d2c116c63a1a5f4cd7507964bac8a28be917de428a877cf31207a0c648778f3121ee40f46608e18a35f3f045ce8d20a1e3316c62c92c11a853b663478ec4a10341fc8408ed92567326475552d99cb21f5456692d8a653388448292e49847308c5eb4b65995634da5ffcb9d1f82348274cc2290cc241ec74c8b27112e3ab483c8eff1aa63cea74ccba31d3143365bf81370bc6410a96dcb7f25b52fe65fc8bff21993a665c68e989ca3312c2a6873f1ca23f2a6dccb4319c544a66378c251dea44a46dc91e09d8b3794762514b977a4332723cd150b2610947638e47210633846738c0b1dd53c262c98f089d333a6477f8b6718ae398a74ccc571d32452c8f28bd7173a2dac9058cb318e631b46578c6f18e2309483c8ead16ca317c6908b992652382c69792b31cb2398c5ca8c4d20ea2e445dd8bbd177e346473e926722be1f5412f816311b61cc456680ef1d52493c8b190f11a0e3b046ef91191ee6366c7d5817b231248341ae887126661cfc8d79214a1e330b46128d431d5a2d947058d2f1f1a188c8788d9f245143c676090f10cd244647b950f1989a37c49058cb318da32bc6388e0b18be3eac7ee8f731c4237947d790b719a6333c85e8ed50ece02b49068efd10e211ac4db8e5520c946be6268e3b24b221c46f88e0b235e38ec5b98b7916ee081471992b51daa333c87851af9ef240ec69c8d7325fa352472091b50512209424c87cb19e246bc9228fa6a1e33edc83652b59276290c8004d079b3e48a2927cd95078a493a8b9c87126653b1676291e09d33315c8a591e517ae41e47568b65173a4ca462f92b31cb2398c6f88c4d17222efc5dc8c09182a39f48af8e9922e6341c8f28bd71722457c7548e7d02c62ee45de8d6d1aea2e7469090791c1644648b18d951efa42947608de51d964ad469c4d079ee62dac68c817b241a21c41ae8d9b1776479473e8acd231238ec5de8d6d1aea2ee48528ea902c6097c6268c6f1a4241e468390f12319341e7608d0726661cfc90a925920762d0461092b5203a34e2683cb6b1a3248344388bbd1ada35d48f28e7d177242946c78c4d1be231cc63691631bbe341c6d98e8c9a0f34e46e08d06a2e735b46ba8b59185a30946a18c1918da31c47568b651c1634bc7c68b7f0cd2427c84c8f73176e45cc85b8f571d813a668f28e7d159a058c12f8bd71722457c60a8bb9177e2eec9598c4d1be241e47568b6518be396474c92271d5231346b68c6f173a348483c8e0b2232458c6ca8f7d1d8237947658d39246a48544409006a44f3dcc6cd91869d332b340b18d7516b230b46128d43183231b46388ead16ca382c6978f8d16fe3a647d5909f1d823dcc5db8de5244d41be0b18bb9177a35b46ba8d9f231a43c4852505fa2f23b1619b8ed6a03b0a2497e53339a8a3d449998b4a9a0f376c8d952599c52220497e8d38a1e32f7c74652b59b663a327abcde51f5d48d62a692349d9731346f88cb318da32bc6388dc114d23b2c8198e411e86424291acde50e7e3d4288ccc7318de309414c8ddd26622d0c88c8e3f1fa73e8c7d380c1235d452e62b90791d5a2d945cc93291a5e30b49598e591cc64a8c6f88c4d258235646a18d751ada452c6168d2f17324a8c9608d431ab24acc62690791d5a2d945ce8c5f1cb222547e98c2d1a5e2e6495192c11a8622546ac8d6d1aea4acc62f8b9d1a42396491a8c2d1a5e2e6495192c11a8622546ac92b3173a317c7ab8665242a366c6d28d6d1aea313483c8ead16ca2e746908b6b17762ef460a8c1925ce46248c387ab250a4ad44ea815d06ba21c48669055169647146e08d391b66439a7abcd9b20f23ab45b28c5f173a3d5c9598c4d112a366c6d28d6d1aea317c5ce8d2116d634645dd90f11ba249844388a691a724964683914f1932454a878ce5918be2e746b692b3189a2254828800f1dc2153488e8b4b1cd21e7c73290f11e6235d45b58e0b185a407463c8cc90b2e1dac34992111d8a1b543d689bd10e2117c5348e1d21f604b482f8fcf203622e43bb906e9d8b3964349876b0b2e332463c8bbb0a9a313444a9051001e3b845a58e690f3e39948788f3121d607bc6cd8da51c16) (ReplayFast.packedGroup 6 0x39e67c58e73189a36f45ce8b6b170635d45ad8c19177e2ee46048c11182a474c7388be91a7229a46a491b70f2e3ef48508bf316ca4c5a973cf731aae21c47e491b7236240cc8798e930a924c24739887105462e745b58b831b323e2c8698f9f176e2fcc5dd91ff25ce462446a8e3b1cf13a26012908c9e8f3bd47a38e89004a44ea5e6cb5b1f16439a91ecce3224b00245a18ef51e8e3a240129124a1a736645aa84e9174e1d643e290d3220a441c91e9187042a460a6abcb9d16d6355c2e082a317063fa43e28afb220e432c6c18bbb230d4aee1208d39255a2bec3178ba715c23fa25b2c1871dd6420c5b2923b21f53e2e2e08b8317ea3e2a5f4cb831ae217c42988be8a21b30b46979291258235645ad8eff1ce631346de8c5f173a348474c8d4302ee44346e98d8d1bd6379c5be8f73262a34e4870815d231a38c495d887113ae22fc8d98d631dc22f3295dcb9d16d64aec2b4925ea21b30b469792912582350c0bb8d5916b63bfc7398b9d16d6317c74c910d263a3dcc6ab92ba979b2f3465b5315989a36f453493151d054aee6d28e73170635d495d8da51ce62e0c6ba87c515f6441c5df8f8905fe432c6c18bbb230d4aee7f48b3d0bce429c5dd91871b064aec84e50a786aa2efc5da531d9ce605dc70d8b9d1a423ccc98e8b831ae235ac8a2909b02ee39cc6de8d7516b6478c9158b7d202a364c60c8bbf177a2ee460a90a721462f8c873531d989a4c72862cda51b7a37c45c18d751c3643148f68efd1dce1cec5de9015238e364485c91f51b1e35a40058d711ad6429a862cafb21c23cbc69c50e19706002c6b890ca9f0b36f45ce8e0b17062d6c5aa8d991776302460a8c1921ba3e1480a8de10e760e648f68efd1ea6485415185c125ce3fa48c48569250a27540ae90e1218a43249568bed2336476a7a9c1771dce281c7cd51ed824a47b2610cde71b7a37c45ce8d2116d62e0c6108de71b7a2e746908e0b17062d547a99215054617048a38b751fb6306477e8e0521ba405439d839924560a649988c3b00121e5c5a18f17225a44c47d891331ac638fc8908f1f1c4640ac693903d242238a46e590911fd638ac04592eb1a713fae8e28c7718fe19cc8e086b10b6e19d42bc8feb23560c948304c2196fa370c4f7868f232a47648bc8ad7187a31043d383d51cd63bd461091c71cca43cc5a188fd1dde42247de8ce323ea2364679887f1c52423c8e58cc7194638946df8eb91ad23f1c50985c11eda3bf45ba826b00c245047fd51479aea2d6c3e28afb00c244148658d871b063c348c68705182a451a7a9cdbd1c162d540bb922b21ba4052866cb5521b9355e2b4925ea62f30546088c09262e33846558eeb1aad3dd66d28b831aea2fcc4438f890a8e463a886c8bf21ed4b6e27492daa39f264c27491869f0b2e0c5ad875919da2fd4873531d9a7235a498e4f339bce31342e0800b242a34e46b4817726394a469518eff1cc62d9a74ecb5716b63bfc74e8e371d0a4a445ad8eff1d3a2d5c71b8e8520f23ccc7718e989e673ccc7c28b5b1dfe3a745ab8e371d0a2e748874f859d8231746168d2f1c6e4b046a18d6d16b63a645c18d7517762efc5dc8f85183230545dc8bbf173a35b45c18d7516b6473c84e910d17ea44427c2cf730cd23eac1aa8f751f093cce6168d2f1c6e4b046a18c5f16b63bfc5ce8d6d1d322e0c68c8c5d1e6643342f18f5315f601847b990cb227e17049049215202a442c5be856523b14a4662e8b5b1dfe41e49488e9921ca3b046168d2f1c6e4b046a18b9d1ada39cc66d91d317722efc5c88c4d16d63a645c18d7516b62d5481f8fe91fb619a44f98f731ce2473c438909d2136443486d8bf317ea46748ff8e1f11aa2bac97a8e55164a324a858c5c11ad5336e66d8e98a5233a645ad8eff21ca39cc6168d2f1c6e4b046a18b9d18be31747998b7d0bc61a3c9488dc3189a37c46908d6d17062bec03090cb227e385c2e0800b2412485469c90150aca29a46e08ddf22f21e9c77a90b11cae3ee477790bd1c0240ba824c7a71cd63bd47dc8eef21254a4634785e31ce635b45ad8eff1d322e0c6ba8ba72522410c82492150bce38145d68ba9213a35ac92d86971ee6482482e8ed9202a35fc1ea8299221a32545d88282a05f40bc81a86771dc9439666b8e729f0b2ed46b583c11fd1473e6f28bbd1be2370c62f8d211a5e170400583e1242a34e42b28ed91b8247643d383d51cd63bd477791cf2476424c70090b8a21f367c62f8d2116d62d6c74c8b831aea2ef45df8bb9182a30648e98d3f0b82002c1f092151a72443c7c289f31ce203f421390a1176e2fcc1e091ff1fb62b1c4588efd21ca2bac813864b1d2649027c2cfe920860f0440c90a31f0a462a887cc19182a2ee45de8d9f1ada35d45ad87c515f644148c2910ea217377414c83991a422e0c6b690cd15f6432c0058d391b82170490a83e11c2e018489f90c50f8a442c88491050eb2438c87090df026e178c5b58b551b3e462c8c68f5b198241741568e311c5230845e18e09175622a479c8b831426025c7fb900d17da2fcc7fa849b04f93ce698880fd1e7200243cb912d1d9a43f480f8c351e3d38de5ad8eff25453a6e7718e98a1cb19a47b9503f97722efc5c18d75167a179c8a290a299b72e0c57d8ced05fe432a66bcb831aea2d6c5de8bbf1772305460c8d3f05fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48545ab8d1925023a146248df116d62e0c6ba8acd02c644f45ad8eff173a3a6474e92bd242a30b46978e372582350c8038ced16f944f67b98da51b3646140bd8bbb177e3024608909f227a366c6d28b6b1e324c8a89ecb7d196b370c332889520a22d2c00781ef1cd61a3c8d68fb9196a3a42940cd6d1f0241f46168d2f1c6e4b046a18b5b1dfe2e0c3ea92811a72426489e8f8120fa4a0469c8d6d170642641f08e17257a2d6c77f8b9d16d630b46978e372582350c6ba81630faa47b45bd8efd246227cc3348f73177e2ee484f83c11fb62064988842716164a545be85651db23ba480d513d9ce6439459e8d4916fa1e9c76c8f730cd23fa25bdcb831aea1f548218fe9078222945bd4e9d9d3a3a1c7c0907d185a34bc9488d37a5823562973cb830b824b9a8ebc2770d1e37948eb4e9d9d3a41f45ff8f80a4df2fcc407926e9f0f2fcc246926f1f0e46326fbcdf722d94b9e9738f7c9dd74b046a14d6b9f963a260078e5d1cd63a440d58e88a16335b45c190b09d3b2e8c74c8e9d185a34bc94892c11a8635ac77587eb1ce6312c5ce8b6b1cc6317c5c18df11b7a22549308f3d20a238ac335887106ee29a4275845f0f3e003c7b38c9521da358c7708f0921ea320c61f90fb1a6e44f48414c3f9992331404a50f5a1ea43cc7328c951a4234e46f38fbd202e3e6c7148c3f15ae31047e390611e5243ec6528d2d1dde4bac63a921508ce3f3c0488ea09e53332466284669dd71c8421b8ebb16b63af4330907b1e762c9c94f8e9d1ad639cc6168d2f25224b046a18eff1d323bac6258dbb19ae2df2775cf73182a366c74e8c2d1a5e4a449608d4316b63bfc6b588951be239cc6258b9d16d63a6468c8cd716fa09dc7758f451ba24984438845f1e5249cc0bd8e73189622547758f7516d539d66cd918aa62f37648e24eeb998a33246e1868f1f7215dc2334f7598222efc5dd8e731eea3bac98b8e818d1e09dc44a8c4b0e5a3a0473a914d0f3e3a441588f3e9dd736945c18d7519be34dc8418eeb17922fdc8539190a4e749cc8a790a3246535ae6b58b5b1dfe3a746168d2f25224b046a18c9117f22df25e4c3a10bea3baa86bc5c11b7a1fac5c18de721ae17046de8c490fd62e0c44a8bc920a24984709800f0cd6358c8d38dbb16f9435e840800f03de358c7358e611f36338c61f8e131ec23b8c5be91a79bce36f47cd8e091e1240548d389d502ba435c8658a311b2635ec808501398921fac6f390131bce36f462487eb0a9a03a444a905124c22d2c00781ef2166358c7308f2f1f7a33dc64b5013a026420482b8cf71696003c8598d6323ea3cbc45f8ee3192d32466248d4c97f336f46248b5b1dfe2fe28a5cd991b7a1e7c5a5800f238a358c78490151efa40840ae90e11a7203f4045909d214643ea5fcc7eb1c162d5444a9051001e358c78490dd202948f66f2923ca29b39ac0078cd9912a3f2a851cca51d7142766518eb8a00f31246dd4d6b8e4210dc75d8b5b1d7a198483d8f3b164e4a7c6b58d6d18be3bfc5ce8d2116d630b469792912582350c74c8b831aea3a748038c49213a35b45ce8b8319da48542e0909b183230545e6509d9b762df2803cf731b4a366c0bd8bbb177e30246088c151832474c7388f1916fa401c90a85c1228a42748518bf52221420644a9052a00f09dc6e18c491be203a46a28b4b001e07bc7dc8e6b200e1a3c7485007931a32d278ccc19182a2efc5de8c4917062d6c69f85c10016225490a8d390cca370407e926099db31245c18b5b0cca33b26b5cd6d18be2d6c77f8b9d1a422dac6168d2f25224b046a18e9917063a7468c8c491ad648542e090cb0a8e46147b98f191ada2e0c2e090cb103605742c98d9f1f164a1c7be9307200e40548408e2914e622046ee8cd926213c666dd8b7c99b334e407e8dc1236646d477d8e6119b2393c2bc8aeb0e963ca478c914d1806456a6b5cb5b1dfe35b474c8b831aea35ac6248dbb24762df26b5cf731b4a366c8c2815706aa151c6b58bf91e1a0f8487351859b362eec8c351499ada35d45ad83550a8e45245fc8f0d230a452a91dc66518922e0c5ad8ced977a2efc5dc8c15183234fc1f092ad202a3df487389d4a55b225498f93309d3b2e3474e50638b824bbc8a28060a5cf432c0ae4e9d9d3a41f47438f809fa73f4c5934f539bc21cec7a950db9ce62e0c5aa90431fd2049459e919d21b6426a74ecba3185a34bc94892c11ab22d5c7428e9d25ce30b469792912582356474e8b5b1dfe317c7318b571d0a350c68c8e9920c63b8c74c506398423dcc6de8df1173a34845b58b831f0a2df46e18deb13de1a3c8bc87a707aa39ac77a90af1cca23f477790c5242a0a8c83185c11b4a2dac5c18d750f8a2bec88392ad1e1a432c69c8d8319da2edc5fa8bbb182a474c91d91891e02324471d8e01011646fa831d2db23da3fa47ed8f9f1dfa15a47028bf317ea465498b923b1882474c3588e231ce21f4483152e7a52230b469792c11ab22d6c77f8e73189a36f47318b9d1a86317c74c910d242a4b9c1518e73173a34847058b831c2a379c8f18b7d1cf230dc8508e2f257643da850cf8b189a36f45b58b831aea2d6c5df8bb91812304460a8c1923a642847388bf317d24c5c69c8a691a9246dc3cb8b651f7939e66f38e15054639cc6268dbd1c162e0c73c8e2f10e246cc6b192bb2055) (ReplayFast.packedGroup 6 0x30b46978e871c6e4b046a18b5b1dfe2e0c7e98f7f19ce443c94f8dbd1bce3be40048b4322623ec471f8e2317da3be45a18e3f1bce160c2e08b9d16d62e0c6ba8cdd19ce1d643e28afb220a432c86692871b0e40547868bcd07321cec81e8c032566049c8ad908297db47b47ed8efd1c0a24f486e9015073248ac39d903d1876340c7b6514596fa1a3c6f29145253e3be46779030a28b39cc2e082a316d62e0c6b690cb228a418c57d8ae50a7627cc8f68bed1dfa19b48e98bb717e62fd473891ff0fa23cd274dce991d0e3e0466d8eed20fa30b4697907b1c6e4b046a18b5b1dfe2e747e98d191d364a7c6ab92511a7233ac7b98d490f4e305489e93089aaf3a1c83d8f8120fa2d6c77f8fd31d364a7c6de8c4d19b63bb46168d2f1c6e4b046a18e991aae3b8c74c4d5799d63dcc6ab8fc910e240cc19e8f5523320a8c5ce8b6b17063e2c8698f9f17e647fa675cceb1b7a31342e08b8319d2478c5be8ef91f161e5c6a491c51a7238ac6b8911300ee2ff460c90a89d373a647438f8119b63bb42e0907d185a34bc83d8e372582350c5ad8eff170635b4865838915f63a6c8728b7d25de1a3c15185831bca338c00487971dea352476b8d391c6222047fe52ef9ee619a49774cdba0f63e0483e8e8716b63bfc5ce8b6b185a34bc71b92c11a863a647e98cdb0faa058c56692511a723bc474c8e8719b6494469c8f8120fa30b46978e372582350c7e98b7b19b63a1c74c8b831aea356417f8bbf1772427a5bdd315253d3bc67398ef102c61f546168d2f1c6e4b046a18b5b1dfe2e0c6ba8ce519ce35645bd86691ee6160c5df8bb9247a427c5be83c125d24a52778d29f02ee3bc46cb8f729de3379c7978ef11df1336e7c0907d185a34bc83d8ceb1d0e38dc9608d4316b63bfc7e98ce519ce3a6466d8e73176a4a7c0bb91251d0e3e0483e8b8d16b63bfc7e98cdb176a4a7c6de8c2d1a5e38dc9608d4302ee39cc7318e991f0a3dcc91590cd202944965be8dc30d1e37ac89290311e8e3dcc3d383d511fa43125dad07b1d0e2d6c77f8b9d16d630b46978e372582350c68c8e99221e2df48e98bb519ca339c2c1923c976b3dcc3348bb4a21f3a1c7398b9d221d336e7c0907d20f633ac7e98e9919b64a7c771910ca24b37ac6728ce7224a3be266dcf8120fa2e447438d6d20f62d6c77f8c2d1a5e38dc9608d431d323b8c8728b7d19b6436c6728ce70b0648f286dd0db1ee541ee62b907a998337647cd50219b3e35b45aa817b2042330482e9187170e02dc93989dea52337fc8b64f27942615a47f450db9ada19a486d50a98b822e0c5ad91132151427646a8fbaa3a342748e84dd79b9e375c8f45273a20a39d28ebc19323ad40de5dc8bbf170635d484f8bf51ada2ef48528163183230546048b5b24a2463487380ab206d2ed65dc8bbf17762e0c6ba8fab06aa2ed45fa92369a7f306460a8bb9177e2ef45b58b8316b634fc1f09236a3a3474493952379832305483f92371d56326464d8c9d1e023c9a6accd6d2131418e5c19062a0f73a1c5d1907a9d0f3a1c7c0907d185a34bc6ac929125813fde1358ff699db2e0c676528197ea427a83dcbff20f54c566a4818f02ee4c546e98f2e9ad715346b54e9d9636289c85d52a797e64a9a83dcc151f0241f45ad8eff173a2dac6168d2f1c6e4b046a18721086e3aec75e866120f63cec5938e6318be3a645c18e9d159a3464940929f1b7a4c8462487eb21463e0483e8b5b1d323bfc5ce8c2d1a5e38dc9608d430e4210dc75d8ebd0cc241ec79d8b2725024a7c99090d71ee61fac6248b6b18be346444a8d4d20a2452c5be50a39ce622546a68f3d20a249845be879f001e3d9c715866b10e20ddc53484eb08be32548768d631dc23c2480a8d93214636f46f890f4a1473dcc6418c3f211e428c80987ab17764622809cd931776461a86bd0d720264852990cf8120fa2e345ad8eff0e4210dc75d8ebd0cc241ec79d8b2725024a7c6de8df1185a34bc71b92c11a862e7462f8b571d3a346474c8e8526423e0483e8e3716ae3a145ad8eff0e4210dc75d8ebd0cc241ec79d8b2725024a7c6de8b9d16d630b469792c11a86398c74c8b831d3a2b3439881630faa34646108f731ea648541518fdb24ca3fa45dd8d7b1b0615a48c49285232a2df2990ce73189a4c847398b9d18be2e0c6ba8b5b16aa215c0b187d51c2a379c79991e316fa494498e90991a7248546c38d831a920a8c5d38f8b1de646343cb8fdb1fd22f6488890a9219e12347de8141163e2efc88a80d91c762b84608919d14de070c8d28ffb06623f5a7fdca5901de3fec19d9002a6433dcc89e8b7d1b8637ac34790310f4e4c84824513d9aea2e0c6d28ef316d62d6c56681631b3244f42b48bbb177e30246089189213e38ec5f98bf517b24c440c48f031f3a4a1c90a5195977620648ca8e090e76404480a4f53959a058c3ea8d9782ee386c6de8d751b2e2e0c90d8f7d23da383480a8f531df9365e5be8deb232a1a3c39d9031202a3bd47908d9111fa15a48fa88bf1b2d33b61518fe8a00f360c8c3513d9b322eec8c34c219f0241f462f8d2f185a3b8c61052819f0241f45ce8c2d1a5e38dc9608d431d322d5c74e8d19257a48549408e851892199489e8e730a9a22547e58b4b1a92494469c513d9f0241f46168d2f1c6e4b046a18b5b1dfe2e7474c8e9d257a)) (q (ReplayFast.packedGroup 6 0x15346d28d9f175e31249058cb3195232846c88163159a463468c922122a63c04755832917be2eec5de8c0918223e0c7d590a523d638ec3d58d73241a21c42998e669b2339f48f24c55972a2e6462a81631a0e41bc3e34c559cfa47926a3d1631722351a88dcdc114d23b2c17691b31ba6446c77d8c549a8336446a04b57973a315c5ab4bcd9b262f325abcb5716d63a1c6158c251a86354c6178e9918be34847c0907d1dfe398c5cc8b9525061f1c5c091290faa483c6de8f2718ba317c66d8e151b7a382c46d87d51702317c6908b9f16d64794637862323da3d348218efd1c42284c1518199242a3ebc6f38dbd1be230646398c6d195232bc6388ca11d8e343c3588fb517a23c1468488bf15d63c446338fbc9f6b47946598c6f25363ef40048ef51d263b148348fb524013ebe9068faf240206e45c88ae1046a43445dd8bbf1822468c1024f279ee63c9c9608b810faa3c9c0b191e516d631bc7a682a3242a346490688bf1eee48046f5905f15ba3bd470c52c19ce631345dd8bbf1a32483443891c5236e01a42bb92c118ba39cc6f88c5f196631b46578c6f18e238147208f6508ce341487d52c19fb60a8c9609214a41f44a45668e87185630946a18c2f16fa3ab444b8b2718be34847c0907d1cc64a0c6a9929f241e3dcc6cd86691776461a7bbcd9924514b0656685e71e06360471d91889f5f22fc7058add1c1d44a67438c5f1a423e0483e8d531dfe39f48f24cdb9d4a39ca5bece871aa641e477f907d1f023f04690520f9d322d5c7438b6b1aa6317c62e8d211f0241f477f8b99172a483c3e38e7b16fa2e048f28cdb0faa058c7a68d07142648048948de500123ebc7bb92c099b739f48f24b7d9ce631345be81630faa2e048f28bd719b6457c754901d223248048b18d9f17992df673e91e4979b24a48c54cdb8bc608ac8214f7798ba317c6598caf1eed2d5e5ab907d17fe3e025abce871aa63bfc74c8b831aea47945df8bb91cfa427c5fa8e8c98cf319c17c80fd00121e5c5a19139217231f47fc52c19a32483280eccb3195e37947d7901d2252423c0048f429d0f2ffc743526b9b2249aa743cc571d0d41ee83c8ec1247d3a1e7c0907d1d0e2d6c83d8eff185a34bc71b92c11a862d5c66d8e85179a2df46dd8f731fa6353494f8d9b1ada2e7474c8b8319ca33746738d1924ca3a1c83d8c1d1969499690a92650b263e0483e8b5b185a34bc71b92c11a8636ec7b98277112a31245ce8b6b20fe35b485883550d9a46147a28c1902f637446f68c09182a474c8aa926122c24744715915b01fa3eb26a6cc491a993eb67d68d38996b2d6c6168d2f1c6e4b046a18dbb1ee62eec6248df1173a2dac6048cb4979b41ec7c0907d1d0e38dc5ab8cdb1d0a2f346168d2f2582350c44a8e7316b63bfc6248fd31efe3e2c86e8f8120fa3a1c71b8b5719b63a145e68e731f1630b469792c11a862d6c77f8b9d1d322e0c68c8d9f229235b4624923b255a3bb49739014a2933dcc6d28bbb229234fc8c450dda53e36f4828800f1ac63c2486e90149a7f34fc81b91d29f1741f46168d2f20f63a1c71b92c11a862d6c77f8b9d1d322e0c7e98c1d1a321fac3328c39186e4a7c7768d6d2162367c2e0926525ce3e2c865869706aa06242c9901502ba1d6c9439295016e40845b581271e9248da810ce431ee6346c8c490211832426a721d3311bba390a93fcd631e1136c62588db0979b3a1c83d8f8120fa2d6c77f8e3716ae336c7428c49185a34bc9608d43173a3a645c18fd319ca339c5e692511a723704534889517d24a7c93f92150cca4c545be868f1ad52fa662487eb24c12f36743907b1f0241f45ad8eff1c6e2d5c66d8e85189230b469792c11a863f4c6728ce71a323a645e6907b1f0241f47438e3716ae336c7428b5b185a34bc9608d43112a31245ce8b6b1fa6398c68c8e99262a3bb45f48e9919ae3a1a5f4d29f0fd636f47f692611ee621c45348da51a723e2c5f49310979b2df45e68f81189241f46168d2f1c6e4b046a18b5b112a09dc3478d6b1dda36ec7b98593173a2dac6b690b10d2e1b347a290511ba237b45a591c51a9238ac4388d391f5a22047a490e124252f366a6929ea1c305ec8e84dbb989236ea98ad07b1f0241f47438e3716ae336c7428b5b185a34bc9608d43112a31247e98ce519ce3a64332854d1f962d2c00781ef1cba358c77093151d0e335c74c5315a53e36f47f691c5262a3dcc1bb8d391b3243840ae918d1c623f3c62083271f3642346e98fd0a13717045c190cb213605745e69287231a300c8ef4cdba0f63e0483e8e8716b63bfc5ce8b6b185a34bc71b92c11a863a645c18fd319ca33746738cdb1dda0a8c74d8e731af6164c8a28f731776418c7c0907d1d0e2d6c74c8fd319b63bb474d8e731af645147b98c2d1a5e38dc9608d431dfe2e347318f85221e4a7a831cb7d0d1e418c94f90311d2e0cf467684e90ad230647cf8bb717ee2fcc5fa8e4523fe30547808e71059e29d48338ec9074e3aaa676c5c1170633b43e28afb220e401c86550639ada19a48314d7b854630b46978e372582350c5ad8eff17061f540b1873124ca49fc7ed8d731af6360c94f8819232a462c5be51459d363e0466d8eed20fa30b4697907b1d0e38dc9608d4316b63bfc5ce8fd31d3245142c98e9b20f6160c7398e991f02336c77682a320fa) (ReplayFast.packedGroup 6 0x3b22785cf0b251a3cea5b5cb9d16d52d7e5af8b5915fe2d8c6ad4f0b9a323c2a657cf0b183232bc7634f0b98663c2c74350af99a2326c6268c5b215e39a43d682370d5e387294fcd51253e35447428b7f1aea3a1c5df8bb91a3248e48e98d59213e2f94695529f95fe43c269bcc2d1a5e34da7e9cebb1fa63964743929f173249f294fcd3d253e430483e8b671d7a4ce47a5927b217e3544742922517223b4c9808ead02c6346473d8b7f1efa4a2c99887971a923ecc6b8909903d634aa93dd28d1e7649ea7cbce87172234647cb922f1d7a3d2a93ed27d1cb23a1c5c8907502c64c0283acd0720e949f6743927d02c64c0293ecd6d1b3e2ebc743918d26022ef45dc8d19214a2f7c695501fa03e278480c5301a6023c8c8a98d2b194632945e78bd11d92474c78050759a522bfc9468f3b22ba41dc5ca9074a60349f49804bffa3a648e26a9ce8720f23bfc68c922e9ee33dc48a88c991e093a1e5ce8c571d0d3da67b486729d0f3a1c6a98bff1dfe41f47c08fc11a412ffe5ff8f8120fa2df45ab8e871aa631cc6368c6f18e237c46de8c491e5e485475291e51ee640b49008deb1ec223a47ae87a71dea42cc8e290b7217223f467c901708961bd464b51e596ae3a947398f2f242a3a1c8f28bd718ba2df46248dbd1be2317c5b58cb318e631b46548caf18de31c46128ca11d32379c8fc92012416058c7be8d4726620a64004879716863c5c749912d226a44e48e290b91ac638fc67c8c7d1f46472485e91bd1f52340467d844b0ce641a41ac9016a41747945eb8dbd1be2482c60c8cb318da31c42c98e4724423c0498c8da11b263d246a3933100121e5c89c8c7d23894c66659920b1832391c9108f010b26379c6de8df118e631b46388ca1263238ec7de80090f2e3c5c89c91c5217231f467c91bd1e92391407e8b17266d4c6668a8593263237c46398c6d18e200243cb9139238a42e45db8c7d19f238ac6c78f491c8a369c9435319a6323b544078f869d4b3cbc90a8e8723ca2f5c5ca8b7d16ae2ffc7c0907d18be2e645b58c191aa631b46548caf18de31c46508e991d4a3dcc98592011b3246e46f08d471cfa058c8c68bcd091a1c143e38eab24a2454c69c8d0f14d2333c97c4e7d9cfa47928dccd9918ba31246de8df118be30646598c7318da32a46578c71194246e40b1918d1c6212343828eab22a6343c667872d1c824be485b90871d4643ec53486351bb63eec4418ff8a37339f48f24f2f96fa2d5c6248dbd1be23a1c6368c6f18e2328474c83711e5e3d847ae91e723713cbe5ff8f8120fa2df45b58b571d0e47945eb8d5324023cbc0b18acd1a462d5c5be83711b7a3a1c6368c7118aa3a62691ce731a463dcc6b28de11efa351a6b2cd991aca2eec68c8f83230e1eac90651b98f4e39ac26391c5216e33e48dc4d6586e231246de8d6498ab31246f8908b1696471402690b69d4b31747524f2f9d0e39f48f24d6581d222fc6a28d65202d348e7398371189236f46f88c7318da31c46128ca11bce348c67180090f2e2d0c89c91c52172358c67c8c7d1e5e3fe291acc4924692df662b8b7c9f273e4c83652b1842e278c8004f6386ba41525becb7d1d5a225c5938f63253e317c9584f639ec62b345ab8c551d0e2dac9058d5319663a6462f8c491a423e0483e8eff204a47945eb8c5d172a2e6462f8d211892097c6378de5246a485495e87c71d9647945eb8d952232351a765cecb23ca2f5c5ca8b99257a1f1c3988bbb177a493c88c8d469d9739cc76591191a72351c1e28cfca04b3dcc68c92211e0240946cd8c491be22b346368c6f18e21cfc8c9873f23ca2f5c5ca8b9918922b343988c6f17762ef47d5817b241a03a49998f5101fa377c69c8d4724a2493c3e351939ce615348b9920d02f62eec8c98e3b1f6e4b5a812d215204a47945eb8b9517324af43e38d9b18922554566873104be482c6598c73195231bc6128ca117762ef45df92671f564624927817b1c76351c9068ddf1dfa49645bb8f79207634e46b980fd238a46dc5a58f3109ea4152812ce73204a3124539920d06ba4bf2812cbbb1f5605ec9068871159a2eec6599267182230246cd91891c7640947228d33256a37446f6903323d60cf40898f551da94ad6659926723ca2f5c5ca8b99257a1f1c4aa80ef04be31b46378c71256a2dcc6a383c51ef240ec69c8d891d1a35245fa81cb1fc61e9c6b352b590e237c41ea823b236e3a8c76b8f551ae62edc7188ed52076203c74f8b7925692dce6398c6f184a1d6c7984b779c7603bc46d8b7716e62de410292b51c663b5469a8e31200213647ff4d359bbe34d277ece2104b6214477e92891da93d8e7438b6b241630646598e472442474c78052fd9c5e317462f8cb318da32bc6388e2911024bf469c5173989245ca91acde50e7e48d47628f631ce639ac27a8db898ab315c9008ba318aa48545be8ead112e2c9c7438d5318be34847c0907d1dfe4a7c6cf8d9102c646343828e8c9b2339f48f252019d0e47946a9920118be4ac477f4c5598aa41f45ff8f8098ab2df47568897164e2d5c74391e51aa6317c77f929f1a42480462a8b571d0e354c77f8c4923ca2f5c5ca8b9918be3a646c881632236058c5ca8b991a0e41bc3e3511b9ce6446c88c8d3924a21f1c5e68d469b233a1c6a98eff1cfa479262acf7316d647949008c551ce6))) (q (q (ReplayFast.packedGroup 6 0x30c48da91b324ba398469892df19c633cc14c92fe991f329c68c8e2d1d7235dc6aa8cb11e02323c6448a691b8249a48198d130a36221c75890351c52363c6fe926d18060f5c6ce90389c5b315c9668d771a3235546588f01193e323c6468c8910e20d74716931f0e7e4c6c6db92c918ae4b3464f8d191aaa4c7c39f931b194e370493b926d245e454c75552c9a36240cc893851b1a2e4b245f9880f1a624974689926d2096255493b8ff31d62044c3da8c02a097315c69d926d172203bc7859305217d4c7e62b92cd06ba21c464f8d771a3235546538c8d191235145a5800f1cd235248e28e6b1a2e49dc6e891771c6249b48dd91531d5538b64388c9f18ae4b346bb8dbd238a23a45a58e2ca4d335dc64f8a691b8240cc92e851b24d234c2838cc9f1bca315c9668df1186641c496f52e39a7630cc9715235993e3794624873f246a0fd42f7931f19c536166ce9188a44b2b749124d7798ae312496652819aee4a02986cc49193e37ac474930d23e94cee99d8c9ea66b3514729ce531f9d481e62b92cc993f327c62b92cc96af315c9664c9f993e34646aa4c9f993e2d5c68c9207266a481c6588d8524da38844aa904b0882153496a8e7325264aba825d04b263536169338ed4a66b32c499a92671da9481e39684c7255e4c6c9038ca71b0a346490e926d20e62df264fcc49193e2d645ab8d9918e6481c6a2800f1dc2322c6448fcf1c6236649368163233d481e98d8d19243a481c9364b599a32355264fcc9f16b231cc62e8dce96b3344c68c8d549b9f4a1c7308cb1195a373c8298fa51ce613d45ac917ea50f07bc6248d4496b3061c04c8cf09b9f3ad46438cb1195a2d2c9968e4f22fe373c2c18cf1189233345ac819f216d327e6588c9f250e2d5a64fd2671da94a1e9438c4918e6322c6538c89193e35147a7800f1dc2447c7e7853720994a1e70391fb250e346490f8d5526364c1c2c7904b24d94c1e9368163209646348d09307101e35fc5c58e59043a2e92825cca7193e058c8c68d8520962dac72c504ba0e6454c7554ba5975e47ec60c8b6d046a05048738bb317e2427c5d2904aa50f4a1c7378b56a50f4c6c68c8d5498e731cc5ab504f9bf233348274c7398e634646aa4c7398e60dc498d92871ac232c49334b8b86ea2e2c4764d619ac249b25e8cfc117a23c949248f0519464a8460b532b9f82305a5b5d32b16d53ae675c8b6aa4ef3f0493b4ed59daa3b22785cf0b22b93abe9468eae99e33f04678508f9f82423a849cfc1212542467e09090a1f73f0487d50bd9f8242f293acfc11e493c067808ec89ac332b460c8ec7243a058c8c68d851b32344c7de80091ece35846568c191d8e329c72c907322a63aaa6b0cec916d63f046568c191d8e48740b1918d1b0a329c64f91531d5641cc9578c4b1ac2415476a80a92656226c93a4e6f983232b490e848d1a1d48666cc918ca50f34649438c7306e235545ab8d132636366490e918d02c649b2943cc7306e24a1c6a552d39d923c049698ed5265e34325cbcda1172d4a6e94d818701324862943d28d183232c46568eaf182a4a1c763929b265e39bc6875287a51a3b246588c151e0249b40b18eaf1aaa4c6c9339287251a3b245b58cb1182a3c04936895502c63abc71d8ca7193e39b4937874b1cb23ae42c7932aa50f3b5494392d298e731cc936816316ae39546cf8c571a29395668c8e54a5c74b8c9684d159a7642fc619927a9cdf39bc68a4e6d9caa3684601cc09182247aa68ac7891a2a058c5cb8d0d1806302c8f54e5596ae4cd48c652e3a3f634ec6198103184531ce6398d191aa94a9669d8c33254647ec0bd924698e72d5c68c8ec923f634ec5eb8c33191a32246399167217e367c9528c4b18ae3b4c5cf810312e649c4689887125c64bd472a911725ba0afc7148ed51cda3454698825f248a3d6c6d4917e96af4a347578d4aa54b4abc9528e7298e731cc7648cb1243e3ab49338ed51e022d5c99f8ec91f8232c490f8f0116ae49b45668163231606e45cc8b951736094c93b92511ac202dc71d932d2312344a99fce5918ae3b247858fc11962499c76a926d04be47ec69d8b9117322e545cd915d24ee42fc6b7925104a64cfc5b591fb194e4cb49708d1302f63ae299fd33f017205ec81d8d13078a3d646af4c739ce64abc952cf0b18ae49b469d8b9117322e548ae92a5217d2d5e6c68da11b32344c9698f591c9d46ee5a391ba96fb454c75552d996fe1f546ac8d9b1fd22cf496c4d218daa45b284ecccf2139460614c918097c32f841f08be520e93e066fd8ccb209d31fe6b690989eaf3f2c63f8f56a0eb39646ba8163231a46846c28d7f043a3f8c5b8909ea45f36cc5f889451cf704bc7f153018f3644aa6fbd0ad1bed48966f59176a58735c400592c299774af475b52c39b5a26049614c35a0aa30d46a24d5d9aba32ec80450c18a3e46325d9c79b02c61c148c68d851b063f8c5d99098a0e7072c839527da3020fd476b4d2b84ee1a3c7484b638fd64202895cbf11b5644aa953c99b254d356e6f4874b1c9d2d66666906c9d0b35447424c179e4a19bc60b8ec69e7745446528f049a3b30cc6f28c8718ae4b3439f8c491a8a07bc7308f431c9e3474671525d9bca47143cb8f429d572dac7918e87193e3aaa764c4251d92328c5b5925d1d0e454c7914ec996d649747438f231832) (ReplayFast.packedGroup 6 0x302c7e04c61984643c2631cc6318c23baa605cc0b180233846558e4a9a532bfc61190f0a2074b346de8db5220647d2607c16317fd301e1438df91bde0d0c6ae4ca5a40e494e73392531d8d3c0660c8f01195632947634bff97fe3a1a73fce7f1d212f465e88c07181e4a62979c3291b42463266cc66519b140be4d382eb205d38d648d86d522e13e566518ca5097242f4666818720cd47a63f591e89c870a647214f4584ee3d12703ce071c6a3e526ebc7eb1bad4b161c992c49b5736ac0e592f2a55334a49544c85990a498a629cc53190a471a663ccc7188e388a70eccc7188e3872791cf231a1e454a763cf231d8e454a7e0cd0f0cdd399e763866ea1df378c8774e2f9c5e399a827c7f9209d45ce1ae917297d336f45f44cd599aa3f048e54d279bc2349a7c8c50b1f214b6633492d8a5374a6c3c44d5996fe3562923d24720f143c66a890f0a0d74b3438d888319ca339c8358ccb059e41a431a89bf21763cdc93c506ba59a37bc38d888319ca339c74a906b1f023cfa93cc60f1ebd41ae441823b03aa41ac6808f5e9d2b220c55d860f20d63a547af4f0b9e1641da64ece87193a329493c52079d0e326c65192789e473c8c743ce87259b4b349038cb124ce3b52903d20718ba327c96588e91bd6322c7398cb1195a490c9368ead1a95490e4289243250e29d44ff8cf0a4db49b45668eb91a7630cc9518c9f259623a46f58c8b1ce6370c8fd8cb1195a309c6f88c571aee36f48fc92470f56350494582a51eba3d8499286510f4e0f5477a8e6b09ea0c1c1ce90b3238a43cc47e908723ea3e6c6668571153a43ec64b917d212a112c1b690b8a597327c96592e31a963ab483c8eb925da491c78e92df16ae002477a8fb1257247c46898d191aa9344e5ca8c9f25da344c6f28d191a2a49b495792bd01de327c6458e7317323efc1298e31153e278c92b8ed7251638347ef52e3a5c641e475c92ed265a491a971cead25c63ae2976d1fb1a760bf40bd92c79e1642fa965cc19196232b49658c151e024b1c976930f14ea27fc47a8acd1d8e4a746aa8d131b3a49c2785cc571e15345662b8d14a58f317442892c723e24b5464f8c8b1ce6424474b8e5d26063ad468c92870e7e4c6c6f68ed70bde35dc82a531b9aaa4c6c6588f01194e31ec5be8c029fbf0f147ef530399164c0c7395257993e377c92b5091996232b419e8fbb20d233341679090a5ab327c71885fb041631ec5ab51f1a3e24b5263dccb11e0249b407792af18ae31ec95e92af1732300c2348b95256131ee69d90bf17223c2a958d2b104a54b2e4288aeb193e4b7c3cb83c721e639844e980091f624b2c62b8c7b255e3c745c4931b25aa085c60a8d15168644747498e2f173e35dc69891af24b20b3c8348e310416445c6588f01255e38ac07e8d3914964c146b78fc511f20e246a7859321b2431c6d88e44a22f471488b8fa120c931ee66e8c7a971334646aa52af99164abc68c8d549f8b2e6492882e314963f145c4825301de2db42ad8ffe96db0b8c60c8b6d2376292c7e28bcb178a44440e94b57a63634646aa51f19a323552645cc57191647c45ab8c4b193e309c7ac8deb11d23e947a8879f001e43ac6b182a51b7a4c348ee8f9a9eb33d6464591fb1a7648d495292e125b94a9675c92a505fa3c2c85f52359a7630cc95192471eb3322c64f8b571eb24cb496f51f196ae1cb46454eb9994e3ae25bec8ab16f949c671d8bbb23113ae668c8eb899174b3465892671da938b616790bca59b305468c8d551c6a327c6138c57259a38b473992af17e6322c938868d24da03bc4aa8ff323e2344c8fc9235236a3efc98d52719a32355462b92cd24e2399471e895524d9399668c92711916355471692af17e639cc64f8c57259a35dc732873f2636203c93689551d3e1eec82392f725a939966458d191aaa38b49578bf31ce6315c9668d771a8a4a1c3cf8e611cca41c48238d131912322c62b92cd1aee34646aa8cb11e024cec71484270a6640e493b4c89a636203c74f895524d940e6601926d1b3a36b408983d72071322e64f8c57259a35dc68c8d55191632247188db726361cfc99a8d191aaa38b47398c57259a36dc98d92351a26327c39f8e31255e4a9444391b51bd649b4947895508824a9c96a5335a4e203a499a4e2d993e315c9668d771a3235546458ca7191238b475c8c8f18ae4b346bb8c8b191a388434686f91cbe4b52647cc8f1c6236dc98d854d0e7e394c8454c8fa4da34646aa8c8f24ee329c7168eb918ae4b3464f895525f2117c6328d3124ba03bc64f8c57259a355465392a51bca3d0c7558d55193e315c9668f3d1f7e304a755ce59246a4c6c91791531d5549768da88e924ba3fb45f98d13110e3fca97cc3d712aa03bc68c8d55191e49dc6538e2d1d72327c62b92cd1aee32c47808d3b25f237946188dd91b7a2e4478590bf24c2334c97a8e3b0cea3b6c60152619a623d0c004912724c22edc6928fbf13ea347498d4d25991a322472c8d250eca3a7c3dd92d4a4c3315c9668d771aaa3234644823711763efc2a6931aa5f3327c62b92cd1aee370c8fd8d3b254a344c17e88871e163fcc85f8bb717e636f447492f91cb20e74930525d98ae4b346aa8c9f194e309c72c91f91a26221c7f98bf116f946d662b8d3b217e2e4478552f5a5ea4702618cc9f1bca35dc62e8df11b86)) (q (ReplayFast.packedGroup 6 0x1e6c73d50c19bf20a1c804519f99be37fc69487a5211e37e48048d8d233d34a66598eaf172234a2603ccdf0f4a36fc6518c07050e31748474c07980e1e946df90c11a1610dc75d907b1946317466f8bff17a63af43d2908f1bf246fc80491571bd22e0c7a58da5177e4a02860cbff17663adc75d8d0b086d301e5e98ca3173a3bfc995907b086e3aec62e8cdf0f4a36fc6518c0717fe37fc66f8bb317c2328c6cf8c7f21822e0c76a915911ea235466791bf1d2a423a603d08f180e4ce283dccb3254641ea687cca3193241f468791bb17fe32cc1f090cb1d9e3adc5d98eaf172247da8ddd1bb086e2e7493a51bb97fe32cc57f907d1d763ecc75b91bb0e0a3abc5c88c609a1f343c75f8ecf22ae3adc7f191cb17fe35c46d9922f1e363b54715909d11aa333c31a90ad1cd237d43d68b8521313f8e7d98d0b086d343e5ff8cb320fa2bfc5ce932b086e3aec7d991571d6e48bc76a909d21fe0cf2865cbff07c24af47678eb6a4ab37b43da8ca51946399c92587a724aa37b49258e6b001e3a5c19e83430f6a28ec7148ca51946399c0048aff2196343c7f1879b03d648b45ce8f809fc72ffc57f8ded249639ac0078e97067a0d0c3da8e2917a6328c7678fe3173a3bfc9958f8f086e09dc44a92791d1e45647d9922f1daa21447ab50cb95fe2f4c72c8e7307c2427476a8ecf21963bfc7c78c4b04ee3f2a92acc2d24aa3b546978bff20fa3adc5ce922f196149566598ded24961e9c92a8e97067a0f5464a90e9142e28ec00483510972419c8348c7910a21f446ad8c4521f219cc307889d190543e651390f89a5f3aec21b8b9d24e930b66598c2d1a5e42d27f1cbff0f6a28ec3d2907d1d6e455c8df909d1daa2fc4097922f1fc63ecc6c784372016183c5e84d0f97fe343c1a188f70f6a28ec7148ca517a6328c7338b8307c23b3c75e8bc720fa432c75b8ed5257a12e499c90691c4221443e88b9d1ab64cac7a584371ef636947d98f1325024c9c19188a51d0a4b1c0438ff6978f2ffc1a18a3b17a62e7477f932b267210dc95e8e4f245a3dcc6d98d9b1c993b3e7678d71178d3e3e6598bff25464ce46ac8e84a1972ffc865907d1d6e48bc7c78cb19f663e069958436978f472c75d8ecf086e36cc93a8bc71e3549e66258fcb912a0d747e54d5187ae2ffa83cc95517fd472e1718bfe9a1f215c5ff50cb899e2ffa672c0ef17fd4c5e5668bfe9bff058c5ff4c518faa2ffa627cc4f18a240a266cc54d19b147066ff91c09f7b3c5c7de4cd99896336297ac45f189a393c97a93170f2d4bd66698c4d08be4bd284bccb31b6a002499850af997242ba94ccde52532337c659909719be379462e87a71dea00249268ce5195e42f284bd0971636289c6578f3ea5330f5484b8a27195e337c60c83c71d8e4cbc7274caf981230448404ce59dea002433a8e4ea49b1b9c92651779b9a45da993cd7116fe4c9a802cc4d23653bae6598eea9e834a747a090049e8f32cc6f28f470012393a840cce119ce39166998e44a56f4adc8404cdd99ba33947254cb39966499c6574f01a5323c025e8cbd11e01337e66f8f00a00b401478052d3982a4b4a601cc031e0130a660a8c28a53b4a7478052aba5563c02997cc15265d4bc660a92f09c9730547254f0f9e1e3c02722ce451e01439e60a90e69e5b305479651eba3d63c02686cc151a1946fe6fc8cd309c646fa867cddd2301460e6e190869e0330543c48f009d0f3a1c90b8ca321792d5660a8b8316b62d548c18a8b219e0f848654cd594d246c2775cc2d1a5e38dc7754ef79dee47d2642c45f188d36fe307830b1ebd3b0e39d82991d864cc28eac7eb1b7a3124727800916863d9c6b191d520a147365db909e9a372ffc5668d1a993b327460c926719493d56668879f169607bc75a8f5521f627fc8e64e0f97fe058c8c5522b97fe058c6d0918aa53302640c39298a2ff160c8bf51cd9bfe138c8e64f2197fe2b347904b93989a21c45c950319bce36f462c8c5d1be2370c34789ef206248ac7078dbf0f4e0f5477a8c850686002485c8e4f1df233cc66a4e0f9c16383a8b4c07d22d133be6f2924d19de492a916c5330f6a48b28a9c4e3188d45463f5889518924142768cded249548e66f4924c9e770e9c7dd4e879e763a1a744d2cd1d114a7e966929e9aa74b346a94f719ee23a1a7cbd2cd1f2d3f4e9668fd29d3b4b3474e4e81a59a3a0271bd2cd1c6d48f6966923c9e8f4b347a34d199d0e34643378c11181248e47689150a4ab4b3492a4db5a59a36d2891d2cd2245388e8a88e869d7b4b3475e508da59a423279fd2cd1e7d42ee96690baa2774b3489d5085a59a4212753cea71d0d42d696690b49dff4b3477f4f73a59a3dca623ccd32399381e44a91571d6e199470351c798a642e2931c27722e5494e4118ec6a1ef14cc0bb8def21ed34f65eb8e85112a2f5c69e8be91d092e4e6de8b9320613ff62c78ffca523334c36a92909c07057c66782cf1f9934866688dfb1a41449e8989127046e1eb43578e1ca44f057c913516999a2380c8b450ffa59a43fa8f7c1ab1d8d48a61588ec6981f303c91450ff98b6316487f5219981e486266fcce519be3024608929897ab2f546068c0523dd32966528e86a3a73a1c6b68d75177a2ee460c923923a6429463f8be7240e32749339252995742fc8785217a42e3a1a600cc0d1daa) (ReplayFast.packedGroup 6 0x37b47a28b851de649526eecbff1aea369472c8b8317e62efc84f5255a4aa399a61bcdff1ef933de5ff8d5316b63bfc80a8eeb1aea3dcc6d292a3177a49fc99c8d6d214a31249564bd397a6339c67b4c879bfe2ffc72c8b831aea369413b87eb20f64ce473a8d6d16ab3bcc5aa4f6399be312c60c9267195e399c7b18e22a55b36ec83d8ddf1e8936ee90c8bdf193949fe9518d531dd645463f591511b7a49fc0074d379aa62d6c77f8eeb1ee64a8c7f68bbb259d3fb66cd8d992672353483d52cfa62e4b3a7b9cba31bfe4a8c6a98b5b1dd63bfc7b98fed1a6e31246dd907b255a37fc6598cdf1b7641ec6248c87112a1fac3328c39186e3df499c90151b3e377414c93311c864634004879716860f1c78b8e311ece3a4c8968e3f186a3c7c7d3872d1b8e372c6e491c51d4242346658df72272022c3b590fb0132419a956d2ad1efa405269bcdff1aa62d6c7b98fed25463bac77f8d3723ae41ec8b88d5316b63bfc7f68d3725463bac8eb907b23aa2d0c71f8009226e44b473081931c6e22541cc84111bba40f48228d031af231dc0718673197e2da26bccdff17fe354c77583991a6e10446ee819316b63bfc7f692a323ae41ec8ea8b431c7e3e9c6bc8dc9177235d48f493391ada367c8c690a517be32728b8cf7d20293a865478f94997f32fc5198ea09a6f37fc6598cdf1c6e34dc7f68c872546354c775889516b63bfc6248dbb20f645c4004879716860f1c78b8f67225a44c47d891331c7e45448288cc7267214a461c8c371876367c7be918d202a38c46ee8299207a3e9c78f8dc71b9637248e290f31a062a3c6808f6d217619cc7ec8c7901fa37da879ccb319be44c466390f322663ec487d8cf905f2022c89c8fd91bee1dac7b6908d09023f1a8b8cdff1b7641ec9988f7d202938de6ff8fed2546354c775889516b63bfc6248dbb20aa41ec0f78e6126623df480a51d59bfe475269bcfed2546354c7758b5b1dfe34dc6ff8cb319be4a8c6258fed1aa63bac44a8b5b1dfe36ec83d8e3700121e5c5a18f171ece44b471f915120a24ce461c8c371b3e3df48c690151c62377414c903d1f4e3c7c6e58dc9238a1fbc22f86e1217a45c4547908c9c6f37fc6a98b5b1dfe4a8c7758dbb20f63fb49988f7d202934de6ff8c4b112a36ec83d905503de39849988f7d202947569988f7d20293fb66a98b5b1dfe4a8c7758dbb20f63fb48ea933899ef337c76a8c011a663cb28eace7319ae39627f6ccdf1ce6396444a87eb22a2379c5f48fed23aa3d9c67b8caf211d4a8e9518d531dd634dc5ad8eff1c6e41ec7ea8ef511fa3aa44f78deb23e938de6598c511bfe2ffc66f8d531c6e3a1477b8b7f16b63bfc7758d371efa3fa482190151c42381440c88a51bc20e648c5922b2342486c6c08d831c622f747b98bb71676426414c92d31c2e3ef48c0833d00122d0c7dd912d1c7e3c7c6938bd31b9645c47534ea99d523bdc6a98b5b1dfe3bac69b8c53202a3c848188f729d53354c7758b5b1d52476498b8cb31a6e3aa46a98eeb1c6e3a1477b8b7f16b63bfc6ba8f21202a2eec8c78bff1966337c71d873b1b4a1c6c71c8fd51d2e0cf41ea87a713de1a3c5df9267195e346484f8e9d110e2edc76a90670d620c1c43f90eea3b34a647b94ea99aa63bdc5ad8ea919be2e8c6a98eeb1a6e3f5477a80090f4e39ac4f78deb1b86321c6de8e4f23b23be467991c69d533dcc5dd8d9da62e461c8c78d9d1f9e388c1d085f523d5314e6a98eeb1a6e3f5477a88fd13de36f478450159966315c80a4ef79966337c5d18d531c6e2d6c77f8eeb1a6e3bdc7b98c871bce314c6598d371746354c5ad8eeb1c6e3bfc74292a31dee3aa47b94c53a0f6370c7ea89ef0f4e3bd473591d90012314c6de8ef91c9e42e4679ccf3195e424a754ccdf18a237fc5ff8f7d1bce2dfc6ba8b5b177e2ee460c9267195e48fc84f8e671d522edc8b182991d864cc43cb8b431c7e349c6e58b8d071e3f6c40c918b2342360c7188bdd21322e747534b8d9bfe30645c88b8d1c162b8468c823525e6439a5cece1722d93bde5ff8e8516fe35d46d285691de62efc84f8bb71dee2fbc90c4ef7a62e32cc66f8caf24ce399c7118bbb20f63f5477b87a707aa3a5c68c833d1b0a38ec0898ed5173a1bd49149067059e12e487d91c121752fbe5ee8c9c973b48a47dd509da4524272951ccb31aa638dc7428cdf17fe39645bf8bbf177230649339281194934de5ff8cb317722efc6a98b5b1dfe3e3c71b8e8516fe35d484f8be51939354e6a98ead1a6e32cc8b392a320ee2d9c77f4fcf99be34347e78cdf1a1a306c6028b9d25393f3e8f58f0f181a33847334c439d22310c7e74ef793de37ac77b8beea6573bd47ea4b9d99ce399a66acc4d1b82335265dcbff1976455a795cd711e55343e6fd87771fa149567968cdd99ba34ca5e9ccdf1daa2f547e050b59966316c62c90b498c332cc5c88c609b7f337c6528ca30f4a36fc6ff8cb317fe32945e98ca31cce38a451d87b5068649546878b9d1dfe4cac9519339086e34dc83d8d9f176646349168bdf1c9936fe6df8c071bda430462e908e980f337c3d28dbf1946301c1438c5d211d301e66f8c0715fe1e946df8ca31ebe32f46948ccd1a521e946df8ca30e0a31748cf4ccd98ba423c8cf851f1daa2e74666932b20ce10dc31a8ebb1d6e30b273dcbff17e2)))) (q (q (q (ReplayFast.packedGroup 6 0x33527cace97067a3e5278ac90b0b96402480588851e293f767f48fdd1702188c72c51798b1e4aac7f94c0f9b32303a5b0cb611d5e3b048fb8fbb248d478657f868f1d2247848bc8fd51bbe3aec68584369bbf4ce46ef8ded1b1a2d6c75b8ebd0bf63d2c8e791f71d5a300c6a0926702263b5268dce851a36308a913c823244d2ffe1588ed6a547081c48a92549a83491c6a0928a9fcb2fc472c8d75225626a45b88fe50646427a65dccbb25454c9e9938bfe99bf337c7a35317a62e36128e6d1cd17fd46366ff918c9f2b2e8c7ca4d41a62e35027bdcf7b20f9440e6599102a1ff32cc87f4b6199662d82979cdff25e54a069408bfe9c0f381c951506b996641aa961d1cb25852ece5d98bfea6034c045ff4dab9b562ffa895d12b17fd48be9178bfe972f37fc5cb4e8999be32cc7444be197c22ffa969ccdf25a549ee659927aa537337c94d52d9a5b22ffa628d07d18a24ca2935d31724d53bce7798bfe9d03337c6598e80a47b337c659923ca39f4c5c8e752db98a24b6a5bacc5116e94b9683e8c5125c935666ac8bfe984732cc6114d079bfe341a724ce4917fd4af695e8bfea65f337c99752f199be4bc2855d0ab17fd499e66f92669b6b32cc6da4e4b99be392a7becdff1ef9448e6599122a13342645ff5251a4a22ffa7d9cfb320f93e6698b8f98a2af455c951508f9746337c847509399be2e8c84950fb99be2e8c87d50bd99be2e8c85e4b5f99be2d7c8f9508d99be32cc84650bb99be32cc85d513b99be32cc89d508599664212789cf1320f93ade75b92a29da732cc7695165996645928b3ccb322cd47de65991f69e5b337c79650a5a14a2ffa84fd09f17fd343666f8d0ca31f4c5c8c75189a62e46228c3d317230d3dae6a88f6a99cb33948004ff3a0f23fca7f4cc511fd13f9e6728fe69f8741e47e14fe5a0f23f9274fd0791d3d3f866288fe09fbb31447ee4c159966337c60a92cd1edd3ff6672812f1ff936fe50b8ded144e46a477a87a51b7e14cc6ae4bd5a0f210b448a8fe49e47337c7918bd51da93b867358ee10aca310a83acbff17e2147c83a4d218eee348280cc32702ee131c80c84b701ae3acc72e8eb5205230f47ab507da0fa4a8a614ccdf1852221c76a4fbb999e3eec7de833ca5474a8c6dd8e731896321c98b92a31a6e384c7b98d531dd62d6c77f8fed230e38446dd8e731cb2354c5ad8eff1dd64a8c87682770fd641ec66b9338a1db4c5c5ff92a31b7639cc6258ba31aa639645c18d371c263dcc7758b5b1dfe3fb444a8d751b4a3854828879f03de43b475a8c8317fe337c625889520a207bc5a58b831fda35d46d2806319e24c5c5ff8c6918d6018c625889520a23d9c32581ef1d6a003c6b18b4b1c263fb46d28f911982375c8c492cf1de638ec7438e3b06ba0d0c83284e31e813a1e7118e871be6306c6698c47216e49540cf8915180219ac8364cf1a67235b40bd8bbd177e30246088c1924ce32bc85291c324aa33c46c78ed51c4627fc8a94c839906339c60e8cff1a0a480c6ff879f192a39645c18e73112a35d47aa84671c1a1a3c73a907aa4074ce45f4920310e219ac8369189259e3bcc7119255040e3f02743ce87169536ee69b92a31ee6354c7758b5b1dfe0fd46dd907b202a354c5ad8eff1b7641ec9518eeb1bbe31247a25015a02a09dc6e188951be231248288f07187136ee5ff92a31ee6354c7758b5b1dfe3fb46ba8da51b7637fc7be4dbba02a454499c8d6d177a36ec8524d37a5463dcc6a98eeb16b63bfc7f68d3718ee332493f8bb10d2630e483d8a311c1d2ec65ff92a31ee6354c7758b5b1dfe3fb469b8bb1112a35d46d28e591ce62e0c940909f05fe31fc99c8bbb17d221c49564c3999be225413b9051001e39ac7488c1924ce48a461c52ada59e3dc28e1cbff1b4a470a93fcbff1aa62d6c77f901525463dcc7758fed1a6e31dc6ba8da5177a49fc99c8d6d255a4292643cdff17fe354c72c8b8325463dcc7758b5b1dfe321c80a88951aea3694828800f1cd639dc6a98eeb22a24a8a73bd3391ada39dc83d8b551ce939de6ef8e769eab337c6d2817b1812304460c926724aa388c5ff8cdf17623324940909f1d4e2fcc7aa8ed49a6f4a8c5d18d5316b63bfc77588951a6e3774711918b186e3dcc67b905318734c5c6ff8cdf1a823df483d8c091822499c76a811323d637b46248f44a31737fc6a98eeb16b63bfc706868f231641ea660cdd31981414e6ff8cdf1966225442890531c1a2c343478c3920f639d468893391c622d8c3cf8c95187e4c5c6a0897f1c764bea61fce73187e3d5479f5053a62e337c6598dff10a2225461b8d411c76414c3cf81ef192a3ad43398f1f09723cfc6658fbb1e7638c45ae907aa0a737fc82982771efa41ea61bce73050632543cf8f629bbb33dc9518d531dd622545ad8eff1ee637745e98c371aa63bac7218b0d1e09390e5ff8f7319ee4a8c6a98eeb16b63bfc6ee8bd31a6e22546ba8da51c862f3c7798f711e0a2e1442884b91ed230d2721d3171bfe33dc7b98d412546354c7758b5b1dfe37745e98e4319be4a8c5d18d531dd622547b98c1124aa306c0108fcf235a1e9c1ea8c950ce63c7c7164e439efa41ea61bce7318961cb461b8b0d1e0930de1418c950f3e415292accdf210249526eed31717fe337c6ba8da51bba35041038915022642048f58c3720f6) (ReplayFast.packedGroup 6 0x3b547158e2923e93f4e62b91571fa6491a730ccd9169607bc7308e4f22fe374c64290bc9c37315c70d9157248e37b40af8823253637926a0caff248e41d46a08b97181935066a08e070d3637a46518e4f18ae455c92380090f2e2d0c7b38f3719b2402438d8fd29c0f2bfc9238e071e0a491c9038c0b19c2315c8ab92071816057c92383830802485c7dd8fd299c333846d08c9b0652463264dcc5722ae057c70d927b20ee491c7538c9b16ce3792703ceb7176632726f2ce071bc9481e782915715fe491c83a92071d4e33445cb8ce099a31b546688de91a4237ec3bb8797219e45ac926867521f537967dd8fd2a48f491c63091831bca42d43d38cc31b8a2ffc620924b1d6e334c7188a271c7648f44078fc317d636ac6c24beb97d638ec60692f1194948f69698dab1bd9371662c8c5b198642d43d38db50012448c84290ff1b8a330c6f290b50f4e36d491e8ec51dae3adc7188cd31c763fcc60592d31b564a6a6e2ce731b8a33248468bdb2156379482f848919c542ae75b90ab1bca36d4004924d1636423c33a923ea15733848558c9b1c76203c54d8fc317d64bc476350ab9bca334a978d2f10dca42ac7b58c1f19b9334e6da80091c9d460e65990f09987316462d8df122ae313472c8db50012448c84290ff1bca330c6e291831946334c7a1908ea48f491c60a92991db2305457f8c1b170635d460c8caf181230449338c351e0233bc7634c1b982a306c7698c15216e3adc8ab92991bca2bfc9808c0d17e204bc73d91791b5e3f3c97a8f0e9da7302460892671daa3c046774c1b9832306a76cce591ce63b6475b8c031b563272923d2471d82315c6578c1924ce3b1c9238ead15fe2e447698c9d24aa2ee45df8cb316b63af47a5926317063d1a931c68f15fe455c9318e231ca23adc3cd8f8f15fe1e6c6ba8bf1245e427c7d98b7f14d234f45398ffc9f1f3b547408e851f1e4c9c9958cd51f65394657f8d750aca394473f8e851daa2dfc5f8909e9db337c462692991b862bfc76c87a71dea3a5c7dc833d19be42ec9138bd318062f5c64e50bb9e0a338485d8e23004a45a48f54bd39daa2f4c8e78e4b1a1a388c9618fb31b820bb4700902ea603305485b8eb715fe4c0464e4ce199c230146868ec6a16f499c85b8ca319be15948ab8e7f25322bfc76a8f71255630646018ca517723f9266fced90f4e3a2466f4c1595fe305457f8f9317063d1a7c9cc19195e2bfc9338ec71d5e2e446118c9d182230245dc8bbf22ae3e4c8ab8c19195e499c7638eaf1722308c64e8c111812494c57f8bb9177e35d45f8909f16fe2dc4742912b19b2361472281ef1bd2398472752539daa057c780882324a64a7c5b04f939d6e1e6c7c98c4d15fe35d40978bf1245e427c74f8fb316fe3c4c74287651bbd3e4e76a8ccf1e0212e47c98aff16ea356478991f7258a3ef419e4f939d0a1cb47c98c4a982b39645c18f46a47b379400483f519c5330e6f28db50012165c6714dc59be231346e2918319864232931d15717264ce4931929ea16f37c476c87a71b86455c6268fb92176334485b8597247930d69338c351da9332e71d8cca96cf481c5b38823123630526f6cbd31bd933166e18cc9198a3f3419e8e9722ee440273fc5fb142e39fc9134ccb9996246c95b4cdd99ba3cb264dcc9b19323c8c94dd29b1e2933be6f282b119de2ffc7ca927c97ff285c5ff527d9bca1e9c3cb927ca3d74b0c7d94c3597722efc61a52b78cca4ada929ce1b24a6381a7cccf9923d5485e70d84011c0d3aee5de8baf1b3e3aec6b68c9d17be429291ccbbf175e3a145bf909f17de360c91c8c9c97df2fbc8c64ff397e6203c7f94ed1995e30647688ec69ee33dc45e79216a1033b1c76a8bd5210147ae10391ea9d3f2fc444d87bb1d3d2dd65bf8b74974332ac93d8ba1258e318a75dcd9f231948e65bf8be1213138a691c8e28a39f48e48e74cbb9d7632ea685cd0b1ef5381e75d8e0699673aec6598f969fa748e46598fd298a348e462852e5a4724b927d9d2391f65455e75d91569f1b2e547c64ebd9d763af2760cec122c93c4e91c8f129d6f3aec75b4b9997322e549544c619d5e318260dccaf24ce3b1a605ced518163c8a91fcdfb216a1e9c76890ce9f9f3f3c91f8e23183611ac94e5217a42e388c6518e6699c33384673929c9fcf3f9c4338ce49a674a2c7568c6098173cb46738c0b1a6537fe969851f1bfd40268048f5f1bf237ec85e860f227537fe606932f183232926c2cc09182247aa7a3cbbf17724a0464e4d41a65e3c5660c8ca4981b34346028ca4a5e332949788f70980b301460691ea9c8b30246018c110dce19d47224ebb9d7648e66858436a19f1e5c6f490cf24723c5295bc4c7256d49ae9359246a4ab304460c8c0924a937d65f9868d1fe549ae935928a9e5738ec98b4f99922a3e6261acbf3213d31066f28a1720bd313e6279085188236f48144c4b98961cb461a523f9f9e3c3c2bc8e229d1315e423590bca0a322548284dcd90e2401280bcdbd1bde1c6c80b4e51912a1a3c6258e511b9a09dc3478cd91b862d2c7dc8e8897af0f848955165a2ca2f5c91f4e299c521c6c4e28f2b1f6532e665c8df49b8b37146688c80a39f3b546868bd31c46392c961808b1f6537b6753920719323c8a951cc291c464a8c5e94e4b97a63b547118d0d2156392a6efcc351ece)) (q (ReplayFast.packedGroup 5 0x3abc6118e8516fe43dc7818f2b18052dfe70a8de915fe2dfc0bb8dbd1ee230a42b4926b02be36746f1873b0e361004814904f20d643ec5034ead9d6e31347428c231d5a3abc3478fd513de2e4c77a8f7111fa3c249354c4d9bd231346de8b7f264e3ecc5348fe91ee209046289005236238bc6b18e3b220636348c44fe99bd224242b48fe8a5474a8c6f44c299bd23dc476a856918521d9c8c78a1f1fc139fe6268ccf1cfe17ec0af8e91198a1e9c1ea8e97211a0cf49488e0321f54b666f48da525b239cc6268aff1cb22e0c6ba92511f6637045348b91177a2efc60c9267195e49548e18ed5239a40cc6f48da51ce639649288fb314d237045c18d751b364af46b690a51d6e42646c78be705da40bc71a8ea6a06747dc757922925023a9c8199168a5b32bfc96c8b831e8d4b668ab8aff25b23abc62b8da51bd22bfc8ab92d924aa499c5df8bbb195e3064626927b1aea42fc6d28de915fe499c5de8bbb195e30648ab8c4d1aea366c6b69189259e429471d8f711b1e21c46a48de91b4a2ef457f8d751b3635b48528db3193935267d98dc11a9233548d986351df6449c6e087b51b7e47f489d51279806044c84e8ed4a17f42fc7428b7f213e47348938da51be22bfc5df8d7524ce2dfc8e6909f24aa1a3c6e18caf183231346b8932721323adc70b8be50aca47bc9728ea723c23b843d3908722da165c6ea51279f66352466a8a690c6a449c70b807d21323a9c6c18bf123124b3c76a8e3b213a3dc296ccc571bd249ec96c90bf23ee4b6c74252d99bd24b6468d4da59b4a37a270ace151bd337a45ad91831b6a002499892471efa34ca6f4ce7318b2316c5ad8db50012460c6f48ef91b7a448c62691b108be32bc8494de996b6460c9238de91ce6425c6838c5716b63af49238b8324f632ac6cf91d29a0f341c83b8f7d25163ab48b34d0796b6491c5cc8d07174137a65ad8db519aa3ecc6f49247175e2e846cf8d6f177a2ee46c28dad214937a675e8b5b1b6a00248c192471bd238e47274ebd96b636d40049183248e39649988f7d1a652d6e57f8b5b1d7a491c7a58dff248e2bfc7038eb7176632727a5cf4b1966343c5c18f469a1f2bfc6878eb725e62bfc5dc8ebb267237bc6de915724aa32bc9338c1902ee1c6c6908ea71d8e41d434d8ed5203248e2979cd8525e6327271cce39265e4b4a687cbb31939348662d871b1bde34846878777031e0d1c627901e9bff2bfc5c18f46a65f38e471d932f0e9637fc6fa8f709c0f381c9238d411c362f849698da1065246325f0caff248e381c6a08e1b17c2328c8ab8c4d1cc23f4c6de8de702ee3ef4727833d0f2e2d0c91391c51ac6) (ReplayFast.packedGroup 4 0x192c8d88fb321f641946e88db31b5a340c7538d85215e402a65dcda51bd2366c92a8bbf17762bfc6ba915719762e0c9409189186a332c75350b59b6a42d487f908518c2192c5a587a70c6a08843c982bf1bd62e846cd8bbb1832499c6578c09204e37a46cd8c491dc64b3c8c48f711c7633541ae909d20aa35149118ed50bde1cfc70e8f99235232e468b50279cb2409c6f88dc31892333c396922919023f344889054a04f3b5496791891ee238ec0898cd506ba21c46c28fb32446351481388f71da23c4c39f8d0b1c62266c75b826b1fcd30266f48caf24ce30646048bbb1ce6455c96791891ee238ec5f98c4924522144834830720a92fce76a8f9917e63b447188a27210137ae85a87a71b6a23f434e8deb1ec223a41529204a44b489496c8aff1cb22e0c7a3522598c24894878cc5b18b237a46a190f117222eec78592c72506366c3349186a44b499c62d8c591bd242d43d391231a862e445dd8c19195e3c2c94192251d6e31345c08f46989b39648ab8c4d173237347b889090ad23f726e6cdbd1b9948968f79224a5b32bfc96c8b831e8d3e666f481131f314b6670a92d91b7a2bfc8ab8b911776499c7568de918322eec8ab92d902ee3a143478fd5172639fc77a92a311fa4c5c80b8d849d0b37a4657926717762e448ab92d91d82))) (q (q (ReplayFast.packedGroup 3 0x3bce5d78da51b3248947798e4917ea32926ccd2251b3237a25d7cbaf244b37a462d8c59244a312485a8da51bd248946248aff112a35d47578e1515fe489444a8d4d17d23b048a892671cb22e0c7a34e599cb2455c93588711ee13abe7578de918921a3c13b8bbb183232bc61a91731d024a8c8c48d8d1e8930d66579267183209dc57f8d751892455c5c18c35245234ac735800f20a13abe7578caf17222eec5de8bbf24ce49548fb8c231b3635b48528d8f19763d8c6f48aff1aea2e0c95e91c31d6e3b5466c8b4b03de3ad49138b5f12363f427b1d2cf23123d8c7b88e3b0f3e2d2c0078f6706ba21c466a8c471e6e) (ReplayFast.packedGroup 2 0x448c8ab8b811e8d43c65df90f0a4ab49547118bbb1bd236649674f0b97223c2a5ccd22517313bce8ab8b831de5448e8918dcca44b48946078de898b331647c68d42a36746cc891cbbf18b2316c8914d43977e316c6a14db59b6a2efe6f492251b322ebc6d28bbf177a2bfc90c8bef193a427c5ef8b6f2149)) (q (ReplayFast.packedGroup 1 0x3ecc9338db519a92ef65de8d731892499c4389254989331248d94bbd977a36945d78d992149499e9338f0b1ce63bcc5cc4c499892495478590f118b2) (ReplayFast.packedGroup 0 0x64e8bbd1b66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x180012000000000000040000000000801000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x180012000000000000040000000000801000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
  exact peel_all [8,34,48,59,102,157,160,175,176] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b51,b78,b80,b87,b88]) rfl
