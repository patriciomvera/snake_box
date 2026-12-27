import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 40133315338245)) (.fork (leaf 423508435741) (leaf 22541666164741))) (.fork (.fork (leaf 400822870753) (leaf 52078248024)) (leaf 4358525))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 87421577519247)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 100617059377319) (leaf 4227369)) (leaf 51894441)))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4260175)) (.fork (leaf 1223161534459014884902752075886) (leaf 33538661785629))) (.fork (.fork (leaf 53565813) (leaf 841863304062557166928214507588)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 4424193) (leaf 69825498701903)) (leaf 55253571)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 133606435217507)) (leaf 38655893521))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 80823165411331)) (.fork (leaf 88521223397517) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 112706183635021) (leaf 4260111)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 673) (leaf 66528440148023)) (leaf 4506061)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 53331750395921)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 51878055)) (leaf 106114751783085)) (.fork (.fork (leaf 4243837) (leaf 57990033)) (leaf 671))) (.fork (.fork (.fork (leaf 395990442709) (leaf 43433863553039)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4456905) (leaf 68726792429613)) (leaf 467805692693))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 58384695)) (.fork (leaf 122609976598727) (leaf 137997098901595))) (.fork (.fork (leaf 122) (leaf 4522393)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 601) (leaf 1242968575345848894931856703606)) (leaf 53331750395977)) (.fork (.fork (leaf 57662313) (leaf 67627817787491)) (leaf 4407803)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 95110776053773)) (.fork (leaf 139105067245805) (leaf 4489665))) (.fork (.fork (leaf 56548065) (leaf 4440477)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 85218258280459)) (leaf 51320931)) (.fork (.fork (leaf 25840603750407) (leaf 69825364418639)) (leaf 58384727))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 37933755179011)) (.fork (leaf 140204713140347) (leaf 4407695))) (.fork (.fork (leaf 4588021) (leaf 51132727140421)) (leaf 1030033819615609697566438064160))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 49878963)) (leaf 46732801122309)) (.fork (.fork (leaf 99516339658901) (leaf 400688636641)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 121510599237781)) (leaf 134705007239381)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 123705863954585)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4309323)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 70927023825015) (leaf 4555261)) (leaf 124805778268291))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(endC h 26 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC false 16 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 56711925)) (.fork (leaf 405386830573) (leaf 464584073995))) (.fork (.fork (leaf 129207851573347) (leaf 53332555735117)) (leaf 4210999))) (.fork (.fork (.fork (leaf 4407763) (leaf 901291679798411096616602468428)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4473239) (leaf 43435608825863)) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4587979)) (.fork (leaf 101716973658265) (leaf 103916265447477))) (.fork (.fork (leaf 67626206978075) (leaf 53332690001999)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 467671458581)) (leaf 47978187)) (.fork (.fork (leaf 4235779) (leaf 72018481422339)) (leaf 48185458718))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 131405532487823)) (.fork (leaf 935920755438411884356153589818) (leaf 51129505521691))) (.fork (.fork (leaf 56122029) (leaf 861672761804897222335639683100)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 99513654517813)) (leaf 4497955)) (.fork (.fork (leaf 140204578660475) (leaf 50960439)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 792339658304644129070137147424)) (leaf 4309265)) (.fork (.fork (leaf 623) (leaf 66528037642341)) (leaf 4440493))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 123708011454623)) (leaf 4530727)) (.fork (.fork (leaf 129207986053219) (leaf 113810124972175)) (leaf 1010224360840251973481186525208))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 110512261177481)) (.fork (leaf 53959077) (leaf 70927023824991))) (.fork (.fork (leaf 4391269) (leaf 48934106603545)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 467537224469) (leaf 132506789404873)) (leaf 136905372803303)) (.fork (.fork (leaf 47421063) (leaf 128107668906181)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 64328208916533)) (.fork (leaf 35737953558581) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 123709085573265) (leaf 56154801)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 475188568873)) (leaf 4440573)) (.fork (.fork (leaf 88521223381137) (leaf 112707257475149)) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 55990941)) (.fork (leaf 101716973494325) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 50599947) (leaf 55531042054213)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 53598585) (leaf 50239455)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4571549) (leaf 34636696870927)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4555189)) (leaf 69825364418591)) (.fork (.fork (leaf 106115691372719) (leaf 16516702610843853027)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4309289)) (leaf 114908697059469)) (.fork (.fork (leaf 68727597867061) (leaf 66524279119897)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC false 18 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 52074687)) (.fork (leaf 105015642808479) (leaf 4465183))) (.fork (.fork (leaf 4538779) (leaf 4440541)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 141304224751857)) (leaf 66526426767385)) (.fork (.fork (leaf 96214716899367) (leaf 103915728511021)) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 18143619719177)) (.fork (leaf 85214231748619) (leaf 4473333))) (.fork (.fork (leaf 88521357598865) (leaf 50064736314)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4292893) (leaf 53328528793617)) (leaf 139103322218701)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 137996964618331)) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4227345)) (.fork (leaf 4227429) (leaf 99517815234611))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 95118293082253)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 472235418401)) (leaf 40134925950981)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 53332287348821)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 817101480593356630685620125706)) (leaf 69826572574767)) (.fork (.fork (leaf 4473237) (leaf 1257824460501553204927940493436)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 57285435) (leaf 53614971)) (leaf 439079592649)) (.fork (.fork (leaf 29138736029701) (leaf 106115557138605)) (leaf 26941189365777))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 5 5 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 70927023825007)) (.fork (leaf 458543538941) (leaf 130304812884013))) (.fork (.fork (leaf 95111044505613) (leaf 931005867666333557035696324664)) (leaf 4358529))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 96210421866511)) (leaf 141304358985975)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 469148033815)) (leaf 51541311568)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 58384765)) (.fork (leaf 4538821) (leaf 95115071037483))) (.fork (.fork (leaf 4489697) (leaf 4522495)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4325757) (leaf 679)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 439213826761) (leaf 35736342732825)) (leaf 50735906884))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 51140685)) (.fork (leaf 55530505150469) (leaf 405655298797))) (.fork (.fork (leaf 139105067245789) (leaf 47830836387863)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 226)) (leaf 132505178546321)) (.fork (.fork (leaf 139103322218653) (leaf 577)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4440549)) (leaf 4309317)) (.fork (.fork (leaf 4210971) (leaf 67626072694811)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4211043)) (leaf 133605897429091)) (.fork (.fork (leaf 95117218521101) (leaf 119311441272983)) (leaf 57731139051561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC false 23 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC false 14 29 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358465)) (.fork (leaf 11545476112387) (leaf 4374849))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 141303956250849)) (leaf 130306960629957))) (.fork (.fork (.fork (leaf 50198970428) (leaf 5014111)) (leaf 5014110)) (.fork (.fork (leaf 53795217) (leaf 767577834835439091427274276902)) (leaf 132505178595473)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4456897)) (.fork (leaf 4440461) (leaf 114912724082765))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 35736342749209)) (leaf 599))) (.fork (.fork (.fork (leaf 54696447) (leaf 26941189365801)) (leaf 66526426865737)) (.fork (.fork (leaf 66527500738601) (leaf 50870140998)) (leaf 4309291))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 931005867666333557036501631032)) (.fork (leaf 58384761) (leaf 4260113))) (.fork (.fork (leaf 44964896879) (leaf 708149458509379421723259224078)) (leaf 4456927))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 47782756376)) (leaf 47235773)) (.fork (.fork (leaf 411561599739) (leaf 649)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 49649559)) (leaf 114912858284177)) (.fork (.fork (leaf 48322293) (leaf 66524279136309)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 4456857) (leaf 99509359501349)) (leaf 53332555767885)) (.fork (.fork (leaf 136905641238745) (leaf 53331750412305)) (leaf 123709890961617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4243789)) (.fork (leaf 583) (leaf 437468783299))) (.fork (.fork (leaf 134702591025205) (leaf 16084238292916330507)) (leaf 57727112241161))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1183547452611514839356069363806)) (leaf 4456887)) (.fork (.fork (leaf 99515801968661) (leaf 673482905652448238364382052364)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 97318524526737)) (leaf 397601252055)) (.fork (.fork (leaf 58384665) (leaf 1143928535577249675704961974350)) (leaf 56138415))) (.fork (.fork (.fork (leaf 435992208065) (leaf 96210421899279)) (leaf 62129454227497)) (.fork (.fork (leaf 99509359501333) (leaf 141304358904033)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 35738221977645)) (.fork (leaf 138003407855771) (leaf 458677773053))) (.fork (.fork (leaf 17043571204103) (leaf 4473337)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 470893077275) (leaf 128108474425541)) (leaf 4440531)) (.fork (.fork (leaf 141304358969569) (leaf 56875785)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53188935)) (leaf 434515632827)) (.fork (.fork (leaf 444985893593) (leaf 14844950634499)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 72019286777859)) (leaf 58384685)) (.fork (.fork (leaf 4227417) (leaf 61029271330831)) (leaf 69827109511255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 99513654485043)) (.fork (leaf 128107132035209) (leaf 4588033))) (.fork (.fork (leaf 123708011454609) (leaf 42280214599)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 54860307) (leaf 1064700371882249584611865968686)) (leaf 122606352326811)) (.fork (.fork (leaf 4334095) (leaf 70926084087889)) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1030033819615609698666218192928)) (.fork (leaf 4432411) (leaf 53975463))) (.fork (.fork (leaf 397735486167) (leaf 119311441764563)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709890863261)) (leaf 53332690001951)) (.fork (.fork (leaf 45636067449) (leaf 55040553)) (leaf 114912858317003))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4571545)) (.fork (leaf 30238247673863) (leaf 4571567))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 70925010280481)) (leaf 58383297))) (.fork (.fork (.fork (leaf 4571533) (leaf 139104933028021)) (leaf 123705863938193)) (.fork (.fork (leaf 137997233119323) (leaf 58219437)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 1129071441200555326253214793800)) (leaf 80823433846787)) (.fork (.fork (leaf 51407077454) (leaf 4489645)) (leaf 4505997))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 42951385169)) (leaf 35737953542169)) (.fork (.fork (leaf 120406926319643) (leaf 1208304440598833875863278780520)) (leaf 66526963769417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 141304224768245)) (.fork (leaf 16079734143533146123) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1188499817268455151218130681952)) (leaf 4456879))) (.fork (.fork (.fork (leaf 52828443) (leaf 476665144109)) (leaf 58186665)) (.fork (.fork (leaf 68725718556701) (leaf 822053844696854088489839919116)) (leaf 4268551)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4522489)) (.fork (leaf 4424149) (leaf 55531042086981))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 131403384938543)) (leaf 4456943))) (.fork (.fork (.fork (leaf 4374829) (leaf 1208304440340565946931072008296)) (leaf 45501833335)) (.fork (.fork (leaf 31339638497305) (leaf 121510330736797)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 140204578693311)) (.fork (leaf 4555201) (leaf 123709085573321))) (.fork (.fork (leaf 4424109) (leaf 88521223397525)) (leaf 4596271))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1247918824308831417896466317432)) (leaf 54876693)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 139104664461493)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1119166712108022117865006071876)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 141304224751841) (leaf 22541666164743)) (leaf 5218380))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 56695539)) (leaf 120407194820635)) (.fork (.fork (leaf 128108608643271) (leaf 50780193)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4276579)) (.fork (leaf 4473335) (leaf 4309347))) (.fork (.fork (leaf 450892194535) (leaf 469416502039)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 50223069) (leaf 1010224359954776731096469012504)) (leaf 44533509398537)) (.fork (.fork (leaf 4522423) (leaf 42334217674757)) (leaf 4571535)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 121506840682651)) (.fork (leaf 665) (leaf 4227381))) (.fork (.fork (leaf 4325683) (leaf 139103322218709)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4227393) (leaf 48933972287513)) (leaf 57088803)) (.fork (.fork (leaf 96214716899371) (leaf 97318389293101)) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 57728185999369)) (.fork (leaf 4497955) (leaf 87421711769627))) (.fork (.fork (leaf 136901614280873) (leaf 762606125262424593148619816980)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407707)) (leaf 4587977)) (.fork (.fork (leaf 4522451) (leaf 15971647750865510403)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4505999)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 53330676293661) (leaf 1084509830141125496230477217846)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 132504104607917)) (leaf 40134925950983)) (.fork (.fork (leaf 137997098901619) (leaf 123710025113807)) (leaf 4342113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 130305886822477)) (.fork (leaf 1030033819615609698666218127392) (leaf 633))) (.fork (.fork (leaf 4538769) (leaf 70927023743041)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4473271)) (leaf 457066963705)) (.fork (.fork (leaf 4440475) (leaf 4424089)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 470624609051)) (.fork (leaf 121509793341517) (leaf 58384767))) (.fork (.fork (leaf 49665945) (leaf 45099130993)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 846815668756404478836625522758)) (leaf 69827243532351)) (.fork (.fork (leaf 132503030833297) (leaf 12644987756547)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 871577492225609515379708264480)) (.fork (leaf 593) (leaf 70926889590881))) (.fork (.fork (leaf 53017886822) (leaf 451026428647)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 4506097) (leaf 124808731320451)) (leaf 98)) (.fork (.fork (leaf 131403384741935) (leaf 112706183602251)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 767577834835439091427274178582)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 42686259806) (leaf 1218209169838954549289179250796)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 50976825) (leaf 137997233135739)) (leaf 114912724066449)) (.fork (.fork (leaf 4407711) (leaf 4440525)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4473289)) (.fork (leaf 132505178595533) (leaf 4506057))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53385567)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 51517563)) (leaf 35737416605737)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4358445)) (leaf 125909315919971)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 134702322065461)) (.fork (leaf 48933703852101) (leaf 473711993635))) (.fork (.fork (leaf 22541129293831) (leaf 85222151577731)) (leaf 4325755))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 112706183602245)) (leaf 35736342749201)) (.fork (.fork (leaf 124805644050563) (leaf 1049843277800703140339202981928)) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 133)) (.fork (leaf 46734143692805) (leaf 89619258433539))) (.fork (.fork (leaf 136905372803241) (leaf 1238016210762704572061983604852)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 402433680099) (leaf 51132995575837)) (leaf 569)) (.fork (.fork (leaf 44) (leaf 96211495673871)) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 131403519221807) (leaf 4342033)) (leaf 86322065793051)) (.fork (.fork (leaf 42334217707533) (leaf 4522453)) (leaf 4456865))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 48715557)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 47111585806) (leaf 46173003905)) (leaf 62129722466349))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 42414448713)) (.fork (leaf 655) (leaf 34637770743847))) (.fork (.fork (leaf 4292987) (leaf 478275953455)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 4506095) (leaf 1124119076801887445271303995462)) (leaf 62129453998121)) (.fork (.fork (leaf 52254933) (leaf 141304224686305)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70925010083873)) (.fork (leaf 455456154355) (leaf 140204577906811))) (.fork (.fork (leaf 54663675) (leaf 136904835670185)) (leaf 4489727))) (.fork (.fork (.fork (leaf 51809779796) (leaf 54155709)) (leaf 58006419)) (.fork (.fork (leaf 48731943) (leaf 4260209)) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4227433)) (.fork (leaf 55204413) (leaf 7129))) (.fork (.fork (leaf 4440533) (leaf 881482221023039860632889884708)) (leaf 4571547))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4473299)) (leaf 408474215157)) (.fork (.fork (leaf 53330676293663) (leaf 141303956119769)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 55417431)) (leaf 24740152582149)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 425119245087)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4292929)) (leaf 4260161)) (.fork (.fork (leaf 110511187435657) (leaf 43433863536647)) (leaf 1005262323854377006304043515926))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(limitC h true)⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4374825)) (.fork (leaf 70927023611969) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 51697809)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4456911)) (leaf 4407759)) (.fork (.fork (leaf 4587981) (leaf 53221707)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4424081)) (.fork (leaf 473846227747) (leaf 86322065875085))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 911196409186092210183895384112)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 49698717) (leaf 70926084087873)) (leaf 123710025179351)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 23641312026627)) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4522487)) (.fork (leaf 4555177) (leaf 1105924))) (.fork (.fork (leaf 4489613) (leaf 70926084202577)) (leaf 53942691))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4243755)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 117111747322053) (leaf 30239724216359)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58384657)) (leaf 138004481663099)) (.fork (.fork (leaf 105014032031895) (leaf 438945358537)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4342045)) (leaf 4325661)) (.fork (.fork (leaf 4588027) (leaf 58039191)) (leaf 49272681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(incC false 8 17 3 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC false 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 141303956119745)) (.fork (leaf 52615425) (leaf 66528305913909))) (.fork (.fork (leaf 138003407790235) (leaf 84122774184073)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 29140078338053)) (leaf 53778831)) (.fork (.fork (leaf 48051224604) (leaf 445120127705)) (leaf 822053845287149898848545570828)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 136904298930389)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 140204444672215)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 66527500738633)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 4432411) (leaf 86322064891931)) (leaf 48142047))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 442032743119)) (.fork (leaf 47797941) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 31339772813353) (leaf 58384753)) (leaf 55056939))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 452637237995)) (leaf 411427365627)) (.fork (.fork (leaf 4407767) (leaf 64328745918563)) (leaf 40134926016521)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 130306960662733)) (leaf 114912724033613)) (.fork (.fork (leaf 44535388905489) (leaf 792320313167227029817276104736)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4407775) (leaf 1158785629216065251710269030484)) (leaf 4522491)) (.fork (.fork (leaf 123709622509721) (leaf 123705863938201)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 68725987057741)) (.fork (leaf 18143888236565) (leaf 53332555702301))) (.fork (.fork (leaf 139104664330421) (leaf 100615985504407)) (leaf 413038174977))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 57252663)) (leaf 132507192074449)) (.fork (.fork (leaf 58203051) (leaf 123709085556937)) (leaf 4227357)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440565)) (.fork (leaf 121506572230797) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 139105067032699)) (leaf 250))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4972590)) (leaf 134702322458677)) (.fork (.fork (leaf 44531361882121) (leaf 990414902064898750246649167888)) (leaf 1168690358751333830316596461656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 138004481728683)) (.fork (leaf 56908557) (leaf 4489631))) (.fork (.fork (leaf 4407791) (leaf 101717107974297)) (leaf 4407799))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 827006209981051255601953849358)) (leaf 138005018599603)) (.fork (.fork (leaf 4292907) (leaf 1242968575382764907675556167798)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 51129237069837)) (leaf 123709622493385)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 76424849481731)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1084492905179650891422031331382)) (leaf 639)) (.fork (.fork (leaf 4506093) (leaf 16516641038191779955)) (leaf 8246941245443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 103915459813421)) (.fork (leaf 70926621089897) (leaf 408339981045))) (.fork (.fork (leaf 4571561) (leaf 140200686117023)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 125906229502117)) (leaf 99517413531813)) (.fork (.fork (leaf 40133852274697) (leaf 48338679)) (leaf 4309293)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 139105066262651)) (.fork (leaf 61026049810471) (leaf 4276581))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 57072417)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4489723) (leaf 62129722662957)) (leaf 56171187)) (.fork (.fork (leaf 641) (leaf 5021876)) (leaf 172))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 66526963769431)) (.fork (leaf 50059209) (leaf 54499815))) (.fork (.fork (leaf 4424097) (leaf 140203773255855)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 53420589164) (leaf 4211027)) (leaf 129208120270947)) (.fork (.fork (leaf 14844279480323) (leaf 827006209981051255601953849414)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4260119)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 57482067)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 4587983) (leaf 4489709)) (leaf 4440557)) (.fork (.fork (leaf 52212482138) (leaf 135804250415303)) (leaf 475322802985))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 46732801155093)) (.fork (leaf 62127843385361) (leaf 29139004465157))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1025081454921766890906921844766)) (leaf 4424157))) (.fork (.fork (.fork (leaf 4391291) (leaf 4456937)) (leaf 461362455301)) (.fork (.fork (leaf 457201197817) (leaf 454113813233)) (leaf 4522465)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 390084141765)) (.fork (leaf 871577492225609516479488393248) (leaf 585))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 40266702889)) (leaf 4571537))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 131404458745903)) (leaf 4522397)) (.fork (.fork (leaf 4489725) (leaf 138005018534011)) (leaf 127008828055651))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 54483429)) (.fork (leaf 50026437) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 18143082831881) (leaf 39058595863)) (leaf 55958169))) (.fork (.fork (.fork (leaf 4522401) (leaf 1134023806189564056888371396682)) (leaf 52229017165851)) (.fork (.fork (leaf 95115071037453) (leaf 891386950410702958152473182248)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4456929)) (leaf 80814775779332)) (.fork (.fork (leaf 53205321) (leaf 53286355050)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 4309357) (leaf 13745036271621)) (leaf 123705863954577)) (.fork (.fork (leaf 123709085556881) (leaf 4260135)) (leaf 460288582399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(monoC false 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53401953)) (.fork (leaf 4424181) (leaf 455321920243))) (.fork (.fork (leaf 49796268086) (leaf 140204578824415)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 55810695)) (leaf 4407703)) (.fork (.fork (leaf 140203907735727) (leaf 16084304263614980227)) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1228113899115955198964373520496)) (.fork (leaf 437603017411) (leaf 4473257))) (.fork (.fork (leaf 4276601) (leaf 44531361898505)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4571565)) (leaf 4587989)) (.fork (.fork (leaf 22541129293829) (leaf 88521357615247)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 106115288703145)) (.fork (leaf 4325725) (leaf 135804116066455))) (.fork (.fork (leaf 4587973) (leaf 990405230067978467210733617168)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 688339999733882083300511727622)) (leaf 58384717)) (.fork (.fork (leaf 57105189) (leaf 4407755)) (leaf 400554402529)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 41743278143)) (leaf 615)) (.fork (.fork (leaf 124802288099427) (leaf 4211019)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 132506252353741)) (leaf 4276521)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 53762445)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 18144022454295)) (.fork (leaf 1188499817268455153417153937504) (leaf 426595820325))) (.fork (.fork (leaf 17044108140551) (leaf 92919001391241)) (leaf 47833655336967))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 950815326183454880137596502112)) (leaf 141304358772929)) (.fork (.fork (leaf 4276505) (leaf 4440571)) (leaf 14844816416771)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 39192829977)) (.fork (leaf 4506055) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 57465681) (leaf 802244385921482852506127581188)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 911196409186092210184164016176)) (leaf 52822711)) (.fork (.fork (leaf 136905775308983) (leaf 1247920940039705221737177874552)) (leaf 4489627))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 140200551833775)) (.fork (leaf 48856629288) (leaf 119311441666201))) (.fork (.fork (leaf 70926889525313) (leaf 441898509007)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 22541666230281)) (leaf 68725718556749)) (.fork (.fork (leaf 58384725) (leaf 140204578889967)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 463107498759)) (leaf 132507057627309)) (.fork (.fork (leaf 453979579121) (leaf 61027123585067)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407727) (leaf 1138976170883411369896697168012)) (leaf 4342049)) (.fork (.fork (leaf 4522431) (leaf 4366867)) (leaf 698225385127853240133640929290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4440517)) (.fork (leaf 136901614297269) (leaf 141304224768237))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49485699)) (leaf 4342043))) (.fork (.fork (.fork (leaf 47961801) (leaf 416125559561)) (leaf 50796579)) (.fork (.fork (leaf 4530727) (leaf 21442020302851)) (leaf 4522389)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 437737251523)) (.fork (leaf 52883652708) (leaf 4506065))) (.fork (.fork (leaf 4538767) (leaf 16408554645524209763)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 50419701) (leaf 34638307647519)) (leaf 70926621139049)) (.fork (.fork (leaf 123709890896077) (leaf 130306155323589)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4407751)) (.fork (leaf 4506001) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 96210421899303) (leaf 1109252612881106658073752371264)) (leaf 47601309))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140204578791547)) (leaf 137997233119347)) (.fork (.fork (leaf 53008689) (leaf 99509359386645)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4440469)) (leaf 55401045)) (.fork (.fork (leaf 4473321) (leaf 119311307448473)) (leaf 53582199))) (.fork (.fork (.fork (leaf 476933612333) (leaf 46977351692)) (leaf 46843117578)) (.fork (.fork (leaf 631) (leaf 456932729593)) (leaf 53957525620))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(incC false 21 43 9 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 17 35 5 (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 133606032564323)) (.fork (leaf 140204578824383) (leaf 54843921))) (.fork (.fork (leaf 4424185) (leaf 136904298930391)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 54319569)) (leaf 54303183)) (.fork (.fork (leaf 55528894341157) (leaf 1178586625400023222798062420060)) (leaf 4301323)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 48990863402)) (.fork (leaf 141302345244833) (leaf 112705378295877))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 130306960629963)) (leaf 4358453))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 136905775325399)) (leaf 4588031)) (.fork (.fork (leaf 53823291506) (leaf 117110136348821)) (leaf 4276563))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 62128917192721)) (.fork (leaf 130) (leaf 140200551833759))) (.fork (.fork (leaf 35738356211743) (leaf 4506059)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 4538837) (leaf 133606166782051)) (leaf 132507192058031)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 85221748859011)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 136905775554793)) (leaf 72019286728707)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 140202833862863)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 56367819) (leaf 123709622395033)) (leaf 136904298930377)) (.fork (.fork (leaf 58384693) (leaf 124806046703747)) (leaf 96217938927759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 1228113899115955196763739390064)) (.fork (leaf 101716972740661) (leaf 112713163448397))) (.fork (.fork (leaf 40132468775) (leaf 132506789388489)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 440556167885)) (leaf 645)) (.fork (.fork (leaf 64328477483107) (leaf 4260159)) (leaf 4391281)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4276531)) (leaf 4342093)) (.fork (.fork (leaf 52232775720983) (leaf 62127843434573)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 945862961526514563876414799934)) (leaf 53554823278)) (.fork (.fork (leaf 136904298930329) (leaf 62125695688749)) (leaf 4227441))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 112711552966797)) (.fork (leaf 6425) (leaf 106115288703129))) (.fork (.fork (leaf 42682916941) (leaf 1049828770395719859609753681960)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 116008879808643)) (leaf 70926889607285)) (.fork (.fork (leaf 35737416622125) (leaf 1109271653573455062323789299776)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53328528777233)) (leaf 35736342732817)) (.fork (.fork (leaf 404044489449) (leaf 46574649350)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4555259)) (leaf 130304007577645)) (.fork (.fork (leaf 141303956250817) (leaf 138005287166179)) (leaf 399212061403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 13 27 7 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC false 10 20 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136903761928345)) (.fork (leaf 138004481728715) (leaf 99509896421429))) (.fork (.fork (leaf 52228882915343) (leaf 4260151)) (leaf 121510330736837))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 851768033450251791294456725528)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4342103) (leaf 72019286745091)) (leaf 139104127393965)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 57826173)) (.fork (leaf 70926889525345) (leaf 30239724199943))) (.fork (.fork (leaf 4424177) (leaf 124807791796355)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 432904823479)) (leaf 40669405231)) (.fork (.fork (leaf 69823216672815) (leaf 4358443)) (leaf 47415999))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56498907)) (.fork (leaf 4424129) (leaf 141303419248833))) (.fork (.fork (leaf 57056031) (leaf 43891023967)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 54139323) (leaf 123708011454621)) (leaf 57645927)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4366867)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62129856700463)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 47834058006599) (leaf 846815668756377456688769843222)) (leaf 54122937))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 66524816023605)) (leaf 140202833862815)) (.fork (.fork (leaf 464449839883) (leaf 1010224360840251973481320742936)) (leaf 141304358969537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC false 3 6 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1158778375661147563935220793428)) (.fork (leaf 119307280507029) (leaf 58384705))) (.fork (.fork (leaf 139105067229307) (leaf 123709085573325)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 141304358985967)) (leaf 4301323)) (.fork (.fork (leaf 575) (leaf 105014032031887)) (leaf 50403315)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4456873)) (.fork (leaf 69827243729007) (leaf 4456849))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 66526963769429)) (leaf 4424093))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 460154348287)) (leaf 69823350956063)) (.fork (.fork (leaf 128106594902153) (leaf 53025075)) (leaf 68727732084845))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 70926889590897)) (.fork (leaf 49527799858) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 466060649233)) (leaf 52435179))) (.fork (.fork (.fork (leaf 455724622579) (leaf 58384719)) (leaf 4210987)) (.fork (.fork (leaf 53332689936415) (leaf 123708011454617)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 51272843340)) (leaf 51138609226)) (.fork (.fork (leaf 62125695672361) (leaf 97318390276241)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 29139004497941)) (leaf 45631544647683)) (.fork (.fork (leaf 118208171548823) (leaf 4260167)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 47245819920)) (.fork (leaf 58399683) (leaf 47380054034))) (.fork (.fork (leaf 4374827) (leaf 4489647)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 56335047)) (leaf 139100905971885)) (.fork (.fork (leaf 647) (leaf 625)) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 466194883345)) (.fork (leaf 35738356211759) (leaf 138003542139035))) (.fork (.fork (leaf 123709622493337) (leaf 52642485)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4563499) (leaf 141304358969585)) (leaf 105015105675311)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 125908377215173)) (leaf 55024167))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 114912858316945)) (.fork (leaf 4424105) (leaf 56515293))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4473305)) (leaf 653))) (.fork (.fork (.fork (leaf 4424189) (leaf 59930430972003)) (leaf 4391279)) (.fork (.fork (leaf 70926889607261) (leaf 4571575)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 132506252353743)) (leaf 4424161)) (.fork (.fork (leaf 4358513) (leaf 5218508)) (leaf 4473301))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 68725987057749)) (leaf 106114751766673)) (.fork (.fork (leaf 4309329) (leaf 403641787113)) (leaf 681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66528306044981)) (.fork (leaf 861672762837928402911926845516) (leaf 110512261243017))) (.fork (.fork (leaf 55220799) (leaf 85214097530899)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 43354087511)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 464852542219) (leaf 461630923525)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 13745036271623)) (leaf 68727329169461)) (.fork (.fork (leaf 136905775554777) (leaf 35738356146207)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4465183)) (leaf 127008023060679)) (.fork (.fork (leaf 53332555767837) (leaf 53332287234073)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 44025258081)) (.fork (leaf 4276533) (leaf 85218258296859))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 51133264076869)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 50467438656)) (leaf 140204578857083)) (.fork (.fork (leaf 66526426865689) (leaf 4522395)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1178595087880760525202285363292)) (leaf 139103053652125)) (.fork (.fork (leaf 70927023349823) (leaf 87421577420827)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 55941783) (leaf 141303956283609)) (leaf 141303956283625)) (.fork (.fork (leaf 4506031) (leaf 69827109511223)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4588013)) (.fork (leaf 931005867408065628105368862776) (leaf 120406926254107))) (.fork (.fork (leaf 55530505183301) (leaf 67627683438643)) (leaf 629))) (.fork (.fork (.fork (leaf 154) (leaf 120406925860891)) (leaf 68726792233005)) (.fork (.fork (leaf 54762930304) (leaf 51675545682)) (leaf 46440415236)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4587993)) (.fork (leaf 136905372803273) (leaf 44535120011273))) (.fork (.fork (leaf 132503030849709) (leaf 134702859460661)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4424173) (leaf 4538781)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 58022805) (leaf 58384737)) (leaf 57731139264581))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1188499817268455153417690808416)) (.fork (leaf 133605897822307) (leaf 423642669853))) (.fork (.fork (leaf 119307280507017) (leaf 57809787)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 38521659407)) (leaf 99509627953173)) (.fork (.fork (leaf 4276565) (leaf 70927023808609)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 734096635537178628)) (leaf 56531679)) (.fork (.fork (leaf 4571573) (leaf 127007486189767)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4555249)) (leaf 48699171)) (.fork (.fork (leaf 4325697) (leaf 69823216607263)) (leaf 1208304440598833875863278518376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 4522461)) (.fork (leaf 112711552868493) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4571585) (leaf 7147429601283)) (leaf 4473241))) (.fork (.fork (.fork (leaf 4489629) (leaf 54628696190)) (leaf 54494462076)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 62126769446957)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 1138976170883411369896294056012)) (.fork (leaf 635) (leaf 50042823))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 88520954912905)) (leaf 4210991))) (.fork (.fork (.fork (leaf 4571541) (leaf 62127843434569)) (leaf 4555181)) (.fork (.fork (leaf 4588017) (leaf 48158433)) (leaf 4424117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 136904835899593)) (.fork (leaf 57729259741193) (leaf 53332287348761))) (.fork (.fork (leaf 69827243728991) (leaf 48722395174)) (leaf 56892171))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 70926889607277)) (leaf 48934106603603)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4563499)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 24740957921293)) (leaf 4522421)) (.fork (.fork (leaf 461496689413) (leaf 4243741)) (leaf 4456945))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 127008962797667)) (leaf 4588001)) (.fork (.fork (leaf 437334549187) (leaf 643)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 431159780145) (leaf 132505178579089)) (.fork (leaf 85214097530891) (leaf 132506252353737))) (.fork (.fork (leaf 58384741) (leaf 138004750229731)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 62127843418185)) (leaf 49305453)) (.fork (.fork (leaf 106113677861009) (leaf 130306155323469)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 451160662759)) (.fork (leaf 1059748007188411278803332268172) (leaf 56924943))) (.fork (.fork (leaf 120407060602907) (leaf 112705378295821)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 58384681) (leaf 51337317)) (leaf 70926620958785)) (.fork (.fork (leaf 55761537) (leaf 4440501)) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 478410187567)) (.fork (leaf 841863304062539150880236142612) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 44535523156041) (leaf 47596229)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 414648984323) (leaf 132506252353681)) (leaf 464718308107)) (.fork (.fork (leaf 50601672770) (leaf 69826975031351)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4243757)) (leaf 4227373)) (.fork (.fork (leaf 469013799703) (leaf 4489713)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4424137)) (leaf 136904835801289)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4268551)) (leaf 62128917192783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC false 31 63 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 757673105447744466510940487698)) (.fork (leaf 4210975) (leaf 4292941))) (.fork (.fork (leaf 52617515) (leaf 55974555)) (leaf 405252596461))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4538829)) (leaf 29140078370853)) (.fork (.fork (leaf 127008828317795) (leaf 70926620893241)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 89619526868995)) (leaf 57449295)) (.fork (.fork (leaf 134704738771141) (leaf 4489633)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53689057392)) (leaf 43432789811215)) (.fork (.fork (leaf 4374813) (leaf 128107668906183)) (leaf 88521357615255))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 49076049)) (.fork (leaf 51132727140365) (leaf 657))) (.fork (.fork (leaf 140202833862871) (leaf 26)) (leaf 4456953))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 134702322327605)) (leaf 124808194449539)) (.fork (.fork (leaf 68727060930605) (leaf 46734412161093)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4334095)) (leaf 4309361)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4538849)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 4391293)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 76425118900227) (leaf 57629541)) (leaf 106113677893785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(monoC true 18 6 (by decide))⟩,(incC false 14 29 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b3e767836b11f228341f782d3182e027c6d285ea9d9f04942c58a971d2a32dc57d8d9f1b4217ac60b87b707de23e2766ccbb197e3b2e62e8e9515f63b264c38a969d8f347c60e4ec5871e12742a34ec38c462642760c2a712ed3afe29e8431028e246c6318717020a2e1408e8a889d7314f46e68dc71d713af6022832115c63af45698e331c7239d4255827507c628542af87c108853af6408866f1d76011419081790de63ad42a38443093a157c1cd8e7307c53aee5518741165226447594eb9990a00f43b8879119e20cf275bc4f90bd53ad60e485950f82188c759c4ab1c6209d2758c2d500f93abe5d18eaa9d5b1ecc755c9190a313aa67548cf119f20cf46e18c169d531e446e08dc9067a33cc60b4ea79cce39b4752c52f1ae624ba751cd751af23a862978e65125d3a7e74f8e4115a53a7e1cd8d7515a639a42974e9d84ea38e45694e9b97ba3a665a28e9798da105a74ac84d0e1d3a4e43286829d23106c3414e8f94661a0a746c64b0d053a2e0f686829d132d2c3414e878ebe1a0a742c9270d053a0e29486829d031b543414e7f84d21a0a73ec4a10d0539ee61586829cf320943414e77857a1a0a73ac68309ba0882739c68317260882738c68306a20882737c68312d60882736c6830aee0882735c68315060882734c6830d0e0882733c683044e0882732c68308c20882731c6830a8625a2730c68301d225a272fc68317f625a272ec6830ffa25a272dc7070f45396626587a29caf01cc3d14e5592d2210c3414e5392d2101c3414e5192d2287c3414e4f92d218b43414e4d87ca25a2725c60d12d139264bc89689c8f25a422785749c8b25a433d85749c8725a410885749c8325a45c085749c7f25a43c985749c7b25a419f85749c7725a44ad85749c7325a42b185749c6f25a408085749c6b25a440d85749c6725a41e885749c6325a44f785749c5f1a0c11e810e9c5b1a0c23c810e9c571a0c00d810e9c531a0c64b810e9c4f25a44ba845a9c4b25a42bf845a9c4725a408b845a9c4325a4543845a9c3f2f243d14e1d876a1e8a70dc9d50f4538662eb87a29c2f05f43d14e1595ce1e8a709c6f70f45384614787a29c1f22e43d14e0d89821e8a705c06b0f45382624f87a29c0f1e8c023834c9c0b1e8c614834c9c071e8c411834c9c031e8c2fd834c9bff1e8c0d0834c9bfb1e8c584834c9bf7116c06489689bf3116c5ed89689bef116c3f089689beb116c1c689689be718840874df1838e043a6f7cb27021d37b639f810e9bd70b740874de99202043a6f3c505021d3796052810e9bc72ecc0874de18f7e043a6efc483021d3776012810e9bb732740874dd9912a043a6ebc441021d3756532810e9ba715740874dd1821e303c53f4dcf821e0f1453f4dcd821e179453f4dcb821e2bdc53f4dc9821e1c2453f4dc7821e0a7c53f4dc5821e133453f4dc3821e01d453f4dc1821e315453f4dbf821e25ec22d4dbd821e046c22d4dbb821e2a3422d4db990f61e8a6dbc42f0f4536d652487a29b67116c32d810e9b63116c5ad810e9b5f116c3b7810e9b5b007422d4dab88b6061c0004da988b61bfc0004da788b622fc0004da588b613140004da388b631340004da188b621040004d9f88b60ffc0004d9d8b6a08826cdc15d0441366636c82209b2f09bc1104d95894e08826c9cc310441364641482209b1f0f841104d8d811a08826c5c7a7044136261ab82209b0f25bc1104d858af608826c1c221195a1a0a6c0c22111461a0a6bfc451044135f61108b890d0535ee11083450d0535e6110856b0d0535de1108c210d0535d611083d50d0535ce11089f50d0535c61108a0f0ae935be110861b0ae935b611081bf0ae935ae1108b210ae935a6287834c9acf02cc1a64d6597820d326b1c7cd069935861bf834c9abf268c1a64d5d8cea15d26adcb7d0ae935663c785749aaf0cec2ba4d5592ae15d26a9c5750bd225a26a8c5750e1a25a26a7c2a50ae935362ba82f312d1352e110817f14fd35261108ae914fd351e11086f914fd3516110829114fd350e640834c9a8307441a64d3f965e0d3269ec747069934ee173834c9a7314341a64d3797760d3269ac7c9069934ce1bd834c9a6326641a64d2f869a022c3d14d2d869a2e543d14d2b8f4a0d32694c34d06a61e8a693c34d0d121e8a692c34d04521e8a691c34d19521e8a690c34d11421e8a68fc34d020e1e8a68ec53f0699346e3348a7e9a33081c53f4d1796e229fa68ac55314fd344e07b8a7e9a23202c53f4d0f918629fa686cc5114fd342e2018a7e9a1329fc487810e9a0f29fc058810e9a0b29fc5de810e9a071f2c53f4d0194fe26840874cff94fe04e40874cfd94fe1ad40874cfb94fe12240874cf994fe00c40874cf794fe31dc0874cf594fe107c0874cf394fe28dc0874cf194fe19440874cef94fe179c0004ced94fe06440004ceb94fe2be40004ce994fe1c2c0004ce7869a0fa43d14ce583620d32671cb1506993386397834c99bf0b341a64cdd91de0d3266dc4ed069933660008b9d14fd335e00087ad14fd3356000836314fd334e595800099a302a40004ccf976a0002666c7c30001332e0148000999321840004cc788320002662ca2f0001330e0008ac308b5330600089f908b532fe0008b0708b532f6000871f08b532ee00084db08b532e6000808908b532de0008b9108b5) (q (ReplayFast.packedGroup 6 0x341457788df20ef0a645d88d2aa0eb025c23690738f2e41c660d82ad10a6146c768506f98ba2bea836d06b1fd6151c1458e9d0736188c4c89068a0d7390456950699a9a12ac7198ad2a0cf2ac451f50659f9226145d28782a0c719941115061936e0f02804cad71d56260c7da8e1f04ba2b146508f592011417e26a8976a0bb115456f505b8ba205d282cc0651c0e084a812cdb72049415e7b1821ca0ab087422550538a5e24bc7ee875ca0a323c40cb815aa09f0bc4826ca89046625f453a504b9b02138a824ca9d1a4e0dba771c581113e08ca765cecb1dc621f460b8dc90f21411e03289bea08b350c7878c030531410e7f88c16a083246c5448c63207f047438b8b85020940f67da8e1f194e11ac604832b0da200348044d9f9b3e17aa81dc6eb12760cf281ccb85206f04745444ffd9ffa32ca81acfcb09ee162419e804d1a863c3c47d8298a0673f141ae8aeb1eba069a818c45d2042084a817d01d15bd407e69e8fa519ea13ec80f88cea05b11940cb8afea0573f545968789188140a67c38a7a9d9b3e8476c4eb799823adc76650279e920db44ce84d49d5310c441984b30dd62fcc49d887d1d51405e7da8e0f02ee405a812c81f0425408e56b8eaaa0432dbc11a501f999a2ce280ec4551965406e4db8bf4a03325dc7c1901783ba29aa80ac9db10b60132809cf8f09f623ec4bb878d0c4e0132808cac91f2e035a807c1750ba21c4a806c245154230244698634a017121428e500994d6191c704500796de1192802c6650d25400e72b89bea003260c7554fff936e09b27fec45500213fee23585d100193fe6659845519413fde2568dab06bd3bae6788cf30f22305c43e8eea9feb2fcc3754ff3828e10c4765893b10fa1bac3c88cf91b46305c76b8ff198720b4a768c6c71da20b4c7f7cda31b4e3b5a7f6c4ab04ea2ca40984feb95a639047348e6f1fd63f744978d731af23fa27f5c8870b5a0c0c3ae838f093a3a7a7f4c52f07363a5c7f3c38f09393f967ee892e9fc70c0c1c7849d0a8e12fc3798bff15a632347348fe18b5a1d742974fdf99e633c46e68dcf1ba21e4460b8ed715120b4c61c86eb17e621f40a3891b18c636ac38b835f020a1b845c288ed02393f76636885e9d2f3a5c0f54e999d32032a765c0e51d953b3e56e8ece9d570bd47554fdb817e2f327ecc7d707093f5e4d485a49fab050455a4fd38d8209627e8c495006d3f3e63f88769f9b10b45234fcb8cae07ea7e4cb590ed93f1e18b89369f8b14ec0704fc397de1fc27e0c3a313893efe2e1816a9f7b12bc02a4fbb986a20b27dcc3eb14093ede30781b29f6b2c5c3984fb385a223ca7d8c4f301353ebe0908a929f5b1a6411d4fab88ea005a7d4cc9311153e9e21c8a529f4b2da43c04fa3864e253a7d0c54d01e53e7e32f8eae9f3b080c7574f9b96ca3aba7ccc7771d5d3e5e4a28eae9f2b21341614f93909a23927c8c84d09c93e3e75785170f453e3675780bd0f45387e70f8eae9f171af47574f8984aa3aba7c3c4911d5d3e160198eae9f0731ec7574f8190e63aba7bfc42b1d5d3df65218eae9ef719547574f7983f23aba7bbc3651d5d3dd6757897f1d593dce75785831d593dc67578a8f1d593dbe75786971d593db675782391d593dae75784711d593da675780151d593d9e7578c911d593d9675789230f453d8e75785230f453d8642680949ebf2e6c7574f5d8f563aba7adc3611d5d3d664268c829eaf22c47564f55896e3ab27a9c05f1d593d4661e8eac9e9f20dc7564f4d87e23ab27a5cead00720d326a1cd431d593d26756887906993d1e5f88eac9e8b1fcc7564f43874a3ab27a0c9c71d593cfe2e28eac9e7b05b47564f3b95b23ab279cc6e71d593cde13e8eac9e6b12c47564f339d5e22347564f319d5e10ec7564f2f94aa3ab2796cead0cc63aba795cead16d63aba794cead12a23aba793ceaf0a9e3ab2792cead01ea3aba791cead180e3aba790cead100a3aba78fcead07723aba78ecead13b23aba78dcead18923aba78ccead06360d3278bcead127a0d3268ecd1d1d593c5675683391d5d3c4e2b08eac9e2303ec7564f0f98263ab2786c8131d593c2e1e48eac9e13279c7564f0797de1fc40854f058fde194c35c891705de2ac40d68a3f15d63c0e29a80909e033afc0b84eff9bea37e47044efd80223bee22a862e9d373a6c74b8c6d008a1b3c1c7839b060607ac42f8ea29df326747568d431a7e3ac2768ced11d9619745258bf301ca1bac61c8ea89d8712ac76182749def3a5c63681eb071e12742a386f31de619bc4f28c1116f20f8c77a8e71116a24bc5ff885f191a1d742d64ef5848e38fc16f82749de738fc778caa3165209d2776ce9718da35ec6bb830303d6217c7504eef9d9633fc67e8cf71dde33f467b8ee3067a37046e28eed0f213bbe60b8dc31b920cf43c8887d01c93bb676b887d05a63bae5f98ee98dd630e2773cc8519fa33dc29e8771007a3b4a772ccd1055d3b8e765843101ca24ec43e86eb0f2230e46e58ee185a63b5a76fc98b137d3b763a086f30a8e3534022849d06420e6c0bc8e3b1db7188c13a4ed996d21e041a04ed7974e3b5c65b8cb915f617ac04f858a9daf3a5454b8125130e027c57d8cbd0bd53b5674b8c6d060607ac42f8ea69da70cf46e087909da31fd4765c2811d9f28341698ba71d9a3b3c65c8cbd1d95) (ReplayFast.packedGroup 6 0x21c4267907d8e9e168a84cd05d1019415651f866f1562204448b84cf18ae1d3c59b89e50b4606b45338871009a423e18984c301214216438848f212d3da67788a670099425e1898090a157127474c80d6a0eb304444b804ca1232dbc4e750958e9e2cdc2d181ad10e2429c189835d01213eb61d98ab30efe26e44c18eab15ae2dd465c8d1f183a25745ef8bd311021e64182868d196e3e8c6788a410a6e3e9c47189d3197625cc7d6835b011e3f1c7df83430a4e1e6c067856707220fe40ca894d1806350c67b82530d7620046638f17212a0ecc559877f137232e468f8c1d12ba2f7c5e98799060a1a3465b8fa319e2290429b8fa711c6274c65d89731f5a0d6c2b3839110da32546a18cf70d7620046638f171f9a2e845fc82bb1afe35346b58d711e5e3cec8488df714de41d465c8d1f183a1e64182868d19ee1dfc6bf8d531d360c847f58cb712ba2f7c4718fa719e232ec1ad8cc71ae23c5c6a18567072232546b58f2f1e763cd4798823f087a199c19688090e021eec4c18eab15ae25346018fcb1a4633246628fa120f642ac7088e59001e058c627890d133e00bc0fa90971ed2260c7558ad71cb2384465c8d1f183a1e64182868d19ee35fc6a68d531d360c847f58eb50886279474e8b7902624214847890313063aac56b8e591c22347c7358e711cea14bc4978ad31fba22d43ae8bff0b5a293c44389b10a8e035c3798ebb1652299c13a804d0ab614c44f98507211a411a847c3e31822157c3378897099e2644026874f0c4627cc2d1827510e2156c18985070122072c49883bd050e411a842ccf71b4638fc7ef908504e93da662b8917156228fc06d8da31b4e36a46d58df51bf638fc76b8c1706be19dc233827505a630cc370862318720e7c476899103ee3afc12885c912b23f7c1f18f6920e6245c5588a3f01b61b84533804d13e62a2434a84eb059612b44bb8f05188e2d9c847807e9ed30f1c42380b90a261ae40d686531eba2fac07e809120fe066c1ae8aeb056a1ca43d48a010ada24ac65782710c06045284bcd4d1c6e12aa855ccb91a3e30743cc83050d1a33dc3bf8d7f1aa635344df8e9d18ae245c5588a3f1b4638dc25590ab1d361dec83480db165204c45bc8dab06be41cc67b8fdf07c60f1c42380b90d72194c3f784ad09d61a5454450ab9c7e09d284acb631fa642547838d7f136a366c0388d911f92241c79d8afd1bee32e468f8c1d0686149c40a8f17198e350c601894d196e25745ef88e31f4e33c465d835b12e6023c84a8d4f1aa2348c6648567072211247e380cf0f3633dc78389b507f23f244838f4f14da3f4479d8fd90f320c14346877f1afe360c11f843d0cce0cb44c18eab15ae2dd46628a6f2156260c7558ad71a46347c7088e59001e141c0b181cb0c4a0ef46048265050e06042bc8065097a32644f981bd09fa139c4f587a90ab20cc4335802102561ef416c80610b9e1dcc43f8f730fd6302c4608401015e16844348b5117ca389c58786db0e4e15f42298c2311b2425c08c8e090c7e3da45eb8690a15726fc8558e0b1c1a112c4bb90551da20be46318717020a2e1411b82cb19ee1b8406d8a3f1562245c62b90991d360e6c3bd9069213541566d5835ea1573b4465c8d1f183a0d0c29388151e2e331c6a18c03129a32dc4ae8bdf11c63e9c6788cbb06b625cc04790951a9e35446918cc90ace0e442248fc7019e1e6c67b8f07136a0fe47e489071e9e29b47e8877f047e10f4333832d13063aac56b8b751f963e840078507039618941de8c0908ae12942bc8e27161e42ac7b38f691ed63db408c867720aa03f43f583df05f2297c60581ad18c6008446087170256287408287bd121a2e140e0899f046e12e401784eb139a07d45b0852b007e057c3ee81ab0c7e236483e835f095a1fbc32986b905de315c84c8e9b07361dec834909aa1573b440e583bd13be115c67b877f13063aac56b894d1f421e7c22582f918c61c5c0828b852156427462b90991d360e6c3bd9069213542ae476811d151142a63328844a14f30bc7ba8826a14b25f433e8564a14715940cc8082a14312140e5509f9cd639d42978ec595a63a5c76286f2a13b01443f786530d72245c1778ab1035a28fc06d85350dc202441af835d1c46131a84dc9e516f2391477a8ad3116a3bcc4a4866f093a30441c783e31d2e39ac29750999c7639cc76a83e3071e3044022866f0ef641a477850979f1e387c1494e279b7e389c7168e6104553dce7b88f731c1142567e3895d17be033c2b3839107f232546b58d6f1ae23cbc4da8f3b1f92241a849c13116f142467e88b52a11f2f1c77d82a8a11b072c2428286a1172e14844c91b020a1c5c63150878cde3042842c3e30c463044841c9910cdd3fae14581791fd6151a840c2651c1141fe515851f14be008409587bd038212e44e68b610d920534062820108220eb408c82851c0618744f58baf0ab21644198847d112541860498c5320c223a283ece211c4638943d48b9909ce308c1ac800aa0d312fc3798feb1291414e72884809d3b354c74d877b1a9a27945bc8e9d13ca2de41238d531d361dec6a682df20a63fac834894920f93a7674e827520a638c44818131095541f609884bf1651414e37988b51d7625243378887182216b41f18e6b1ce2414a83dcfd50b1d3eb665b8fad029141e656b86e51a86))) (q (ReplayFast.packedGroup 6 0x32ec7e68d971b3a3ab46fa8dfb1c8a391c33b883f08ce2b4c1cd907f0de603f42a38f751ede12741c78e97216a14ba870cb631fa6141c0e58625077a30247228e47050e2c2c6208b2d1ced43be86589bf20d21d0477885950886157c87750d99fd60d7c6fb8cb91a3e26e460e8cb71f4633c44ae8bdf148214dc7df89831d562b5c66382531a0a33146a1856707221c0c14c8b75129a1dfc7e590450f320c1434683430a4e20543cd888117ce1eec4368449032a348c67b8ab30d76274c1d988011f42436487080db216628fc6a68d7915623ad448b844318ae3a744df90e507c6433c2af8c1113be0f042678897077a30243a78b37009a2dcc5fa85a3035a21c4189809106ba2c0c7288dff1c02272c6d98e5312a542ce65c8d1f137230741a18527102a348c2b38391032a1eec4ae8bdf11021e6c3cc83050d1a33141298d050e06411465b8fa319e2290429b8cc71a860a647e5877f129a260c7558ad716ea37dc67b8d7f19763c1c40083b313a61aec559844917ce43647d090b31372260c7558ad71c5a39cc1cd909f1de642f2859c3e32166036c51f8ab1122e315c608866f20d23bca859c9bf219609dc7e380712165438676886e121c223b4705844b05f2318c38b8105170a04745444f9f9eca3e7c51d9060a1e3036c51f8ab1122e315c4f28b791c5a39ac7388e750a5e24bc5698fdd0eba16b444385470de63aec3378a6710220134267874f166e42542d181ad04da21c4604831307820244581835d18a6393413a8b29026238dc25550db9da21b844768fdf21b6382c22582f918c61c5c0828b85023a2a2286dc8ed1d7e32ec86d50ef899e232c3a786090b4616dc84b50ed9f7e3f1c5d082671b2a2d8a85cce1113063aac56b855b1c9a141c85090b8a1d7036c51f8ab1122e315c8348cf71ce6426c1cd509790e2425a874c6b721cf2cf42254e4b9c5a260c7558ad71c960ef42529095099e2044778866e9c97036c51f8ab1122e315c4f28e2d1c223ee44c18eab15ae072c43585071b463bcc3b1866f14ce066c408804d099e2cdc84a81ad04da0d7460483c111a6314c051807ea1bb0cac6064e518396141c1708e511fa63a4486e907b0252392c2118b52a1cb38b47358e711cea42f4297892f15a63aec86fcfdd0de63b6e3ae85470b5a221a859cfeb1a4641ec7e890b30b2a38fc76d50cf81b628fc558891718ae304422188970abe0134267874f166e168c0d688710626433a85ec0db147e2ac448b8c5713ca19bc5338811009a133c3a78b37212a168c0d6826d10e2302418983c1219f02441ae90cea1a722d448150d99fd60d7c4c18eab15ae33dc7d08e1121c2036c51f8ab121b235346b78d791d6a110c8698e2d1cd639c473a90bd0a5e24bc56984cf1fba20443ae866f0b5a3aec44390e2a1a70f8c84e855f099e1d3c59b85a3035a21c4189809106ba0a6c4ef83bd0396141c7e9833321a5436667b8cbb1e0e35fc6a78d8313063aac56b8e591c22341467b8cc91f423c5c06d8a3f156243646a88e1113063aac56b8e2d1cd639cc73a90bd0a5e0e6c56984cf1d2e427c408866f15463bc4481855b116a141c5ff81cb191a0ef43f190df217143661f1909d2176165422190d30abe3f4c26785070e9e42f459b81cb0b4636fc73081ad077a21c486c87f7062636bc6d9809106ba272a871c5470de5438665d86e111da3afc7ef90db9b46369c6d48ed7182e436c16983bd1872115c2e48959207240a422550bb9fd635444c18eab15ae39647088fd50c4609d471c855b15a6141c76e81cb1d320ef414390df00c9434e7df89831d562b5c65b84430abe133c86990bd1f9a39845b190bb1f8e09da86fcfd10a6229b47a780d6a0733b4417c8c630e2e40e40824fdf9b463f7a86ec1cb048612042835037a06e2e1286dd07320e223b4682895503960b845448dd30d2a047420482cb042a430411950d98886157c267874f0b4621c44c18eab15ae036c84e90d321760c4c51f80911562245c59b8c57035a30441ae8897053601344ef86e9077a25546e9509da18a27cc0cd804d0122009c189855f2139435e7c78ac8a1ab26dc37750299ec640a2869c74f0b4621c470889831d562b5c06d90bd062628fc73080911562066c48b8b3718ae06b4608835d112e0a6c02689df101a0ef42a881cb0e420aa4283807f1ca22cb473b50cb9f7e01c48658128a0d33a6c3bd9068a16b2cb403f8ac9216a234a868c48506f9433e581829aa177036c51f8ab10e9e42f459b85a31b7e08ac0d6887102220c4c1de809113be066c85d50cd8332020c59e4ead9f623ab2865cd9316c53abe6088c569d5b13d447a8ead03063aba864cfc704cd431e64f90c586e6430e0e48feb9fd60c8474dc0451d363b541c750c19a8634147d98dd303ba25dc85fcf350e2142f63a785a310e2036c84a8313147e09b40488ab11812066c59b83c1035a42ee1ae829aa1731d042ca8e591c223f542528287212a133c408866f112e3bc4026855b13e6019285bc5c912b142d64db85b0a167036c51f8ab1122e315c6088443112e157c02684cf0e9e168c438831301222c0c03789df07820ef4604811104da389c84ac0db147e4254558508f9022299c84750b190e224ca857c027009942b606d8a3f1562245c62b8c110886225c2af908f809a133c3a78b370b4606b4438908ea13b) (q (ReplayFast.packedGroup 6 0x43b63e88de1016d41fe7e18e269d3b161c3a9827aa1c33c5c6628cc70d76094c69190cb1a86341467b88011f463e8406d8a3f1562245c62b90e11d661c742fc82991a562ec46978d6315ae3aac4c189c1208a3fac6bc80db147e2ac448b8c571d3a26fc7088d4d1d6a110c83f90df07c630442af90ed0cde225c26782c5009a1d3c59b878911ae168c0d68871062602447cf84ab1322188c13a8acf1262411c84c806ea0ff26fc70880db147e2ac448b8c5713ca2de475d866f14ce2044608804d099e0f8c3a78b371c5638bc2d189a7035a21c416283130f12235c048814b1f3e147425583bd02620a1c5949047126209d2870cf17198a331c35d82531a46432c87050d988aa203286fcd791cd639c473a852f125e437c5694eb393ca2de46a68eb31af239343378c1107c639ac7388e750a5e24bc5698a2d116a24945ff8ac1149d3ace123890305be04c47594e4d9d7a16b444385470c8a353475d8fe31dff1bcc8364ebd8c8a14943ae8a2d1d4543be60883e2a197350c6828d690efe3b7e69582990e4623fc2ee50e19a46350c68282530d76331478b90e1208a1c0c2ee8391060a27a43918d2b1ace353a870cfeb01b628fc558891718ae348c67b825315661aec4008fa51f4633147d090e11382161c3a9827b21e234bc6b38d631dbe3f2c86580db147e2ac448b8c5719ee39ac739909f0a5e0e6c74b838f21de036c51f89a70e9e3af426750ef858a43bc06d8a3f1562245c62b89e51d76299a877c04d213626fc7088789137e38bc7168e2b1ba2373406d8a3f1562341446b814b0a3a0ef401d826304ca129426b8f5900fe317c623804321de133c59b81ad1eba0f7c7b88efea1970f8c608866f219641a44df90ed058a393402690d921863fac4df88d71c22036c51f8ab1122e315c608866f217212ac3e089910886188c2af84cf166e06b483f8e97071e12741cd8e3b04e941fe2978f8f20562cb47ce8e4aa1b3151c3798ad31c6638e425589910c4609d2870cd2304a61aec78b8cc5198e350c68290e11e2e33144c18eab15ae350c5d88d2b0bf2191406d8a3f1562245c62b8cf721b20f8c608866f1f5a036c51f8ab1122e315c6088ef30cdd438614c87030bba0e4418289e90e4634ac6b38d4ea1772b5c76f8eab1382260a84ec5ad1d4314943ae8a2d1d4143ae0b78ae118bd42e646b8e111c6a0e6c24e838f1d2e14bc7c7902b165a3e6c725c17515920cac3f250cb81b628fc558891718ae304475d866ea1df33dc75e4edf9a86341467b8cc71992331465c82990e0617741c8830515e6018c59290c99f7a2322726d0c52186036c51f8ab1122e315c6088027112e157c3e084cf09561d3c59b85a3035a21c41898091010a3e7e5cb8f9e9ee7235c7088f8f20562cb43778c0909321b442d88ac91ee636be6d78f58a1db431c86290c3066e0a8406d8a3f134e1d3c267855f0886009c3e0804d21da12aa878cd431992331478b8d2b21e22c347de8b4709761cf2876c1db01b628fc4d387d30c6221c40d6831301222e5c60f8f9ea1e3350c67b8cc9198a3c5c65c8d2b09be2c341c88b4715e612ec464873c9e0f350c682870309be41da76dcfe30736399c76d906a9f5b3f8c1cd906d1cce3b6e3798edb0a5d423e4a489bea1b3036c51f8ab1122e315c4f28b791cd639cc73a852f07362b4c3ae85ad191a2ffc45a8ef49a4736ac7f58d23198e094c6828cc51a8632e468f89b9183a159c1c88703053225343bf9045032a33dc35d89d3076620047d18fa106be436c06d8a3f1562245c62b89e521b235346bc8eb5215a0f8c7358e711cea14bc4978ad31fba1d742d688870a8e1bcc75d866f211d43667d183b313a61aec1298d1f137232e460e8567072206546918cc71a0a33146a18703053225343bf904510023fac7d0835f21b633dc86c909f07c642b42ca86231c7e09d286cc0db147e2ac448b8c5713ca4364779866ea1b32044267874f166e168c0d6887106260244261804d1de6299a86dcdf721b5427e739909f0735348e6d58feb1bee32e468f89b9183a08fc21e8667065a20243808cb71f4633c44ae8bdf148214dc4c18eab15ae331c1298d05198a350c2b383910e060a645ba894d0efe3f2c8228799060a1a341a18527102a1e6c45d80cf1102281c5e987bb08920fe40ca8c951a4633dc55986bb13a60ecc4008fa11e2e0d7c86c8fb91f5a436c06d8a3f1562245c62b8f071a9a35ac6b68d6f1ae235e474e8eb51e5e110c87883e31822157c3378897099e232c026874f166e168c0d688710626024458190ed1fd6260c7558ad706ba3f547088e591f3e12ac4c8862304ea156c7268507211a0192876d0ed1322188c13a85b70c122b1c864890703ca2cfc5fc8edea1db353471b84aa9e0f3e841d989d306be436c7dc8cf7100232ec65b8f071afe43b40a48d4f039a28047dc8cf71f42036c51f8ab1122e315c8778fb91f7e39cc1cd909f219638b471590b91c95432e86590eb137d43be1f18c110cde43bc06d8a3f1562245c62b8cf707c630443378d831f723efc4c18eab15ae332478b8fd51c22396484e81630e5242ec6278595121a110c44b899f0abe013401784cf119607d43a78b370c1224ac2d181ad04e221c43018313022a024465785b706ba3bc43d4856d056a4384708800f13063aac56b8e5914de350c6638cc51e2e) (ReplayFast.packedGroup 6 0x404288dcfb522331bc453550559fb641541c7502fa17a26fa870c7ef0ca6382c7b186451ca2133c3a78edb027e269c48b8a3f0852315c29a88e718224384048866f137e3bc40cd86b70ab640ba85ec085220d411e3228edb147e2ac448b8c5718223bc4337502fa05e411a835cea70a8e12fc3798bff20d62b4c85e839a9d470c0c74b8fdd1d453fae6a68feb088620442af866f07c6437c75d5117967a051a88acb13207143a66e9816f00fd426e6d38da31dae0b4c6d48cf71de6426c33789bf182238443c483e31b9a38ac7178eeb1512052c0a3897d0a3a19f41de8565050e0664032808321d1444e88884431022157c33783e3213e3bca888ce3f0b2a3a7c13a510f9f8a32c2870c6451db63a9c4f28b79048e029c4a490e11cd639cc73a852f07362b4c3ae80690b5a443a870c3e3182219bc5518ef1120638e4870510f991a03b2884c749221231f2886cd4f1afe205438d822ca217199411751058bb61bf48825109823e1822883ce0b1ec61e2435b902f00c944160d683b70099440e7eb89209e0f1d3c4d382c49dab3a643f18e971daa14bc1cd8e691e0d438e8718ad2a203311c5b38634a1ff18d487ed02d0f1943ee544897d0cf943e606b852f1d2e1f8a77fc4bf17fe221c64685471dfd43de03f849b18bd3bde4978e651cda39bc297839b1dee2b4a82ace9720aa14ba87ac8f11eed43ce06d8a3f15622cdc0d6835d101a25b436b829b212a1b7483f4e4b9f1e38445968e4b2055421e3a785a310e20c4c04880db18f2239c51f8ab1166e42540d686d706ba15440738eb4a197391477a8ad31d6635cc6ba8ea72196151c1f186f3210d4186779866e9d6727945bc8ef50c8a3acc85d8edb07c6421e7799086a14b020c0b381990e5a4292865ce711ce639d4497839b15a628b445a8525219542f66468e6f1bff16b44978a2d0a493a9e3228303071e221c24e85ad073614943ae8a2d1d4d394676d87410b2a110c408855f0cde0f8c55190bb12053ad62e68e0702e543b67e290eca0e71a548395071842a41c274dce9b0ef53b4617c8ed09fd73fac75a50c3a1861f0274fcfeb0c4540be81783489e072b845e350e5912e43940268ab113b628fc7814fed9c6e38fc7f64ea18c8a3a827f1c645097e3f8c3798bff15a63a7c5278e6f216742cc56050b59a9a38dc71f8f65095609d42758b29216a3fda836cbff191a0e6a878d0f118a53b7608680030ba22292867c35f0dc223b283bcf8f1cb63e745649033072642e622a86d6a1ab3e1c5b38e130fa229ec857ca211f3717440014f65a0e61a545444e359f9e21d46c982569c6725dc0f984d4a193350c6828cf7198e33246628cb91ad21dfc86482989e0f2b4c24e90e2a1931c0c2ee8391060a2bcc03190c90c3d43c62aa90631719436e7ed86faa17739ac7398e750a5e0e6c569875d116a432e2d68c8d17fd438645a8ad29a472acc35d8d2321c2432c85d90cb1e2e331466386bb04a6348c4e983b31f463e8413d875320f2161c5ef85ed21b542ee56b8eab2176260c4a689c121e2359c783866f1d873fac71b8e3f1d85431651f8534a18f04fc16250e58886225c2af804d099e0a5c59b81aca0ab073c82f4f079e0e41cc67b89d3100232ec37088ed1d7e3f7c1f18c1118ae368c6d38da91dae305c1698c390b92256478284ad09d61a545444f079b560d7a86dcdab1bf2436c1af50cb9fd6438478b8cc5198e1aec1298d23219633dc55988011e0e2b5c7558983138242ec8788c03129a359c82a90e5218e430c8628f0715ae3aac4c189c101b628fc55890e11e2e331466386bb04a6348c8658cf71566200485d90f11f96300c6978d671ac638cc82a909f1d7538ce1f190ad066e16543e082a10e8212ac8348e331c6a3d944df8ad3073638443798547093a0e3c74b852f1f3642bc4388313012228ec86a90b909860b1483b81aca1ab0134013855f099e1d3c59b89a7035a0b145cb8789010a024c86a9046a1cb3ad475d90ad21be0f8a86ad0d511d141de31889a6a15f431c86283370542076c2d187d30e9e0b1426790b9215e157a82ad05501b53c1e06d8a3f1562245c62b90e11e2e331466386bb04a6348c8658d431a0a33dc4008f071d661c742fc90769e0f3c5c6628cc71e0e0e444f48fc91a86341466490e51e2e33146638f07072227a48658d43219e036c51f8ab1122e315c6828cf7198a1c8c2fc83050c8a17741819045071e353c76e80db147e2ac448b8c5713ca2de47358e731cea14bc1cd8ad30eba16b46468bff116a3bd276ec3e3215a30442ca866f0e823b747f1906ca19f34ac6b38d4ea1cb3f144a682990312149c1a78cb11eae353a859c92f145a2492870cf17198a331c35d82531a46350c6828cc921c23f144a682990e0606242ee83910a4e0c144f4834f0e4634ac6b38d4f21db35ac6b78004a177094c55990baa1c3348c1298ab30d76274c1d98fa321c243b478b8cc5198e3e8413d875320f2161c5ef85ed216637e486d50b39b560d7a876cad71d56260c4e090f11a5e43b46d5835ea16b04c43f7909996f2194c1e386b9108e02e2876c9d307663e946628fa119761b844768fdf1d7e34146d18da71b5237d46fb8df91dae305c1698c390b92256481c844b1c163e1c8148457114e000c1de8c090656255424c86d114423d647048f6f21da374a7cfc55f099d)))) (q (q (ReplayFast.packedGroup 6 0x32ec6d18dab06be1b844768da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a882a908ae0ef44aa880119c23c3c6a18d050bda309c5ef86451d4e3acc5778edb0eba315c14c8ef30a5e245c7e58a67156204fc6e98a3f08520b1429a88e70122396c71990eb90b601344ed90eaa23333dc1f18e471c8a37ec6fc8df71b52369c88e911f0e8614bc74b838f093a151c3798ef30cde304462b8917027e0b145318e76a023341426888dd060a191475083cf0eba44742978f8f223e374c0a1911b12ed348e69186e51d56260c5a689b90c9a27041298ab30d763e8c4e983b310023e846708f0f1a86341478b90111a461b947558983169a27041298ab30d763e8c4e983b310023e846708f0f1a86341488c91131aea35946c682990e060e444f48d4ea227036c51f8ab1122e315c4f28b7919ee444c6a68ec31fda19bc86f90eea22734bc06d8a3f1562245c62b8ce11e1e350c6828cf71976368c6d38da91b563acc76b8c1706be1c7416982991872444c26788cb0e9e2cdc2d189a710e231e416289330626239c0b380910e5a18ec874909b1abe3b5484f83e318223b0c3374ed593ca3fb45bc509b9f924444723839b13ca2de477a8e4515a622d45ff8c8d1f9633dc7598b8f213641a484f8edb0de63b544df83e31fba151c608849d112e0e3c8828e9701ae14bc732892f151225f433e85650332020c88489db1c9625647b685c9220e14f422591170861442602683b7169e44240d650e981b628fc67b9113099e1d3c2d18c7911ce2ac448b8c571a5e43a46af90f3213e0f8c6088ec30cdd43ce06d8a3f1562245c62b89e51fda2de2874c0db147e33dc88984cf0e9e269c16285a310e20c4c048863b0e5a44446d48da71f962ac448b8c571d66309c723839b1c8a2b4c6fc8df71a86341484d9069213e1bcc4df83e30a8e38443c48c11093a225c1c78e970a5e43a41db90f30aa21e2c50b8adf1ba61d0c0328c4103ba1adc7ed905f222a112a874ce11009a2cb4815828702ea0ef419589550e2643a288cc0db147e2ac448b8c5713ca2de469186e51d56260c4dc86bb19c2350c67b8f171a5617e48655011a02235cc6ba91191aea33847878d431a0a35946c682990e060e444f48d4ea23334ac46f87230bf22f7c182906b0bda177414c80f1064a36248915011a022354c88c501199ee3f7c1f18ce11e1e350c6828f171a56137c46f87230bf20e445ef830500122eb42ee8299202235e475e85ad110e151c7f190b4a0233f2c322830319ee3f7c1f18cbb1d4e35fc6d18da71b5236ac6fa8df71c8a391c7b28eb31dae305c1af8ad3073613ac62b82d30dc23fdc48b8c3911da1fbc5588ebf0ca628fc21485c90d7204fc29a88e72072256405c82c50122112c7c388471c1629ec1e388a716f2302477a85b1116a2ffc4a48c8d0b5a1f8c3ae852f1f1e396c8178fd502523f6c3b09010a24733dc7ef83e31a8632ec6d18da71b5236ac6fa8df71eca3bcc76b8c1706be13ac33782d30dc23fdc6088c3911da0b2c3f78c571d7e417c32985c90d7240e44ac80b905de112c7828847035a0f1c7ae8a6721aa0132719ccf71fbe0f8c65d8da31b4e36a46d58e451eca3bcc76b8c1706be2b4c275866f05a61b847fb8c11187223b43f78c571d7e194c48b85c90d722ac409f903912b202e451f82c508963e1c4238535078e02445bc902f1dea252445a4d539aa6353467b8fdf07c632ec6d18da71b5236ac6fa8df71bf237ec7228f65216a3b0c76b8c1706be2b4c27586f30cde0b4c3708ff70a8e304461c88ed05961fbc4438c571d7e194c2d689170b923af409f903912b2309c162844b1f0e382c53d845719660ef42a88955039603743908ca1223a447c3a18a631ced448670f911aa23344647ef8ce11e1e32ec6d18da71b5236ac6fa8df71eca3b5c60b835f09d60b4c3708ff7187223b416587ef1d7e172481c895908963e1c7058a7b08ae229c65983bd181215444aa85b11942391c1cd8e4515a633dc1f186530d7202e442383c716f2357c8908cf707c6194c35c80b9108e0f1c5bc8e0b1f0e36a46d38d5f1a5e350c682871d184e0a647e58e33093a151c3798feca243191476d8feca23f411c88ecd0521822a246e9811d081241c411950479a8634147c78a891ba6047488d907112ee1c4479a90558466438650189c29c67350c682838f1d320c0c74b8e32a23334bc67b8fdf07c633847878d431a0a32ec6d18da71b5236ac6fa8df71c8a391c7b28ed7182e0d7c569839b09d60b4c3708ff7187223b416587ef1d7e194c2e486b92072256405c844b1f0e211c7058a7b078e115c4538cb316f20ef460485511dea25542d88ca1116a44647058df71bea29ec659855115be1fbc3298cf72226133c3a78e47073639145698d43027e269c8708917147e10a46138c570a6a239c60880910cde3bcc83486f3137e151c0cd86b707e6415424e5119858a44647058df71bea29ec659855115be115c1de872119ee444c267874f0b46391c7228e3f07c6350c51f904718f22ac461388e7122e315c608866f1de641a476d89bf1fba10343c48c411dee3f6c6c1905f039e39da88cc535012240bc4a48ea7093a1c74613838f1d320a641818e971f9638ce7ee852f1cca3e3c4978dd31c663ed40ee91189c673e3c82f8e331fb6) (q (ReplayFast.packedGroup 6 0x3f7c1f18d2319c23c3c68290e921de260c75586e52136431c8648515208d426e87789831d5643a47ef8f6509d63fdc3f78653076632ec6d18dab06be1b844768da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a88ca108ae0ef44aa82cb1a4633847878d052136411c69e89771c3e374c6f7911aa13736a46d38d0519ee3acc62b89172135411e56b86e51f4a350c68288dd0e3a38ce59c8241053143be87483b31976368c6d5835f0dc223b46d48c171b4e3b5c1698c392072112c4e98ebf0b9225647c38e0b1f4237dc6fa8a7b08ae0ef44aa8f6509d63fdc3f7865319ee3f7c1f18ce11e1e350c6828f171a6a165c87790c70e3a17e46a9829902b2363469550efa1d2165c7ef8f6509d63fdc3f78653076632ec6d18dab06be1b844768da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a88ca108ae0ef44aa82cb1a0a43bc7198ef718ae245c09f82c50eaa374a719d0e90b2e34d467b8fdf07c63d942758ff70fde194c35c80b9108e0f1c5bc8ef51c8a2b4c45a8bff076632ec6d18dab06be1b844768da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a88ca108ae0ef406e89550596391c6fd8d2310023e94670839b191a16b48088b391c6634d47ef8da71b5237dc6fd8dab06be1b844768f650596274c65d8c171b463b5c1698c391d7e17244ac83b32072112c7c38e0b1f4237d453d8457077a255406e8cb30aa2328467b83e309d63fdc3f786531c8a2b4c8748d05184e447c2978e97071e12742a386f31de619bc6088c57122e04fc16287551ba538ce3228e330eba079c2979113208d431e6ba8d731b52369c8358ef30cde30446e98c570eaa245c8634d539976368c6d5835f0dc223b46d48c171b4e3b5c1698c392072112c75f85c912b23e1c6fb8df514f632cc2a88ca108ae0ef44aa8f6505963f7c6708f0f1a86341438e8c270532362482f8e1f2236374a877cf6509d63fdc3f786531b52369c67b83e31a0a3534761866f1822315c48b909b827e374c3aa82c4a1d3391456983b31976368c6d5835f0dc223b46d48c171b4e3b5c1698c392072112c4e98ebf0b9225647c38e0b1f4237dc6fa8a7b08ae0ef40e589551eca13ac7fb87ef0ca633dc7ef83e319c23c3c6a18d0521d235cc6ba909b0e3a0a643bf90011e1e34146708d430e3a0a646c685f913a60ecc4008fa11e2e34d48018e471aea0e6c6b98cbb1b4636ac1af86e111da36a460b8da71dae0b4c61c903908963afc2e489591f0e382c6fb8df514f632cc2a88ca108ae0ef40e589551eca0b2c6fc8fdf19c23c3c6a18d050e3a309c14c911d01e20c946c487432246417c3798e1f1f6a151c339849d1d0a43ba84dc6b90172211c1e38b791dea391456988b517fe391c1cd8c8d0b5a14946fc8df71b52369c8358a2d1de624bc3378c111ba6315c03c89170e8604fc53182c4a1d30ecc65d8da31b560d7c37088ed1b52305c6d38ed705a630e481c844b13a63afc2e489591f0e382c7d08df71bea29ec001832b1442229c60485b10da2115c1de8721039625547b282cb1c8e39146fc8fdf100234148748cf71fbe0f8c7b284eb1fee1fbc32986b90172211c1e38b791dea391456988b517fe0ecc65d8da31b560d7c37088ed1b52305c6d38ed705a630e481c844b13a63afc2e489591f0e382c7d08df71bea29ec65985511942115c1de872101ba072c4aa82cb1c8e37ec69188011f4a33847878d431a0a3c5c69a909b1a6a391456983b31976368c6d5835f0dc223b46d48c171b4e3b5c1698c392072112c4e98ebf0b9225647c38e0b1f4237dc6fa8a7b196615441548ca108ae0ef406e81cb12aa33dc7ef83e31eca13ac7fb87ef0ca61ae405c8847078e0b2c6fd8df91a4620047d28ce11e1e350c6828d4d1aa642d47618fb320d21bcc3378a670e86151c608888718ae16b448b8ebd20222ac409f871d1672374c51f82c505323f0429a87891f96024487589bea1370e6c84d8c8d0b5a404459c81e71c661c742fc8c27053244640119002a13734d467b8fdf07c63d942758ff70fde194c35c80b9108e0f1c5bc8ef51c8a2b4c45a8bff076632ec6d18dab06be1b844768da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a88ca108ae0ef439080dd039625541658e471bf637e46918fa519c20e6c64685ad20222ce4889911d22321d0c77b8c570fde194c7228e471bf637dc6d48da7122e04fc1628a6320aa34140a189771c3e446c6e950e993060b842838eab1f663f4c74886e515ae2a246e98e77023a07742048de51bd63e3c72d907112ee08cc1768e091a7a43047ba84b51aa60f3c6138ac9060a38cc7ed84ff1faa358c0f38128a0031b9480050ef871e24bc7ee8302a00705646954e3399ee3f7c1f18f6509d63fdc3f786530d7202e442383c716f23bd47228ad3116a2ffc723839b191a16b43228ea71db61d744a48e33200614ba77bcda91b4e33dc1f18d05182219bc7798edb1fba3bdc0a189771c3e446c6e950559a0a33dc54481df1ba604747c7911b20e225dc24b9054a2273f0467b8fdf07c63d942758ff70fde194c35c80b9108e0f1c5bc8ef51c8a2b4c45a8bff1c8e0e6c64685ad0766) (ReplayFast.packedGroup 6 0x30447e7874d07c638ac738807f1fb6417c0ac81431a5624bc6c68fdd217635347f64ef79e1e3eac6828ce11a861c7414c8003065628846598551157e229c604826d08ae0ef40e589551eca13ac7fb91111c8e39146d48da721d2036c51f8ab1122e315c4e988011f4233dc5698ef71c8a2b4c7878fab1a0a33846a18299114e30241368457077a25548888e4701b628fc558891718ae33dc5b386f120223bcc3798547213e35cc6ba80f10736013424e8897071e304418183e31fba39c44974ef792ee447c77986f30a8e431c83a8d731aea0e6c24e838f06063f744978e7107c6374c6088de11e05432e4f290cb16f141d677991111a0a33dc86f909f07c62b8483a50c7a0d23c3c7d58d0519c2350c38e829911ba44442218df91bee43a406d8a3f1a463e9467b8fcf208a03c421a86e521be378c6f28eab07c6260c2af8d350e86133c59c874f17b2216c4d390c70589447e7d58da71b463b5c1698dab06be36a4337901110222b842678eeb0e9e051c2d18a89123621c463189330e2e059c0828b13023a2e1284fcef31b52369c6e990dfa1be427a808cf0f1a0a33846a182991f96036c51f8ab1122e315c4f28cf70cde299c4088c11009a133c1f19045076e1d3c59b8e2d035a168c4388c790626239c048912395d642527efcf55196143a61d98fa113a643a47d584fb1fbe1b846d5835e9dbf239c7ac85011a5e38227efcfdf197623b475f8d051b46369c6d48df51bee3d9476b8c1705960b4c4bb8c391c3e38342e4895920723e0c2258a7b08ae32cc1de855112aa32848648a6a9d4b16b4292875d145a3a92719cfbd05393b1e57089db178d439674487429e07225c0788325009a439478150799f4a33847878d431a0a3c5c65c89831d561b9456b90791d8e159c1c888490e0638ca83ccad70dca3e946a18d0520f22f7c62c8b3904821a8c76f4d53916a0b7a88ec917027d411e6a18d051512374c4be912114ea08cc85fd0bf12ed430668290c11512374c4be840914ea08ca75dcebb0cdd431e3c489be9d670ccc3a1511b872200246bf509b954619ba874c3b31976368c6d5835f0dc223b46d48c171b4e3b5c1698c392072112c4e98ebf0b9225647c38e0b1f4237dc6fa8a7b196615446508457077a072c4aa8c611eca0b2c6fc8fdf1a463e9468290e91f7e426c69a8d3d12ee387c86482e1223618da84dccf71fbe0f8c7228ad3213616b429290e91eca13ac7fb87ef0ca61ae405c8847078e2de477a88b5076632ec6d18dab06be1b844768da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a88adf059637e469188011f4a33847878f1719723acc6b98d75218e0ecc65d8da31b560d7c37088ed1b52305c6d38ed705a630e481c844b13a63afc2e489591f0e382c7d08df71bea29ec22b83bd12aa3d941658fdf1a4633847878d431a0a3c5c38e85f9184e411c14c911d1d5636346a990031305431e5168ea720d624bc4a48ef30cde304462b8917156228fc21485350122431c7058fc1029e031c47389bf1cb20ccc35b8064a18f2ce44248c59218e35d46b98ce11e1e350c6828f1718b2134446e8bdf060a41ac57788df079e0a646c680f1064a3624695815922453ace67b83e31c8a2b4c84d85ad1eca13ac7fb87ef0ca61ae405c8847078e2de477a88b5076632ec6d18da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f632cc2a88adf1942115c1de80dd12aa37ec6fc8d2310023e946708f0f1e2e32e47598fbf076632ec6d18da9182e369c76b82d3187240e422589d31d7e17244ac8f871c163e846fb8df514f6000c1958a211966154456f82a91942115c1de8721048603740e5895518c237ec6fc8d23100233247d28ce11e1e350c68288dd0e3a17e4613834b208e2ce414c911d1d563f040a780c717b2260c8088fcb1b4e36a488e8e4515a633dc1f18f6509d63fdc3f786530d7202e442383c71c8e33847878d431a0a3c5c88f81591a5634bc77b8d4d1ad635bc85a89111d8641a40e98a67137e0c14026833308e610dc7e2845f1ba639dc7e48ae1165a18d277bccf707c61fbc32986b90172211c1e38e4515a6382c7c38e471c7e37ec6fb8da91b4e0e6c77b8c57122e2ac451f853501223eb44ed90551fa6360c0a18481220225da82ad0551d0a3a3c03f4fad809a299c7798fad20d21bcc7ee89bf0a8e0ccc35b849d125e0fcc1c781431d2e25dc0e7852ea23f369c6d48e0b1f0e3d942758ff70fde391c7228dfb1bee33dc1f1911f0a5e444c74b838f0ca61ae405c8847078e2de477a88b51c8e391424e8949137e0ccc73b5113873642d483489bf066639da808c7430c6e378c6f48a8905da04747b790712236406485f90ee9d6719147598ebd0eba315c7538edb0a5e245c4a48ef31562299c51f84290a6a02448088fc1029e031c5ec88e7137e013472c86b7165a0fca808cb391092316480890c6a19307746e950c787222f7c4c185671d56307483c509b9eca13ac7fb87ef0ca61ae405c8847078e2de477a88b517fe391c4438c8d0a8e0e6c37990b4a17f125c85f50ef938608ca874c3b31976368c6d5835f0dc223b46d48c171b4e3b5c1698c392072112c4e98ebf0b9225647c38e0b1f4237dc6fa8a7b08ae0ef44aa8f6509d63fdc3f7865319ee))) (q (ReplayFast.packedGroup 6 0x391c7228df71bea43a406d8a3f1562245c62b89d307663e8467b8a7b08ae32cc1de855112aa072c06e8721157e3284154901112b2172429e8ebf0862051c48d8c630e2e041475c866f112e3bcc5698f650de6151c86f84fb11f601348098d731aea0e6c24e838f06063f744978e7107c6157c267874f0b4621c449981671626431c4bb50dfa1d2036c51f8ab1122e315c6d5835f197636a460b8da71b463b5c1698c3913a60ecc7d08df71bea29ec80889590b923ae43378ef31c8a2b4c379854708ae0ef44aa81cb01ba1c846598551157e32841548ebf0a7a10c40a3891b18c61c5c0829111112e3d9467b90cb0e3a23747238d2310023e946708f0f1a86341414c8fcb21be35cc6ba877f064a03c41cd86e5009a1274755838f13060c0c69a8fdd167224bc7e08e7107c6374c85685c718bd437e7878cf721d2036c51f8ab1122e315c865871d1a0a33846a182991f960ecc7d08df71bea29ec22b83bd12aa072c06e87211966154455f8ca1055232ec6d48c171b4e368c76b82d31872274c80889590b923afc29e8431028e246c6318717020a36ac1af8eb90cde444444b8f651de641a43218c2711ba110c7238e3f1bf637e46918fa521be427c54483e30abe133c3a785a310e224cc0b3872d162625f453a902f009a43247da8d3d167241e47e090bf046643044e185c101b237a46f68fd70e86317c2058e8916da07a2864c9771c8a2b4c37985471c8e387c3c68a6b0326447c4aa8da91b4e3414864501391f6013427d8cf721be0f8c2af84cf0e9e168c438893302ce2c4c80989771cee431e70f850b0f1940be40090e90b4621c4189809101b631e451f89a70e3a237469183b31f423e946708d05208a1b944738eab130634d459c885b17b226fc1628e59205d3d967878cf721d2036c51f8ab1122e315c865871d1a0a33846a18fab05323f2c77988dd2222391c7228df91bee36a46d38d2310023e9456986f30a8e3d946b98d750efe0c94078839b0dca013424e8eab071e260c1818d351fba2ce44978fc11ce20f8c6e990ad1bce378c6f2807f1d0a1d0a7b2cfab1de633dc87480db147e2ac448b8c572196309c88884431b560d7c6fd8df71a46350c68290df213e2a241f18de11bc637942af84cf0e9e168c438893302ce1cb4589897d14ea43bc7b28fab20d233dc87480db147e2ac448b8c5721961c7446e8e471c8a37e46fb8d231f4a33846829045218e1b9470f8fb50ce63aac4c18d350e862ce4742885b1cee073c4df4f65809a27444bb8ef79a7a42fc83c4eb999ee204460884cf07c61d3c75c85a3151226b4438875712664292808d0111de63bdc001832b144232cc2a882a91942229c60486d10932115c1de895519ee43a406d8a3f1562245c62b90cb06963d942758ff72222110c7238e451b52369c69189d3100233247d08ce11e1e341456986f30a8e363427d8d0d11f602ec74b8d731aea0e6c24e838f06063f744978e7107c6374c608855f112e133c465804d0e9e2cdc2d188710626024482f8ec7035a0f9c83a4e979c8a2b4c77986f30a8e33dc87480db147e2ac448b8c5721960d2c2b9871d2222110c6d5835f1c8e37e46fa8da71b46274c4008cc91f423e946708f0f1a0a33c465d90df213e2a241f18c110abe225c267804d0e9e2cdc2d1887118f224cc18981670122417c4ed8ec7035a1f446f58ded21da3dbc890839b12ee1274589838f023a3a5c5c2852f020a1c5c631891b028e3b2c81a8ede9b1b39145698ef30de6151c001832b144232cc2a882a908ae0ef44aa8cf701b628fc558891718ae432c38e88dd2222391c6d48da71f4a350c68282991f9636346b98d750efe0c94078839b0dca1274755838f13060c0c69a8fdd167224bc7e08e7107c6374c60890ad1e06225c6f68c5f009936367e58ef300060cac5108cb30aa20aa422b83bd12aa444422180db147e2ac448b8c571a0a33dc86f909f07c630442af8897099e1d3c59b85a310e231e4189809120be06b44a683b711ce013458189db1d8e37b462f50759eaa1824002856f196140d60268b03206a317a82fcf5d15d61f4288fd0df1ae635d4497839b1fba402624e8303071d404677b8cb30aa20aa467b90e901b628fc558891718ae432c2b9871d1b4e368c76b82d31b560d7c6fa8da913ca274c4008cc91f423e946708d050cde299c4088c11099e0f8c3a78dcd1c5238ac2d18eeb151221c463c814712660c4c48d81670122318c38b8105170a0474589901109f6343447d80bb12ee01344ed8c5f1606239c8048d2f0a0140463378811099e1d3c2d188710626024406d8c7919ee28fc558891718ae30441f18e2b1c522cdc001832b144232cc2a882a9114e30241368ce11e1e350c682829920223f3c4ed87d118be3d7458181ad129a239a77bccb30aa22afc4538c0904da115c1de81cb12aa33dc87480db147e2ac448b8c572196309c2fc871d11ba348c4008fa519c23c3c6a18d051e2e3eac77b82991f6a34f459c90791f82447c863905f20ea36246c6900309a9417e7878d0519c2350c7d582991f96036c51f8ab1122e315c67b866f20222044608874d099e0f8c7168e2f21be1dfc1929086a23f3c3c67b80db147e2ac448b8c5721961c746828ce11a863eac14c8fcb1f6a32cc2a882a9114e30241368c270bf227945bc8ef51e2e3bcc3379011223e) (q (ReplayFast.packedGroup 6 0x315c8658c27197636a460b8da71b463b5c1698c392222110c6d5835f1c8e391469189d30766350c77b90111e6233dc87480db147e2ac448b8c572196309c6d48da71b463b5c1699111088636ac1af8e471c8a348c1d98d431f063df47c3844b1da240e48528c630cde1c5c779810515a62a243798547223e0f8c2af84cf0e9e168c438893302ce1cb4589897d12ee29d469e87110466125c83c4ef792b2172429e8ebf1d7210c433781471de6246c5698c6315121bcc38b8547020a447c1f1855f099e1d3c2d188711266059c3968b1312fa19f453a85650332020c59e844b1f023dec4bb8ef7046543be7c090cd8aca43342255011997636a460b8da71b463b5c1698c392222110c6d5835f1c8e391487480db147e2ac448b8c5713a60ecc4008fa11a0a33dc808844b2072429433788971de62b4c37985471512447c1f1855f099e1d3c87785a310e224cc189816701221cb4589897d0cfa15940cc8083167a051c2188eeb0a7a17244ac904509f6343447d8977009a387c4ed90131ae635d46c0839b093a0e3c1818fdd125e171c511850b041a22646508465181215445b790bea02736a46d38da31dae0b4c1d99011089643a406d8a3f1562245c62b8dab06be42943378ef32222110c67b8e471c8a2b4c3798547223e0f8c2af84cf0e9e168c438893302ce411481c8b1309f625dc70689d3197636a460b8da71b463b5c1698c390766404422590e901b628fc558891718ae36ac1af90a50cde3bcc5449111088633dc7238e4515a61bcc2a3911f07c6157c267874f0b4621c449981670e5a25f433e85650332020c59e8147086214f42e4895910020c4c0488897208a23ec02689db20722c4c27d89771a1a3bac8778fa11a0a404c44c8ca108ca40d4604855116de39942e3850b217d40d64e98cbb1b52305c6d38da31dae0b4c61c83b32022112c87480db147e2ac448b8c571b560d7c852866f1de62a24888844319ee391c7228ad30de6151c88f83e30abe133c3a785a310e224cc0b3872d12fa19f42b2819901062cf40a384310a7a17244ac88010626024444b904511f601344ed9039162613ec4bb8e1f1dd633c476590ef21961c746fc8df51f423e946708d05088e22646508465077a30242a88b6f0e421264368862f15fe39dc76386271bda40d44278f591d02382285fca090c5e2bfc512884f20be2c0c47b501399ee2b4c3798547223e0f8c2af84cf0e9e168c438893302ce2c4c27d8977202644843908deb077a2cd45e3504593a632ec6d48c171b4e368c76b82d318720ecc808844b21d2036c51f8ab1122e315c6d5835f214a19bc7798a892222110c67b8e471c8a2b4c3798547223e0f8c2af84cf0e9e168c438893302ce1cb44be867d0aca06640418b3d028e10c429e85c912b23bac7688c630e2e041453a903916262004189809121de41a444b90cb184e23746918fa11f4a33846a190451a5a2ce483c8e0d1c2242fc4df9015218d41167878cf721d2036c51f8ab1122e315c865871d1a0a33846a182991f96274c65d8da9182e369c6d18ed705a630e41d99011089636ac1af90a50cde3bcc54491110886391c7228ad30de6151c88f83e30abe133c3a785a310e224cc0b3872d12fa19f42b2819901062cf40a384310a7a17244ac903916262004189809121de41a444b9045009a276c80c8d411a7a26fc4bb8c47183e387c87f501993a632ec6d48c171b4e368c76b82d318720ecc808844b21d2036c51f8ab1122e315c6d5835f214a19bc7798a892222110c67b8e471c8a2b4c3798547223e0f8c2af84cf0e9e168c438893302ce1cb44be867d0aca06640418b3d028e10c429e85c912b220041898091112e411402689db1e1e432c38e8d0519c2350c14c8fcb1dd63b446318717020a29d481c8b1321de309c46e8d231f423e9459c90791f82431c85f8e1f1f6a406486084650b8e2dbc57f90f6a183391c72289771c3e40642238465077a2dbc3908aff218239da863cdfb1bee08cc2048a031386431c5e350c18c4e18d2822cf0f19ee43a406d8a3f1562245c62b90cb0e3a34146708d430532274c65d8da9182e369c6d18ed705a630e41d99011089636ac1af90a50cde3bcc54491110886391c7228ad30de6151c88f83e30abe133c3a785a310e224cc0b3872d12fa19f42b2819901062cf40a384310a7a17244ac8eeb20722c4c4008313012243bc59b8ed118c61c5c0828c271bf637dc7d09045076e1b940d68eab20be260c59a862f1a6a0ef42a8895501ba3284860904721c33ec487050ef9b560d7c544874f21de168c85650ef9976368c6d48c171b4e3b5c1698c390766404422590391b560d7c3a785a310e224cc0b38b13100243a4189809101b628fc5588b371e1e33dc48b8c5721961c746828ce11a863eac14c90a52222225c7688c630e2e04146138dfb1bee348c4e98fa10cfa29d42b2819901062cf40a384311dd614f46f08de50b92256457086f1009a25dc1db8d3d035a41e47ae8aeb217e02dc86390eea15b25f4438872d1266059a863cb3521bf121406e50a599ee204460884cf07c61d3c6e685a31dd62a2443881471266429459e50119c16404288fce71223d3d9667b88111822133c1f1874f1b9a168c7758a8910e2051c499891b02ce318c589903ea02332ec6d48c171b4e368c76b82d3187244442218dab06be) (ReplayFast.packedGroup 6 0x26fc4548d6120963d4c761512fa27a360c6088ebf0cde2c4c779897720d226fc1258e999c963b0a77fce6f15a644f43968dab06be368c6d38ed71b5238347058e111c1e34b47388e6d1fb60de48658c2708b222a489b88171512445c4be81710cfa14f475f8565086223b45898199028e1b844bb808301b63d243ab8b3d147e26b42258ab1190a3b9c01e8f3d122e1dc41f1807d1d82315c6898c110f2219bc6e08ef31dfe0cf483486f31a1a26fc2a38e9901ae44bc8988f4d2069432e6d5835f1b46369c76b8da91d42432c77a8e711b0640fc779906b1aea393281fc66f1b4e36ac1af8da9207e305c6d18ed705a630e43758fe32196315c48b8ab1147e036c6d5835f0dc223b481c912b08953bd662b8817122e445c5588171147e036c37088ed1d7d3a867368ebd073636ac1af8da31cde44e475088ed0b5a1b8464680db17fe28fc77a8ab116f2245c84cc9e518ad3af66d5835f1ce239bc6a68d7d1d7a2b4c1f18a890b5a41cc44384eb0a8e12b437987ef1fda426289bd13d0e5a38347058e111a5a39c41ed8c2714fa116489b912714fa38446968e6f1cda360c7798eff20d22b4c4df86f303ce151c3728eab13063a6406b912f21ce38447799069137e44bc7068e0b1a5a07bc1848ec31e32392c7a58ea31de23bcc6bb8d7b1c95439e4c58d5f1d85449e3378dab06be2044267874f0b4621c449981670e5a39c46d38da9207e305c6d18ed705a630e43758fe3184e38347058d2d151225f433e85650332020c8938b3d2256112a893c147224d44de544897d0cfa15940cc8083226e368c7779139028e439c88a8d1d1b560d7c6d38e6f1cda3d2479e913b207e44fc3378d6b1de63b145698d8b224a1bca89fcce919da3cba88ac97716263bc467f913aa26f0f8c89b866f222a353476151159cde39b477990691d8a2b4c4df86f31ac2449289bcdab06be445489b513d9b560d7c77881671aee35f44998ec510e23bcc8835125a24a151a89dce6f1cda44ec3378ef31dfe41a456989bf0de6151c89591251d3234046b080d71de244bc898513b9b46369c76b82d31b52305c61c86eb1b560d7c7388fe3225544de6d18da71dae0b4c6d48dab06be40fc60b8c390dd639c454491371b560d7c6d19126a2733bbc5449137a116051a893ceef07c6304462b8917156228fc06d86e121d623b44bb9039224e112a89ac917156144ce68e82aea2633b146b58d6d225a319a751cc27033e44b4157844b1d463b02897cad11d8544b67a28f41089625dc751cb1320713a6674c87e3093a3a8c1cd512b851a0ecc46751298b723b0a893cf491e7a01f482ac58d09f64152892cef320d226fc3508ec31a9a2b44855d0ab07353f8e68090f307c644564768c110dc2315c833c0db122e419a81fce7119e633e467f8eb715120f8c58e8c111066315c375891720aa2ac40a38a3f1236036c81f4ef59dea22d45694ea19aee35ec750502f9f5e40ba879ccf519f641540a3891b18c61c5c0828b85023a2a2288bc0590c2a06e475b84b3182d441e2d1866f0e9e20442674cb7824a162c54b8afb196e3a52725cd4d22133b6c882cec51fc93b5669b8a7d033e3c642dc82af0612163a778cdab1c7e44441af844302ce24cc43885a30e9e133c408855f0cde0f8c73a8ef09d4f3af4753511991fe1342875cdab20060d7c889c6e105953bb62d68d451a9235dc6bd8eed1d421f8c1a580d71ea20892851d0a30ead41562188bf3127621f4769503f8dc2318c476903e9f5b35842438128a16b387c7da8a6a9fcf35f47768fe707353ba670f8fb502ee2dea6e7cdd11b9e37346e384311d523bac58e833d1d6e24ec7748c16a177021c7948a28a11704748455003a0e62a22781d0a111393b7e2e8846aa0eb0ccc4824e97877a31840e58ecb9bf237dc6d18dc51b82241417088511f4618da7f9c1471d522c746d18da71b523adc7f98d071d95363603c87db05c13fde7d28df71bea1e54864cffd14f540be5059028a13f01e453187429d63350c7da8d331e82167c75850ad8ae23db45c550479f5e282c1d89014a0333ed47a49018a1833f5472c8333015a310287fcfd51cb20ccc5dc8c40a0332a6479f8710a02b3d8c53d8ffd1db1408623290211db1431e7d48ccf072d408e4c190229eb32c4c4bb50359fb62ee48258d61137d42fe18187e29fbb387c3c6819314d5404e70f850b14460832822ce0d1f6a387c6508adf0ce6264c62050799f6a387c535849b0ce5429622a8a789d8b39947368e6f0a5e3b141cd50ef89a23e7e47f83cea0bb417453c50fd9c1a0774890510196ce3ed470f8c4721fa44027b2d05b001941468288f769d733bec6504ef795d63d7422b88a7000611741de8c0906562dbc088826d144203e485380b705363f0c0f88e26a23f41ac6b98eda9ce740741544e759cea2b4c73986f3223e151a808d0e901b628fc558891718ae274c1d98cf71976368c6d38da91b56391472391111dae305c1af844305a630e48088ef709f62b4c75c8e4515a636a46d38da31dae0b4c88884431c8e33dc7c18f8712ee112c7b290390cde2c4c77981670de624cc2a38871223e168c1f18f9f0e9d3ae64ac85c90a7a3afc75c84310cde051c77986f31512151c88f83e30abe133c3a785a310e224cc0b3872d162625f44bb867d21dd3bde8088cf721d2036c51f8ab1122e))))) (q (q (q (ReplayFast.packedGroup 6 0x47067d58660a37f3ec456a51bd9fb218f28ddcfc50bfd46e67c68244a36f3f644b251b59f8a27f28d9cfc5034d46c67e283dea35f3f3c42751ad9f9e28928d5cfa90a2146a67d480b6a34f3f3c31a51a59f9e317a8d1cfc70d6146867dd84c6a33f3eec629519d9f7601ba8cdcfa90fa146667dd8704a32f3f6463351959f6206d28c9cfd90f3946467ec810ca31f3eac645518d9f921e0a8c5cfcf18f946267d48396a30f3f3c12b51859f9e1afa8c1cfcf092546067e28224a2ff3f64207517d9fb221628bdcf33149945e67ea8128a2ef3f5435051759f9e21d28b9cfcf006945c67ea898a9aa33544536516f9f4a2ce28b6cd0714b145ae6c189baa2d33efc4a151679f7623128b2cfd500c9458e7d28212a2c3360c63851439e92450a8afce291f962c6a81cce1f207145767158fcd12713aa67da8ea8a25b3bc48964ee99c323ba2894cd4322513bb67e28eeca2673ebc89951219f0644827eecfb51fb940a67d790289df33ed477c50a79f8a429a856cfd9215944de7d491369ec336ec7b0504b9e96412a85dcfd9217539467e28a811e5a1a12824cfd52091405e70f9016a05f385481750fd9f0643f27f5cfeb1ca13fb67f684d2a2b7456c8ae896915e21a0a8aed15d04422f0c341515d8aea04ec4b4515ba2b645742ba8aab12d1457611080b50d05456e4b4818d0d0545667e28d451a923d5c5388a809e273f146a28d49089a3c4c34251579c3e3e0c81c51559faa0fca8a9cfbf17da2c4412f8774a2a306b459b8ab0a29f25348a5514d8ba21d628a5cd6316fe247c28051499f521e54008846b08aa17443178713178e37b4512514796fe14028a2cfc516fe166465851439f6a01f417b8710a2833f444d251259f62270a6c5ce1d103e36dc76c4ef39f621702893ce1d1f4a140c1ba8794a117422c47686e1224d444688884431022157c33783e31cea3bca89fc455126932de55b8d33203141be3048ab11196245a65ecfbf0295367e3db836b0b16367c65e8cb920dd367e6cf8cb6a0e741cc544513b8886157a845ca892116374288ac8471d4702e4661c6b91fe3194c801c7ef1d933b2427590029d9312b46d5835e9d4f221c75385ac9d2b3b2474a4feb9aea35f47f550f3a1ce43cc37550e7a1ce3fc46618cb91d55439e6608fed182d3aae62e8ed6a24f36ac1af4fed9fda449c0878b3308b5449e8938a7f1472043a893c00116aa116a7f6cfed224e00043b2845aa24f29fc212810e9fdb043c0ea845a9fc73f441dd89db134939367ec8346a07f3d441bb863c9deb3f445e250399f6a1e32864cfaf1ec63e948648a729d7f368c6d38ed705a636a460b8c391bee3afc81c85c9089640a44ac4ee19c3a3e940088adf0f2a0dd40324dcf9afa35ec6bb9108a16f3ec458c4eeb9fb6242a75bcfa905d93aa67a481431a660a9a7f9c147086214f40b88ff3086214f40b88ea9163a368c6d38da91d6e369c6d18ed705a636a46798c17187210c4775853d0de242da75bced71d6e305c19e82d318721ffc85b4dd1828e10c429e81711ba2368c6e78ee09d872b9460088cea20f13242c74f9f9a663d2451a84c913160a9c7cf84fe9de336ac1af8ef102ce35dc6bd8933220e3bcc7258ec2a20f441c43851179bee37d41268f890d0141c608e9070a1d736ac1af8da71b463b5c6d486e121d623b44bb8ebf1c3205c488b8816a06b3f647968f2718cd389e7e18a851c4d44c68488234a253341414c50559c5238bc4e55137922a3dac5e34ed39ac2219c56886a0a25f3eac02d4ee79e7a433277fcc390e693a660f38d6305b544f65ef88df1a553bbe38d85f29d833ec439950cb9c16383c8658ec1227a3bba834cae114061442777ce0f1b52369c6d18ed7222e205c1698e0b151240e408e844b170a041438b8c631236051c7548b1d1d6e305c61c86eb21e644aa89ece0f1b52369c6d18ed71d82445c40b913d0e5a382c7388a8912fa19f42b2819901063bbc6d5835f11da1b8406d8a3f1562245c62b8e0d227a2c4c4bb8e11182219bc7799069137e3a641258e111b560d7c47686e101b628fc558891718ae30443378ef320d226fc74c8d612222110c2af84cf0e9e269c6968e0b1c1a309c7078da91b4e368c76b8fcf1d82445c40b8eff227a1cb46d5835f11da1b8406d8a3f1562245c62b8a8912fa19f42b2819901061d5c4d68c85162625dc7a48e710a7a3b9c3b88431007a0f8c0a3912f167a112c79e807d0b1a13ec7694effa27a1cb4544897d0cfa15940cc8083162625dc7a488a914fa3bfc1698dfb1bee44dc7ec90551de641a44df8f491e7a01f405d91290d4141562258ed1167a318c0a387171d52041458e8a751d6e305c61c86eb0b92415426a807d1f663ca47988f3f1e6a412c4ac82331f960eec0a885c101ba0ef426b821b215a3f443508fc1018e01fc56d82c49ddf0f8c67f8d011dde051c59e912b08953a667798d831d313b0689e872d1b560d7c7068e111ce205c475f88ed0dc2036c51f8ab1122e315c544897d0cfa15940cc80830eae26b477383e3225e05c429e8431028e309c89e872d1b560d7c7068e0b1a5a360c5448ebf12fa23b4589867d0dc225dc2b280db1e92066451f808315621d5c59e8917135a112c62b8c85007a3cf4608877100fa3b043378d131de61e446e0833d1a1a3a6448b8c57182219bc7088ef320d2) (q (ReplayFast.packedGroup 6 0x347c5e58b87183946e6682868f06e246e278dcf1b0fce01b441f533f9a3e1f9c2b38c1ca67b347c392895d18394cee6c089b70b62435a99cce5d136e220c8bd53379c9e26dc2f191cea66b34144db8aa123714cce78c82311aa14cc678c821f1aa14cbe78d8295107d4cb66c0815721ad4cae6c0839321ad4ca66c080d121ad4c9e6c087e521ad4c9672e826122f54c8e72e804122f54c86727818f239d4c7e72789e3239d4c76727880f239d4c6e68286a723714c66682898f23714c5e682812f23714c566828593237140fe7a3903ea1ff27cc70890fea06338547d78f891b6e3d8c7d288310bea2ab48188348a0273ed44e89012a0ef36043da9076a62736f47d3839ca62336f47d38164a61f36f47d387eca61b397c7eb82fea207397c8814e239cbe3f5c0f44fb99f72388c186530b9f72388c49653099fa61782772cd1d1f5e3b92813cd3f1f6a409a983cfcd1c56038a982cfb7151538ce6a58e32a60735147e58a50a6033ecc06052ff9e923ed446852fd9e923ed403e52fb9e923ed426a52f99e923ed415352f79e923ed438852f59cbe3f5c5a152f39b7a3e9c2de4fc39f8638b434552f19f6a387c33952ef9f6a387c5bd52ed9f660a8a975cfb51c3e0832829cfd320a54ba67d18db10c6d4b9e7b18faf14f5415e7d79056a5cb3d8c7d78b8ca5c73ebc7b18680a04b38747d29024a5c33f2c71481b69f7b38a47e588f69c4b38947de8e2f12a54b7e7128fbd1c5e0cba96ecfc319de30926d7cce70ba21b146d74f619e2a11541648f60a5b73c5434781af1ec14b66673868f028a36ba96bc07b0bd62bec41991f2a5ab3c544db88eb1ec14b4e67389b7093236ba968cf150e563d827c9cfaf1c2e445a710cfb71c423e4a7c8cfb71c423e427cacfb71c423e52967c1190d2231a417d52cd913629bc3fd84b8a0e32a2483882329da3112c76881050e2d4b2e19e89590ee21722767c33d12b224ec7675073867a1dc40b85009a0120e6a861c4ab009a2644533513b89560f8c861913aa107420c2555093a12612aa751c3e30c123a8c60880769fe30f8c2ca913a9d5f3abc1f15115a22a0f1c1f14cc399860bbc0d6511d858a44747f8511386be25dc8899072a1630d7c8588166a5931e440a3887ca58f00f43c850b3a16614ba85fd0bf01ad4b164658608a587239c0488ec918f214d2960c8e718f2036a801d0030852239a862c091218a3b2295fc0fd1126164423e4d5395a6354c13a4e9b95a626fc74d86f2a1a7434c56952bd965209d274fce9f04e94aee0268595112d4ae60268aa314cd4ade3c383cc9a9f23fc60a8d4e9a5723fc3918d2aa56b23fc1eb52b391fe2782958c8ff09d14abe47f84fea55b23fc4f84f2f8e3611dc79752ab8e360aca954c71b061539de0cb89fb1ced43d60cb90f49c13065c2d78e08a54f065c3b552a58ba2055470452a38ba204b2950c5d10e954a7e2e88caaa53b174452d529b8ba2122a94cc5d100954a5e2e883f6a52b174446a52938ba215027bbc45501323dda948c45508294a3e22a82eaa51b115452b528b88aa25b2944c45506214a1e07f81a51a5544a607f83bf22514a1607f8c18a50703fc40e528197961a6c797527f97962c34695504b97961804825527d979618a293dcbcb05ad49e65e58818a4ef1a3c1678f76a4eb1a3c4d98e089ba71a3c3368dd2a4e71a3c38a52718d1e2d5a937c68f18894586242802b22c149b624287211ced470e24283f5238549ae24289551ba549a62428642a4cf12141215265890a07f2931c485022149862428b72a4bf1214435525d890a14ca92dc7e713d2353a8b6c7e7087e45b2681c7e705d2340a92cc7e712c5495e3f38610a4ab1f9c35752538e4a006479752518e4a0b04825524f8e4a2bbc894524d8e4a20e2925c95906320ea2924c9590a7a1722923c95917e63b3a77fcc17102e12cc0dc4d9f982e205c77f8d9ea48b26dc5858e76a48726dc5cf8f76a48326dc3688e08a47f26dc19a8dd2a47b26dc504523b936e15e291cc9b7105545ae65a916aa46f27fc82552358352412a919c8a9209535fe0898d7ea4631a346bf522f87b63cba916c5f91a5548ae0c49128a453277489452278e0644a2912c71d2251488e3158d02a4431ab48b0521f8b36458290ecaa922c1486e0d18e76a4330f7473b52178bfa39da90ac7af1eed484e2778f76a4232b14704520f9886470a906c0672385482e1048dd2a4131e2c6e9520796ee374a902ca4f17fd480e1238b78a40328fc06d51ff828e10c28fec53d02e147ee05785a110d147e65a88be4a3ef09c40d551f592e2118a768cc631da13a5630a8e94a3e72c7474ac4f91d293b867ea8ee0a0a33f1482881a6a17b3ebc85e50459faa411281ece0d2079416638c8e1d1f4a3f543c480c320b147c66238fd51cb227cc8224ec79f523b1a8a2cf51228940fe7ec903ea18338448604fad9faa3eb2769cfd51da543de7e790f6a0bf3ea482f4fdf9f8a3f7a7e3cfc7158d47be7e386d2a3db3f1400251eb9faa31028f4cfd51165479e7ea883aa3cb3f5425e51e39fb60a4a8f0cfcf00fd477e7e7840a9f7f3efc1c451dd9f7e16a28edcfbf157147667e48328a3af3eac44251d59f4a2e0a8e9cfa50f2947467d28a72a39f34bc57a51cd9f8208628e5cfd10f9d47267e08c6aa38f3f441c051c59f920b8a8e1cd071425) (ReplayFast.packedGroup 6 0x4ebe81b8ed09d433d5c9985111902244446e79060a74337746ec8e811c0a38046fd8df51f0a4e8481c8899247a490c7cc8ea11c8a3a047238e291bb23e1470093a1207222649228dfb1bba38146fa92431f3200347cd8edf1b824e047038d2f27164d847fa8fef1b5236ac6fb8e59130a23f49d78dcf21c63a6c7538a7d20d639149d790e31d4e29f41a588212702396474d8d371b9e23f47c28e811c8e38a46ec8e01274240e444c9245194244fc31993a91bf637747028df524863e647998d83001a3e6c76f8dc11c0e34bc7e593611fea36ac71f8df71c6e4e9c7628e4b1ade35b46b88e9f21063abc89a8cc32402433c9c9903720e247f484492c9233226ac76892e725c60e9c7e890c50d5619048c0907b1e4e0c2485b506ba72e4e7489a8cc32402433c9c9903723fa42249648cf923323b4497392e3074e3f44862906b135e104c9d6506ba57234dc71f8e3722ee3a7c8618d4d14e2360c71f92bd20d63b146c293309d434b847c28e811bba37647008dc11f1a371c7238dfb1bea39146fb8df91b4638dc41e89851d423e147408dd91c0e380471b883d130a40e40068edf239e257c9cd4ea1a072003444c910b20b64a5494b91cf248a490c19986330e864ba446b8adb23ce236c90f53af91fa261472c8e471c5237647c28e01274240e40068f9b1dbe3704703938b271a4d847fa8dab1bee41849c893af1c8e38a49c5938d274a41b48308f851bb238049d09039113237ec6ee8e051bea490c7cc800d1f363b7c7038ea10696418440884cf20fa4e2c71f8df71b4638dc91a913926ee48048a88ecd25ce4b8c1d390970d5645649d152359b8236ac75791352402433c9c991fd1b563abc89a9201219e4d847fa8df7206e422496491991da23e849734ea1a70234dc7228e811c8e38a46ec8f851c024e8481c8899248a37ec6ee8e051bea490c799800d1f363b7c6e08e071a5e3f2c9b08ff51b5637dc3228ea11fc23abc2439135246a480495790cf272640dc8fe90892592466476892e725c60e9c7e8915d21894ebe8478fe71d5e44d490090cf272640dc8fe9089259246647688fa125cd4eb677f911d2757030c8ea4ecd99fe3b346e08ef10e5a43ec9bc8d011b52428c76e912b21994ea66fd8df702a23bca9d3c487246545763209176a33333e46d58eaf226a480486790f31fde36a48958ecd1dfd4e867c28ddd1bb2370474093811c0a38046978e2927164e347e58e471bf637d47228e371fb60fec41e87c7248a49b444c83c1123a19649909215216a186454d88fd1e6627dc2fb859713264e84871908f20c24e449d2906d1d4a4e0469b8e811a5e3f2c7148a7d24663f847f28d7b09923abc8b89179226a075c3ef90c5223a466465e86dd22b93a963228ea4a74b38fc71b8d4d27474af484953a1910e3a9c9198fe9273f3f846bc8fe4a73b4e2c9c893971b9e3aba9cdcfa11db14e6609392c8a72f38fc9cace9f25754e4e8ff903721114d866d190e726c232ec65f92d6a7234ae471f92bca71f391c7228ec521c600b4855538da40638fc7228d52a717368c84c9115226a44e49009376a713391c71f8e45184e3a8475e911524064e1c8368d52a70f309c32292851fc242fc0168f4d246d4e160088efb113a49749c1cf5b1b823adc9ab9374a703408c02e90009d2f37dc70592e71d2e115a9a6ce3f1c8a480c9a68d529cc33cd49a28497032a495c8ca4fc39cc23f0a9a6d34d1afa35ec6bb920520da399c73690b2a6ff4da46428cff19fa33dc9b0937da4924b2c6e092c6a6ab352c6a2935525814dee6a28d47230e22b48c2537999fe4d7c9b053779b56433a9bacf5b23354dce9238fe8a6e333dc9b48cff19fa4b1c81d9360a6df4da467e8cf71a12229c80e8f9b002228848e98ed91b6236d43ed92c7247e3b3c6dd8dbd1d6d4db66bd8d771b4b42fc87c92479cca3f929b0cda926c1367e9af9089206e3bc47ac536ba6d233fc67e8cf726d6367c6e48dc105124d926cfc7ff063e4b1c81d8da0a6d74da467e8cf726d64da46428cff19ee37246e081772596367a9b5d36b248e369485190fb1de21cb26d2cdc319fa4b2484490371dba3bc40758f589b43367c6d08817106606e26d0cda11b4a3b5a9b5d2c71d9d4da64d690a326cf3bc439690faa6cb33fc67b8ef11fde1cb477f90fb20e6428c4d68c84a6c73d6c70a8db92052411c453873926694d868218feea6bf3fd467e8cf723fe4d769a892c8a6b73e0497353599b824b1c9248f5b1d6e466c9abcbe926214d560e18d2916494d4e7c08e0b06020bc49738ff921694d466e0903aa69f340467f88cea69b35ec6bb864521394d2e6e28dc320863aaa76ec9ad19fa4b1c8fe8cff1dfe3fba77bcdb710ae3b628a4cfcf15c245227b9cd811cae3dca7e2cfbb1f8a3bda878cfbb1ec643c2806cd051f1a403274ac07b0bd62bec60b8817063227244558e94a1ab3ebc7b190d49fef38547d78ff6a02b38547d79014a22f3f647c48f97165a385c1268edd222d4d267ea90bca203386c7e79100a3e701ec2f58afb182e12cc8f9534780f617ac57d881700b23a52834cfa91efa41a2823ce151f0e411a9a2cf491f6a125c388501f99ba33cc80f502b9cae38448154d519e321c6c6518d50a1af36040cb8be121ad473e72785d10786473a9a1ce5d08aa32248bd4d1f9a3e03fc10b8c1ca683))) (q (ReplayFast.packedGroup 6 0x40029fed3f5184e4ff49fa8b8f184e3394601922522e63cb47938d9d25fa3f9469393db1fc14ff68008d3302864bf47f28f291e4e3f849fdc0f1244a34a491953f98b4e409a9fbcd33156e4bea68dd3f5171e309c8b987b11a363f9497d92ff1fc2349c7949232a7eb1acc20e93f39fca3f82777c19f1dde4fac4f692fca7e3231c83d53ef90024fb637a91f2a7d71914359841d21394fa699d867f23214f9e77f8cbb197e33049a353e59a9a4f8e74f90c2a7c335346a9ce9f2105390e69a816922dd38f669d852d22ed480e9018e3d1c86354a9efc30125c54f769bc9089209a3bc43964ecfa6d2321467f8cfd19ee3b3c9638dcb1b92370475592cb20854f6e40186b324654f667c492e2a7af321c8ca53d58fb647429a5c63325e13b3e924934b1d9d4f4e71d8e9ea7a3125c97c53cf9d0a3a3c8ef53c99d263a1c8ef513d9f0e282c7038df72029334e6e6926ca15f39ac90352559da23e1c5058df7202941768c8905d22a94efe7c790231b6e0f4c72d8e0f0fb647547b9ce0904694d468ff93611fea49249648ba926a13486708878922c93c1670892598f1247aa882ca350496441296ed0c5226a204475784cf211641f484b51c5a21e47b48e2856f07f2496496e51c5a21e47b42b791c49d933c1476453cda19e444c9e693609cfb102489253c7a0da434a9afd151218944663d89182a79b43cc8458da91fea4f3461383cf0bda19147539119206e42248ff935f26ba44546fb8e451c8e4e3487193a520c241b47579135278e33cc6788cdd25924ee47e08e7d19ba341489a8e47271a391487193a520da37e47d282fd029e079c5a090c5223a423c9c88d211ad2008c3518fe1249e3dcc7888a95198534866828d210482493c7968f091e2249449248cc31fc22cb483b4d219a423f2c3bf8f731fc13486682924f1e5a3c449288cc31fc22a547b94e7da002400c73e8ec9206e42247fa8cf1259233cc7808da326ba47fc8798f151e3e3c3c7848f1123e6492489593af1f4233446678c8f1c163e1c75f8e611e0a3e6c8388a21140646a273ed24f1f9644ac9d78fa1277a323c92490c5278a3e1c9c880f110b62f647f0908f223a396c9a453c7a26a3fd461390372112391c9af9115271a3a9c72290e3274a41b49ae91ff079e44642f6819521e63d2481d8dc1259233e49e38fd91cfa309c0ca85ed079e44644f693c71e823f6481b90891fea47fc81d8dc1259233e47c691351e02391c9af9115271a3a9c72290e3274a41b46fa8df71bf2368c9ae92ab255e19148798d291a42339c66f8cdb2002400c8f98ab702d244ac9d78e0b277e49547538e651cb637fc9089241203a1bbc8578cd3190e496c8b690711e9e365c7bd93c1232d42be124818b099242bc88e840d211d42be7e98d950992496c8478f4f276a45929dfcfe1270e3f2c9df92491eb642bc453933524822ff472c9391211e216c769925aa15f382c7d08ebe9cfb39f4857816904f24cfc4678f17227a359c92d50af9c8a438c9c68df721e645bc7d0912b277a323c0f38b41275e4924862908f27223e1c7ad8e1717fa276c85792e69cfb33e47c68dfb1bea37dc6fc8e37079e44648799001200605a46dc916f1f4244ac9de8fc1191e4ebc92490c51c163e1c7ad9029114e3e6c92192411a5e39f49c393231f964f229e6d3cd1fea3e947d99037211247fc9ae92fd1e623cd479e8f3f20e24ebc92493cf1bf637dc7d98a03224a0c547cd8df71c163e8497353cfa59233c455b903b1f423a5a9e6d2fb26ba40dc84453cba4924f1657089db1c163e1c61b92e720c63e6c2f78a21234a37b476353b9a1d2407a857d0af23354f261ae8fc4a7833f4497153b59fa2465a9e3d03721123fd48ff903b1b824b2467c91351c8e4d7c88a938d1d4e391487193a520da4d7432290f31e9242fc9e38cf9207644d49c68ea71c8a438c9d290f31e924ed467c903b21e64efc92493c11f123e346fd8df51bee3d6c9e48bfd2722275c6618f991c16490c45393b8a7933d6c7c48fcb226a37dc9e48f5b1f123e346fd8df51c6e3e640c29051248643d40ec84a92632466c6dc8c371f294f26661854b2006382c6dc93151f364ee29e0d12b275d4ed69da816904f2400499f88cf19be35a49e053b599f23e346fd8df51bee43cc9da8d2924a23d4c92d53b5a2de3e8489593bd191e4ebc92490c51f124ed47ad8aad24a24b947999243114d4f1e7f08f97278e3e5c67c8f8d1bea37e40b482792046400499f88cf1b72396c27b8cdf1e2e44f46b1908f121238449e153c7a78e339c66f90031cb64f24723938d1d4e391487193a520da191485f8f8d1bea37e47c48e0b27894f2689593aea78f3e346fd8df51bee43cc8b78fa122564ef464793af249243147c48f5b155a490c45392e4a78b49049dd53c3a54a4c9a9e0cf1722794efe67c93bd916e274c46753bb9bee229c7d092e6a7733e8497353b79b724cd29dacf8d1bea37e46978d611ad2423c8018e111f2636e49d853b39f264ec680e9210a2bb0eec62d815106f24ea486f8b35043641a47ba8e4ca2b3490c33f8e4ca6bb47fc7fa858d09f64d72766c58d09f64eb291accf9275b4b1c81d50b7a20646da8c0d1fd190a4b1c6789072a33332ec65f8c5d25ad445684c9115226a48048454d6f95a24cc2835cc271ad2200c30b92331e524bf2825c77f2095) (q (ReplayFast.packedGroup 6 0x39146a19533222a483c97c8d0b05aa3f6c9c890e31d4e553c4039544aa9f3a9c410819f1a6254cc89b8fa714060f9c8388ea316ba465475691331ae23f5c4a08fd1215a42aaaa6d1131c3e3e0c87e81dd2a3e003444c8ca1088e207c42b85f51dbe4a5c95092a3254a48ec7ff90a5238e47443a18bab11fa396c8298e8f1d0a3a248e183e7049e28f483f90a7215a4ce2aa5cdc12a6e54bc8445549a4924d82aa3d2b90e824af471890c2a6734ce49215545aa82550e6b58d71245d550672290e31c8e4024855938f03e63f92907ce0f0fb636dc1448df729ce4ebc79e8d311c7e37e497b93451f6654ec8388315227e280c76f92972546483c8ea874303fe3a3c40f9052a95b38fc7228e372722438c753819f295a54f2a9fce852489496e6138195079e3a9c95690e3274a496ca9ecee50a92233aa9dcdfb1bee3ecc24b907114063df489254678fb636dc70783d323aa40142f7948128ce469aa9cd2cb26c154de8ff903b26c1539e7c394e6a33322b497c525b8fd2496a821d199208554d68678f009b4336a46d38da119e63bfc6d18ed69b43433c8798da11b8240ec8ff952f211136868cc8da0aa6741049bc55319022133c83e9003258244d48458eaf26f242248679036aa5f433c81b537da6d2321467e8cf726f954b602b8f751eba457c994500d9f9e276c7ad900caa573f248a88f51237954a64de95279ace4cc2a92cb7f1ad2152c2805523876e4892a90cf831b6a3864505951126a642d49c2800d1f36541aa8fce190fb643f47fd91d49d730fb47c190fd1d72417aa8ecc0319ca358c78894d5244e2eb4a819178aa37359c7505519a8b64e8aa8bcedf23a5408670c915707da4082a8acedf1db1544e0b093a2aa233e0c6da8e190b2e0bc49c291d0aa1f3a74482550da2a24802a52cf792949542ea6c9132a60f469c98391deaa133e648c85507941640bc35491d0aa0b4d4c9ac55038c9e121c88d55019c363e0435b94f1207153fe0cd86b722a953f67839200a9f7193c2649178a9f31f145a7918aa9ef189c92254f58b124cb2a79cdeb1d8d53c67b29154a203276c88054ef90ce3fa2a3bc78928ed53b66a28d4b05b53c8e7928f2324595036753940d1fd153ae1d79154a9d33cf497e54e794164322a72d1791a5245baa71c9c1118e45a2894cce51a664bf497d8f291e4e050c8949227223648de6b49236a26349e491454cb9416387489e94cb22624b9aa70c77f19ca3ca4793904ba09648a2a6fd27f1e4a5302a6ed09d1a7e3d2493c927b29824bec8bc8f25159649faa6dcf3f25ed53662dc93a2a9af403c8aa54d5929a3c4492754d397722cb475254d197722cb49f954cf9ffa4b9a983c59d260d53365059014a2632a9435491eb2262474aa65ce1120c640741d780111dc2449c8f5509d8c8a092c51a909ca99335a49ed54c7984e4bf497d8f291e82050c9198da4a98b3d0497e54c394164d8aa60c6451a7e4bf48a1824b213952fe4ca8b7f1ca152f61258a35223552ee4f692a9231152e6463945b2745514e8118f4911ba309c8b78b4d1372514aa5bcfcb06d23f846b49386a96b36d482354b3a01210743599372a9633d6c1dd900ca95f34e479e9142a95b3a7c3f490c2a95726146dc900ca95340240e780ad2801529e7b59334a94b0bc485a54a3a0121f1c3a29400a94326047f2549f9eaa4e9aa4ec9812315526e7849224a9333bec9ba54979eb63e848cd54958336425aa49ce5729233e5c99d548fa386111aa46cf6d2071522e99a8f5f22a152268dc85b2a90f27048b75485900635a463a9484a8fb51f480454859e9a48caa41cd630efe51b67a6946ca903383c3ed85c723aa46b4a3fd0050bdd51f61bc82e5280151e6a3c9008a8f701247ce9328a86b3394a1a5479965a2ee4a0054779c0e47aaa3ac95f1c3a3e943ed9148a8e73bd4971547195a2354aa37cbcf09e245aaa36c86724653f7e5bf8fde9d173a2c8d6546b849a4b8aa34cf5f02464032a2bd4572011519e2c49218a8cb077497754638b123ad2a30d07d16060c8c84b545fa21646e4a2ecf6b2071516e6af816120f551667069038a8af142c3139400a8ab44dc6f691aca83f507c8cd5453a5ee3c9491654519f0240e2a27c9811e0d51360788d612465512e7328fe8a89326748475441a882078aa22d4470eb65112a23c64f090e4fcaa22d18b22ea1ec440193f2a88702b40e783fb21f151068029162a87f065493c87d5231645d43d88803223550f669f899d25f950ee6998f3f25f950e683c918ea86f396492c54359e22253491254339a8e35148c350ef9c8643bc9fb54319e12349aa17d2f11ff24f7aa16cd371f5933ae67591f2a813309c69e8cdd28124bf2a15cfcb0d3a48947889150a85305dc9b85427986e42f2a12ca352847092c9f954219c1224faa0fcf75232150766e78e751d5d506e9008eaf226950664639178a82f39ac7388ea4a82b34cca09c14325f5502e3bf940aa82343fc960540f8a9650367aa9232a8173c2467292249a4b408c9c08db724e94ff66b492329a37309c9fa8d1b258e40ec9fe92fb25fe3494a04cf272449501e97e8d3921f643326cecc271ce239ac9fa8d9ca80b39c47359403a0125006a008fe8a1f343e485f94019ae63f929ffcc852596492467892c69a4f339460192249b3b4ff497d92ff1a4a34cc79392251806) (ReplayFast.packedGroup 6 0x298c36e944123b549ee94093909dff43cc6d18da926c23fd49288da71dae4ef477f53d79e7211149eb5281930a1514a5351679c8e42aca51916727513f1e72390ab29464ea40a89221a27e4882929d25326b533be93a83af21fd41968328dc12a6e54bc8445065aa964f348324e7d9bf637dc73e54ada5ce494e1d392e2a94f3b6480a94a7194d3c6e72c92409d8317d4a835065a6c2552465d8ff51b4e368c76b95331b5254c481b90892592274c77f90651d823eac54c91131e3655246dc8cbb1bee43cc2fa95071d864eba78dc0ef25b93b06a98953321163abc7608e0f26c23fd481b9089259236e47858cbb2a6644549c68e471bf637d47228df721e640042fa8f1b1bee03aca838c01275d3c6e8898f49196e309c0ca85ed13da191475392a921c64e948368f1b0ce23e8476191891da24d5c7c490bf01560ddc9c88cc30a8a554c6538ed89e3740dc7c68f0b1e2e32ec8388f1b24a63ccc6008ed110623dec9739015114e37549214ec181de4b726b6ce451ada35c49d28ec121c6208475351b99b723e347238df51c8a37e47af8ba52ab246e4aae8fdd243141967078fa91e7e3ce4889907101d655da9abce47271a4e948368f8d1bf637d46fb92e7202a229c6ea854524864e4409a80ab19863e6485f55079f0220c480a55779bf637dc6d182f11ef252946509289227e3a4e779912501b24c4a8b3d0df088e4bc28cfd08f239704dc97c4ef79f024322aa9cdb91ebe2e9499a554baa96554c8679572aaa7552cab395531b52369c9e690cf21e6368c76b93471c1e4d847fa90cf1b4644e48458e471bea38fc7228df71bf238dc6d495312002552485391131dee3e1c7c593af24a2472c6d190f32ad1472e96e83ed1f1a383c7ad83b12aba36e42fa924f113a329c00890a124be402c9369335248243649478e590c322a6c8e5919f22ce312c98580c314c61d0c7498cbc9def3e846998f8d1c1e37e46fa8f5b076255746dc8da322723abc8799385249e3b648e88ef71b163f041e98597223a55dc80e95071e7a347496e8f491b723d6c7c6938b271a37ec6fa8df71bf2368c9448efb227e4a347bb8eb723363ccc7d38be91f924d5c7518ef3058e3f5c15b90652632382469794ad19de3f1c6748ced25013f1e1838fc6a95b52b454891ef0f420c1c753925b24f638f48475507aa0e4ebaabbcdb91f1a4c5c47e9210aaeb4fd497e556d863e55b48e8557399e240dc9b0908925923fd2ab8cdb707a61de476c556f9b6e0c7c927956d9dbe3e0c00690b4aad73f8401690beaad317542a491f2a4a333e492853479dfe32ec65f9346a49f17d476c53859b723d6c7c68e471bf637d47228da31c6e22746538011270a437c93693352486212c9d4924eaacf433cab2d36127264922aa9d54b2aa633c49b090cf1fea4b2481b9088aaa7552c8459531279a554c8678e0d214d558ea7f908eaac333d467993eeaabf115c8508742a14f391c6fd8df51c8a37e471b8f831c3e55247ad8db90ffe55647ee955d2432486c8dc9275214e49daaaecdb909ee396caadce09263155666dc8dfb1bea37e471b8e1f001a226465092a5266a490c72d90a7a742493e5d29342a79b47f48679392aaa7554c86790f32226400469a908b1b52369ca9893cd2a663f6c88a92dd1f42368c76b90432a925554927925b184e483caab8e0b1b723d6c7c68e471bf637d47228df71bf238dc7c39029114e115c8318f9b24763ffc920924321be396c90c9071109644949d4804f264641fc5758ba506ba429aaabcff521e640dc9d79089225633e49644e639cba398c90954ff9cb253faaaacdb917fa2614581900caaa7433c8798da910021bd462e92d723e63fd467c9251a06e334684492c8aa934104a9b524fa0824d72727d2410ddd395672a8e4f2481552ea9a90cf2a96493c81b908923fe552467990cf21e636a466890fd1c1a00347cd8fa121d231748f9828d1d7d493e6e095372a5e4222730cc3726b54fb67ae829723353346867903719ba33cc8008d352a6644548798da92a62444c9e684fb19a2433c67990f31b52368c80893ec99a34b747d090e918ba47cc1468ccf19a23b447c38e0b1bee3afc22b90df2aa241c49078e61184e17b478f925b249e2c0c7e593c4aaa31024870525ba71a391c7228ea721c64e949c893eb20d9483e79a9344a1c337ec6fb90e0aa9f2f648b754678b124ca2807d00f23d555368d683ab235d552ea9a90cf1b42552c81b908923fe5524aa690cf2a620a243ed8db71c1e0f4c8ea90050bde004477d889d2142329c81b9255211654cc8798df91bee391472394671b4633cc6d485490baa47caa33d2dd07da276c89b94671bda37ac8d287430b1254faaa6c2892a6236dc3ed8e0f219e422c8008e371bf237dc71f8df51bf6539caa68e0f0fb636dc1448df729ce4ebca999115271a391c7228eaf1e7a553c70787db1b6e0a246fb94e7275e3cf46988e4519e654cc88a90f3295a0b5492d920eaa9f4b742fa83ed23aa227400890df1df654ecaa78c27032a0f3c2f689ed0c8a3a9c95590e3274a4e4483693eb2aa2495ca998fa714060f9c8388ea316ba46547568f2116be446c6a780f11aca4942aa8d1371f923b2440390bf1ea246f41cc8d4eaa9f0a243ed8db71c1e17d48ea889d21be54ec00890a51df60fb46fb94e7275e3cf46988d1d1c8e)))) (q (q (ReplayFast.packedGroup 6 0x435265cd54b240244d484c95312002333c7238ef126c24e34396941d274a41b465c8ecf1b8e37347358e711ba23a9484490fb184e428c4d693ff288243347e68ef10e5a400465c8ecf21f637446e38dcd214626b49b093ff288243347058e6b240244d484c938d1c8e50749d2906d1ce23a9461390891f4237ec6fb8da3199e4b9c22b93451bee3bc4396900119723b3c87d8dd11b8e373485189ad26c24ffca2090cd1c163e84973901d1942004422b900b20c6229c8c08e6b240244d484c938d1c8e50749d2906d1ce23a9453e82b911ba4224a028d091c5e38ac7148dfb1bea37e46d18811099e387c9a38f3923e636dca83921125ba34bc72c908f1a6e4d9469b913521324e3472393a520da3a9453e8fc107a6215c9c88e3d1e0d4d968b180c30b2e3c1c97888c71fb64d928f9ce1f19422afc2f7901b1b46369c76b8dfb1b5237d471b9201200241f49f391f3111222dc19185971326425c67594611d6a43dc1ae85db25aa476a675d0011b46369c76b8da927ce34d489a9099271a4e448c790391fb6539475a8cbd06ba3c1c8a889c117b23c3409a916f2312335467553459eb23cfc6998cb7258e40ec5d4934529b641347d98e929c7b511ca0c51dba64a490aa72cd351f82066c31d908f1e0e270446394e4a8834d8478d92c7207633cc67a8ec29e3733e467d8ec2a84350843765347a09a413c749d25d21be3a4a767cfa1240244d484c938d1c8e50749d2906d1de21cb46fa8df9199e2044267907d1d5e33fc6809379269a3b3c9a78fe721f63b0c9de9089184e05ec85190cd1dba425c7058db7268e17d47ac8f3f1a6651247b38f7b1f1241349b68497241e4be47d581371db2423c78d8ca6a89317d46db8e47269a309c7f38df72892533c80a8de326e13f367bd8f81209a3d6424b8d331f993a8e09380a12759541e41895069f9b32dca6d927ba58e2ea481d54f19c223744844904f288653c497850439bea37e47c78dc39cb64902a35ce471fce4e349d2906d1bf637dc6f085d3224a4e4418a899d0b3e3e6c847946b26d94d966978e59211e45c40eb91789def3e346fa8df91cb655749528f75264d51267c68db7271a37d46fb8df9106217d4a569015114e3eac2a2924128764e4472c9448a68f36dc778872d21f64de457290cd1bee41f4a148ec102f6425a902cdfb1bee37e485090df1cfa3bcc6f490e49973480489a9099271a391ca0e93a520da3bc43968da31b4e3b5c9b08da9199e400440884cf20fa32e49028dc71b9a39ac7388dd1280a3a9487d8c2714fa428c4d693ff1e1646047d080ef198a274c6009097268e4334a838f591e7e34cc65b92c720762ea4912914328763f946c48fe0aa0f36dc70785f5226a42649c68df51bee37e470f8f8126b6541ca6788a7203a08140618597248232849c88f071a5e396477b92f0a40b3c5c900913521324e34723941d274a41b4778872d26c237d46fb8df9199e2044267907d1d5e4de49a6937d1fce43ec8448c2721463e840778cc513a6300484b8edd219a17d47078db7240a3d6479f8d3326ca34cc7a48db71c1e309c9bc90891f56536c9078159209a48b47bd8d2f25ce533c4538de324823e349b853659db2405411a8f671ef63e24704904d26da39648cfc497233d3c4e1c58e4ca40b36dc7058e47240244d484c934d14fa0d2c7f3938d1bea39146fb8df920fa3e04a14920526e246e48a88f131d82425a789c9951e2548167c08e1f1b6e382c3ed81dd202e481400691d51f364a5c9528fc1103e4b8c3a18d2f211e3f447e98d3720f550a607594289dbb36a476e8dc126c953de81c8fdd29ed551e6a69546a333125c8cc9344a62f36e44c294999eb6526498b4dc59b8a370c8218ed6a91f2744a479078999f54cc75790411ba13af669b908ea3e72afc65094389def423c7ed88c71a6e36863ef9178a87350e485a506590ae414aaa5d54b211636a4a98900120ca33dc6798cf5222a433cab990371e02368c6fc8df71c8a37d4723938d1f423b0c9de8ed11b42382c3ed8db71dee444c79f8ba91a6647cc6998ba91b6e40dc6798cf51d863b447058fa119ee44549c68e471bea39146fb8df91a863c5c67080ef25ba17d481894cf22c63d9c7bd8ca700224904838901d1a5e396c72c920f20ae491461383cf250a3f446c18ebd27123a9c9578d2b1afe423c1ca8d8922e147ce8f9817b199e4b742fa9031299e458c7b38f7b113a329c008924120e2428480e8d2f1cb6396424b920f20ae49146b68c27079e4a147e88d8300f24e2475392af1afe1d0c8478d891fa645c28b6cf8f1dff396c95254cf9b6e17d441894cf22c53cbe65090b4a16737dc7cd8fa126b5494e7c09252a40b383470f889d194e08d476f90a12482401c3a18e5b25de3a1490b4ef782ee3bda76dcea70c8a12fc8718edb240a39a47378d792165447e322911e9ad735ac6b88f2ea0cb433c8328dc12a6e54bc8445065a0ca552c9e690f31b4636a49b08ff524a247cca9895491b7237dca99903721124b2477f8ae51da245b47d58a9922263b040bd92dca2db383c9b08ff5206e4224964820b20020e84a988db92a6644549c68e471c8a37dc845916d1b7237dca9980eb1d8205ec96e516da22632dc55b8c27032a3a9c8b690e3274a41b47d0817b25ba17d493d8fcd1c1e3abc1b385850f6244747518dff0186) (q (ReplayFast.packedGroup 6 0x34d4778872d240244d493e90fb214626b47359099271a391ca0e93a520da39c4752819f1ba2422471f8e37199e204426790cd23da3e2c7be90f921b241328f6d001240239ac7388e47226a42649d2940520fa1df484b91ed051a0ecc7d08d35271a41b47528c27033e37448448d091c5638a46e68dc726c23bc471f8e372aea34d49c68e47274a41b4752819f1de21cb471f8e3729b24d147899391274653647ea8d35184e067c79e913301a64af497b90930176357c76a53a39eb238348f95575a11e396470895751c22396480092011cd639c4723913521324e94a02907d212e47b469a938d20da3a9422c819f11ba37448448e2f1c5a38ac7148dcd1b8e3bc439693611bea38fc6fc8e371c3e508467394f1268a413c8f9939120ba3ec45ec8f070f124d1ca218f4527463f6ca218f4f237a3f245539086aaeb3d6479e95752722276ca6b8cdb226546a69f38e0f1b6e46a46db8ef10e5a44d487d908921324e34723941d274a41b471f8df71c6e333c8008811099e44348008d37226a42649c68e47274a41b47528c27033e4224778872d1c7e38dc67585f507da36dc707913521324e3472393a520da3a9453e8ef11bee40047c3902f2a0e533c80a88a71eb2030c7d5901b1e0e1bb469794251a6e3a9453e8c27288e4bec0f78da0a84b1de49c84ceba19a53649a28ceb1eb23cf489980d3284a4be2886d2dd2a2644349c8877926de44d484c941d20024e949c68e4720da4b7471b8e3f2a2644349c887791a6e383c752819f1de21cb49a2904d1efa3f347d09571194e004491c901b1df63ad49f68e20a6df0f4ca2d51a9a11e396440f86ed28420c7470f900520c63d6481790cd1e7a3e849c68e47274a41b47528c271de21cb4ab88d8b27223eac9fa9406a8b743347c394cca21b34dc7528a7d288e19048864fcda26a42649c68e47283a4e948368ea514fa0f4c7e694472721553e82e954ea9cb34d49b08e4322de4b1c666903b20223ec291acef10e5a44d487d90a3135a460484c938d1c8e50749d2906d1d4a23749b08da91b4620442678fc1246a44d484c938d1c8e4e948368ea514fa23749b08b0303364e44847905d288e539291ad2dd0dea200491a8fc11a6a44d484c938d1c8e4e948368ea514fa38fc71b95131e264e445138f07118e516c95e9092a46b423c4f9939120ba3ec466a8cdd246a4fba9f8d3f11e0d43669ee9344a9af3f449ee90f91432535c8f055759d4a309c82e9574a68f4d1c8f5505d931223ec9d64fb19a6a4d848b78e4319ae4b1c4678cf3207553c67088e6b1ce23f449ee90f929e2510c4038fb1208a417477d90d9252242947ba919d215a46a46399102a7bb0e649d151f3a09e47ca789cd351d4a29f442d9447221b45dc8248d611abe132488653459e6e4d128f6d13521324e3472393a520da3a9453e8e3f1c6e3f04581819b0c764e448478f0729b2511c463904899b7034c76692f6a3e7276c83c902d21ed49f69009135283a3bc43969099271a391c71f8df71c6e3ea466790011022133c83e8eaf269a3f9c87d8a7d214649f49bc8ef10e5a43ec6808cff23e63e1c89590cca3e7400469a8e47240244d484c934d12ce309c778872d21f63f9c9bc8d4b1a8a351c9c693a520da4d846fa8e451bee37e46d184cf20fa47cc8008d351c8e480489a9099269a0d2c4b38c2726f24224778872d21f63f9c6a58d451a92351c9c693a520da39146fb8df9099e41f478b8cdb23da3bc439690fb26f24d846fb8da320fa0ecc40090cd2a0a425a8f6cf591f42332466383b31002433484b8e0b2052229c22b90631f36437c0038a2129c647b47a48d351c8e4d3453e8c2726f242247f38ef10e5a4e346fa8df91f56483c826955126e23e346dc8bfd24824e446978e59245a423c1ca899d10b645e28f6d53f20be4e448a8861723da39449078f291e663d447e48b49209a4bf49b692c51fb63c4a8f9d34f1f420a3437a90cd212e382c814950529c647cc45384571eb2437c90793dd2aa24dc47c68db92482410c6978e59248a423c42593a926da04dca63527d9dba383ca8c8eeb24fa3e1c8178a0b26dd49f6778872d240244d487d93792132433493e8ef10e5a43ec8518edd1f42383c6db8eeb1db2329c9bc90cd1a62391c9a6819f21123f9c9c68df51c7e37e46d18e3726d63cf49c28f671efa49048268e592a154e166988db71c1e391c9a6819f26f242247f38ef10e5a4e3471f8e451bee37e471b924f113a329c11a90a121be410c73b938526e21f6caa880790e864134199950aa6d736dc7078fa91eb24dacab7951f2a224dc293ed0970a9217549a74eeb87620a249b8550b96ba542c847512fa25e3bac93e85ca99d70fb4707904f2add54669009135213241f47e0881f10ae17d48478f07212e34dc4639518a3e73eac9b08ef11c8e39146fb8df91b465414a9f91f31eb1538e7e0819b0c76423ca718f06a13f1d5484f54d19af635dca684e3d9f1a3d6c6dc955aa6cb1624a4854ab9eb652aaa9fce0b186e52b44ed88a708ae418c7cd9317214217bc5109371226e4f146f68deb1bd21624aa6953f0e8547ce30b9390aa0b38349b48cfd1f52398461b8457203a3e6c92e8ca1144243f49b887ff2a094d1e7b292f0a68b2d748994fcd9022133c7e088570bea3c1c96e88c70a5a4122767d05f22a143567ae8fa9052e) (ReplayFast.packedGroup 6 0x41b475794051ce239ac7158e291b8e337c9b08df51bf2204470f910124364e4482e85d9286a40ec9639187258a312c68c908f1cb2066c35b9241187643c27b8cf591a7a3b3493e9435100e2ab481d92c720363c1c31d90f1106a30ec9a49241211e3dc40f3919122de3f6c68b92faaaaf369c6d18ed71b524f349f3957b1f523e849b08ff51bf637d46fc8e372a62422c86790f324a255ccaab93ef22563e347ad8f8725ba3a5cabd908b219e55cc9b095571b523fd492893cd1b4643cc9f792dd20ce3e1c7ad8f8d1c8e37ec6fa8e451bee1ffc7099253114e40749218ca12a8e455c73c9244a0cf444c7d0912b20ce3abc7d4953119be445472290ef11ba309c7058ebf20c60ebca9a8e0b1a6a337c7fa903721124b249ae8e4320364fdc7e081e7223a3f6c74d87890d6e479aa9ad3911682185c72192c9206e4222877d0cf2ae64e349b08ff51c8e54c476d93a5206e41b484490ef1f0e3d6c7c68dfb1bea37dc3ff8e1324a6229c80e92431942551ca9a9156a1df4b24889858d1db6337c9c8925b168243ba74bd0231d2e36e47058ebf114e418c7cd8dc32486410c92080071d0e3a349c08b1f106a3f149918807155a42b2abfd2c919e254da68ccd41288e45bc68c9172aafb200437a9384a1db0ecc1469384a38b43b48e250679f0e3ea45fe89db26ea382c5108f9b1d7d54d673c8ea4a79b4f346e6941b2a694f369b790a3135a46046e38eaf20ce4f32abdd3612af637346e08eaf226a480486790f32a924ef4a83557ba6de428c4d695791b8e3abc83393611fea433cab390f324a24ef2abcd36127fe274c45b93849ce739cc8d651dba5be32f274cccdf1d31537682d91eaaa3f408c9c68e471bee37e47538edb211e4e949c88e591c221e2483694d30a0e423492c54dfa4f23d246b194de9a0734f46e0954919be43cc6839115271a391c46e8849119a31643228ea71db649e49d28d03225641b427d93af29aa483c7c38cc320e23d74a8f90bf030a51847c9908f1ac6079ca6e54619406115c7cd90df144243846f291aaaa3f3d048a192fd005a446aa85cf830de24e347238e450ea2438486f844722424bac70d908f1d364e94a2b9390a9e73e0ca568c37203a3e6c6508a2129e64482aa4ccf32a9144067c19115271a3f045a082fd03ce4e4496e9101211d4e169b08fcd258e40ec679936b99ea233a7e6ccf919f6233a9b7cef10e5a43eaa0bd115271a391c76d93a520da505c75791352402433cab9d5732a9136867af8f99242553de6e38e471c8a251ca7b5425a4364e42816d02d23bd541e924904123fd33ae66192dd1d920d7461b86b7033643c2a13cf87284d44367c68dfb1bea3e740e7809d24ee4ca2730cf831cc230dc7cd8a2120bd336e4ce9172a10f3cd48cc55479c1a47b295cc497021215a495c4fb1866647aa95ccd3325f2466475392b91f624274847548da216523499d51bba35a35ae0248fbca45744c497b4f699fa244ca7d8cfb11ed13c5e7878d4319c63c5c16a8c03245248ac91392791ad646ec97e52b99f62434c95c51499f4a04244ed91489ed3551c7b44ed59e7641c29d1cd8f1d5955d66b3922ca1ab34cc9075339884e4ce293ed0f91e824bf48a1927c9e2734c479e8ab725ed39466a28d491f922bac7289150a98b2fdc8b554199ac634dca0c51f18dfa436e7cc91b0a90f34d40a79486a93f3ebc79e9406aa073ff482b528396024a0ca81873b22f13da695c8f69278d43de6b1875b22f142f63ad91769ed338ec7b44fb19c723da2a5ecd331f8215a426c908f223a358ca5e9418a3771074359911aa4372c0c4ed8b672349461e2c28b49230d398e4ed91a4a24748048a8907d2246425a819ce0b25cd52266dc8f5b174a52248194e55832a0f3c99f8d2aa23f36e488f531797fa4c5a6e1c8a71b86395298bc9db262d447e6618ec9223d3956453901d1f363954731921aa36746cc8dd874920fd406e0a785bf22dd47b67c18fdca73f35d49cf51a9849644147f0527d805a4fca88fcba52931393e72c8e4f29fd3b6e76d8d75223d498e6538fff113a498c713d1bb1c4e46ca65cce1502ee3e047ee554b910e438aa98d5312a96480489a9099199e32e46d18df91bee369c6fa8da91c8e3bc49c68ed70e5a50749d2927d1b8e37347148e2f1cd639c46848dd1280a43ec85189ad230246a4778872d240244d493e90fb214626b47359099271a391ca0e93a520da39c475288dd280a34247178e2d1c5638a46e68dc71bf637d46fb8e37199e400440884cf23da3e1c7058fa12052229c8318f9b2472406c7ff85ef180a288491a8eb51f62382c6fb8fa12052229c80d8eb51f6e418c60283af0bde40747c390011a6a44d484c938d1c8e4e948368ea5184e23749b08ef106ba454485e8fbb1a6a4e3472393a520da3a941a58c2726c23bc47d48fd521ee34d47528a7d11ba4d8482e885b29ca34a4a7d8fe51fc2275ca4f50f7a722276c87b91a523c23d647d58fdb21b64bf497d93f71fb23ca47938143258e47147f2903b064a3f8285ed08f1cb253fc85e86ed1fb63c1c67389c12a9e4e444ed91f1143246947ac90f91f5653127d8d2dd1c421bd464788011eba3ec47ae938d1c8e4e948368e3f1bee38dc7ea95131e264e4486a829723c246c47cc90da9f63423c72c86ed1c06339c9218fb1057e3eac8cd51eda002))) (q (ReplayFast.packedGroup 6 0x3bd27fcce151f02494c7fc9016a1d317d46db924f1bc6458aa0dd3ff2ace371ca0d5513a04629f48478d63123e544c69b910722ee3f9495e8fe1212636141079330aa3f37dc70a9253203a32847c08831040a042483c85971fed555e69b875b288e43dca0c8fd31e0e13640618cbca94352148c594a11fc1508e69f914328464bf2abdcf3f184e34cc65b92c720762ea4a05914327e554167e48135212949ee54c927aa76337d46fb8df9276153b65fb838722d5393e6fd8df71b46212c74954b99f820ac44af911d2972423a813ce471bea37e49a492ff204e3f6ca598e4f211d40669b08ff5206e42249648cb720462a6479f8df51c8a37e49a4901925fe34fc7ed8e4f1d354d266fd8df71b463ecc12d90712ac73dec749845729594ec635b8e592762415aa71ce47271a4e948368db51c2a4d5c0558f89217d4a066da8e1525013cbe95281c525c53b067c08e1510623b0492990c9204640742cb8f2e9d331f6c70790231b6e387c0ee8ee905c22c7c73dd0a1210144267a48c27206e4224a9b93511e12502c8a1954322113ba63ed81dd02ee386470f8dcd23aa227465382352142490480387431dd23a1473d9244aaff4d84abf8ff4aa7f4dbc86693af1ba2506c8675121a19e55ca91ace93050d3b76453901d194253da76bcef10e5a4d847238da91c8a37dc6fc8da32a622044267907d1f423b5c6848d4719ee33fc6808d451b9e4da49bc91391fce4ddc9c58c8524024e349a69135171e43ec8518edd22564ef4866937d1f0e48d46e0907327de425c8908d9f2a7e4de4778872d21f633fc680912b219a382c9b08fa11a12351c6a28da322724ddc90091351c8e4e2c9a68b8f26f23bc439690fb19fe340489590cd277a4df491a907d1b524da46428cf71b8241cc9f790972242367c69e8f8719be259c2b98c271afa4e3483690891fce373c6a58e451bee40a4453845720c6437c1d78e991bee40a47cd8a2120c60ebc2f78d3d1f0e4e34778872d29c6558c9c88ae113b63b1c6f68a03235a41347ed93d09d333a64aa8908f209a1adc9a48f35092e02ec30b92f929da4e447ed8d2f2a0954fe8118e0b2052418c1d7956327222b84581953e9daf3e846d38da31dae36a4a9893cd27ce55ec7d495571b9a370475791352402433c879954922564fbc9d7951f1b52555c6e68eaf226a480486790f3279a368c6d38ed727ce3704aa493ef25ba44ac9d7957b2a623e848748ec91bee384c929901d194243f2764d1131c1637049d78f872a923ea475f8c271a6a37049b09037211254dc9ae9435241e330c76490711eba5182874cd351b52373475791352402433c87993cd1b463704aa493ef25ba44ac9d7957b1f5254c466f9115271a3e849b08e471bee3a9c76d93a5206e41b4844953721d2233c6668f711b9a3abc89a9201219e54c466f91151bee316468191130de2384c73094f319864e4447d94d49ee355f49c88ae113b63dc4889935d203e521c7e081e7223a423c0b78e1729a639cc75f551fa046382c75f901d1f36328451090fd2226547c9dc903721114ee646e8dc121e6552489593af1f0e4b746e68eaf226a480488a8fa126c237dca9b935d286a4ee46618ceb1682417c8c38ae12721547e69e8dc121e6552489593af1b9a3abc89a920119be44549c693611c8e37dc76d93a5206e41b4844953726ba43a44678ccd2a3e3a9c8118f871092233462c933f29be5354675908eaa3f4ee4abe8fc1029e079c88e87552a3d541660f9154a7a33cd49e855639682185c8b98fdb133a558a890cdf70de2384c9298f71203a3e6c9ce8ca114422d0489091571bd63f6c89b8fc9230948d69b08d0119fe4ef49be93791de21cb487d912b219a3e1c7238d0927164d345c78d7d271a41b46d1913926ee480489a8fe726d2373c6a58d4519fa351c7d08da91bee41f49b892c723fa4fbc84b92351f0e4d846fb8da32a0948d66cf8e0b205248d47c38b8f0ae644d49c5938d1c8e39146fb9029114e418c7cd83af1442336c74c908f26923eac30b94c726e948d64538cdb2045531e4ed9390a6931adc69a8cdf11ba521c783808526921e246978e5723ce49147ed8997298d336e7c6938b271a37d46fc8db9262e49049ce8e591682185c66d908ea30f391474d903703ce4224a9b90e9203d3dc670994f2aafb337c5a088fb22dd555e6d38da31dae36a49e693e72af654c466f936f214626b488a938d1f424d847788e471bea37dc6fc8811099e555c9009135283a333c75793a51b8e38a47168e6b1ce23744a02906d282e237461390ed219a3e1cabe92dd1ee244d47578dc72afa4b747239115271a50749d2906d280a39c47358e2b1c52337c7d093611de237dc69a9187226a3abc6e3957d25ba391c88a941d274a50147388e6b1c5638a491a8d351f0e43b47239115271a4e948368cdf1f424d847788df71d9a337c88a93611bee384c929910120c653942f7905d28493b367ac8ecd24fa53944038aad1682079c87892e52722423c41a90631432385ca7551879c1640a44539063203a4b4c2f78ca1230e337c88a93611bea37e471b8e1f22024904a7293371f5641748ab8c472721461e7ac8ecd24fa53944038fc11682079c9c8908f143247827b8d0231c1640a445390631ffe001c8918f711bee40a483185ef114e3e1c5c788dd1c8e44549c6941d274a) (q (ReplayFast.packedGroup 6 0x506c88a938d1dae4d847fa8e471c7e38dca9886451db64e9481b906d21124b2489893611fea40dc84492c91c8e44549c68edb274a41b476b941b07da0ec46da8ccf1c7e38dca98908b1e7a34e498b8f6d1f163df4a4490711986096caaa8645217e3d4479e89ed250a4aac97a8e651bfe07cc5fb93dd232d555697c8fdb2aaa496a98bce47222a4e3476d93a520da19147dd9317223e496c9c8836d0bb24bf493c92850faa4d0c6bf8fe1223213dc7e49498a117341466791352402422c76b8fa521d6429c8895131a04654446988e0f22263cf455b91311f163df485f907125720f3c95690d8a573391c9c68edb274a41b432283b11b6a4be495c8fdb24b655ac1b4900ca263391c88a938d1db64e948368ea707da0ec46da8f5b1bea37e489883ed076236d47ad8f8d032a0f3c95794bd1db2329c008933524823bec7e58d2f1d02466c4039386a2634be492d8efd8212276c76c8efd23354bd685f8f511fc255ac2a59236a6873d5491b55119c1e408c1f683b11b6a3d6c7c68dfb1bea37e46d18e371f06544485a800d11323284952933524863bec74093a120be4d0aa0dd361283637346e08eaf226a480486790f32a0e552497a941b1b9a3abc89a9201219e37049b0950721e6552476193af1a0e3e8488a8ed71bee54c47fc91132262309c8258e151b82341c6fa8df71bf236dc8748ca700224074a568f671ed63db4920883500ba498c6619109206e4222884d53726a250d2825d02320963dec68193512a5e4222825c7db1a66309c9b095071e7e38549c68e471bee52b4730845721be412c69993611b82541c79f8d071c7e38dc88490371e323cac844953726a2349c74f90c2a0974e949c881bb1a064bf473e94b3133a378484785691fed44c69b08dc12a0e3cfc6fb8ff91c2a341c88a938d1c8e3a9c76d93a5206e41b4844953726a244c470a8d071b824d846fb8db721d2329c0089043203a412c7c494aca263408c3ed91310ba6042473091d31ef63e2400890711a06412c80e8497032a360482b911b1fa21adc8478d631f3d44c67848ce51db64e4492d8c03226250ea97ad2dd02f603bc4674e618ba604247fb541ba6de428c4d6936128364dbc85189ad26c23fd4730817b01de4e146e38eaf226a480486790f324a2233a730ced71cc254fc70a8fa126de428c4d69115271a4d847788e472a624b7497a8f671e623e049a490cf1eb2480489a941d1d5e4e946e38e6b1ce2501483694172af6309c8118db72762423c93d9422a6933984a9f92f51f023cc47b392dd1dae445466791352402444c9a49573184e3e849b08ff524ae38546da9019274a4e349b08ff51bee17d494093910376409c82092c8a4af408c65b92c9206e42229a4ce612a7e4bd47c08ccf226a48048898f891ef63cc47b392dd1dae38547d09115271a4d847fa8e471bee54c43228ea71db6505c9d28db5206e41c4836908925922a64338934924ae2a647239115271a3b6c9d2906d1b6a3a9c3228e151bee17d49d89281211e4e4492d94c10eb6538ca1f5257a04632dc0ca83cf13da495c95792a9297a4f5c8c494e327221514a5b94a6a7af3c7c78593d71f994bd696e8ed71cc254fc70a8fa126de428c4d69115271a4d847788e471bee54c440884cf295a115c831901d20160ebc003801119424bd48679201226a507475793a51b8e38a47158e2d1c5e39ac738940520da505c53e951f171e309c723938d274a41b470a8df7295a407455f801120c60ebc2aa845724d2434492f925d114e3ffc85189ad1de237ec71f8da31b6e17d4a67924f1f56475c7d58db71c8e4e349d2906d1c2a4d8470f820527624e4484794472a0a1d6ca228e7322e9475e7ac91d71e7e508c84780c30d6e3964a7f8a1922ca0784099919d1d264c3c985551fa04655ec7ac951f27223a8caab908f0ad21adc82c8f0723463f2409a80ab22a2510ca8490f8a34752848d152f59dae3984a9f8e151bee52b44538fa11b52369c66791352402422c97a8ccf226a48048458ed71cc254fc70a8df7295a229c7d091151b52369c9ab923f184e3b5c2fa8df71b6e40547d58e15295a229c8218ccf226a48047cd938d1c8e37ec6fa8df92a623e3494080eb1baa484c9d8924122263ccc6978f3f20324e949c893db1fd250f484753579dae17d46fb8db7202a3eac66791352402385488a938d26c23fd472395310c8a3a9c76d941726ae4e947c6928101d640dc83693b12722444c844908f27d61d6c79f92c9287e530297ad02325ea309c91f8ccf226a480476b93611fea37dca799113196e4b2481b9088a5eb333c89a92011dae38546fb94ad203a004488a938d26c23fd4a9886451d4e3b6ca0b93a51b6a40dc84492c929e6444c65b8195079e4abca5e91631db24d5c0618545223a4e4492d86cb153250fa8d1d2f11326479aa50c6cb171e3f6ca509442a61f4c3c97a91a29ce74b1c601903aa9e736d40758ec09cc34dbc85189ad26c23fd4a208dc71d5e44d490090cf21e649447614d039a66483c83851bba376477a7b8cf0305c1412ea8386451fc255ac85f90371ad23d34844953726a23394784877f209533366f891dea8c30f3c95791769d933e048218ec91132073c81c4cd382ee387c6db8dcd248a334c6538899210242d458f8def23a93b267c08e3f1bee38dc82188a71132244c97190390e8a) (ReplayFast.packedGroup 6 0x4e447548f1705aa17b44678eef29aa3b9466193dd20be3e2c85f4dff9bfe399403c8fe11ad24274847856906663c0c8e9551da75e3afc7c38f9b1cc23fdc51093911f8213642b4905f05aa44748478cc3118e5472781cf030e854ab67c39014a13b34e479e8d1d1b8240dc844953719ca350c723938d1db64e948368e3f1c6e4274a6c92ad1df21d6ca3052ada722395497c83cf255a4abc6959133094645c272ad53b092e437c8388b3514063df476353bf9a723cf468e8dc1211254dc6728d431c8e4e3476d93a520da3a9c6fa8e3f1bf238dc7328dff199e423c7cf8d63277e395477c9390999f396c7c78db71c3a3dcc6c54f9f82863cf47da908f1ac653647cf536fa8364dbc85189ad222a4e3476b8ef11c8e38fc6fb8e372a6220442678ccf219e480489a941d1d5e4e946e38e291c5639ac7388dd1280a41b4a0b8c2714fa1164a628f592a263bc466794c51eb2433c90091351d5e371ca0b8b8f1c8e44549c6941d274a41b47388e6b1c5a38a4a0d936f214626b476b93611bee54c440884cf22623b5c6db8ef1199e53147ac90cf240244d47578dc7282e391c88a938d283a4e948368e711cd638b4714941b26de428c4d693611bee54c440884cf1f760fb42fa953f0bea0fb47dd8db7184e391c9c693a520da50146e88e711cd638b47148dc7214626b471f8e371e423b049c88e630e26234c76f92931ffe493c6c591231c02423c82a8d6329b23edc75092bd212554fea9f8e151f0e40bc80a94cf114e3eac3bc8fff2722448c2ec8d1b0d96030c7835131a5ba44c4a9f8e15205e282c453901d1ffe0044ab893910a424fd46b68d9d1a3640ec2ec8803258e45447f08f5d1fca1ec48c594f91f92436c87c5513a046544c7078d331e92309c0cf8e47222a4e349d2906d1c7e38dc79e8f211d8244c49c892dd13b60fb408491a50e263b7c82d8ed923a6381c6738375262e423ca6b9020aa2754fc7c3902f1416418c80e8f9b0bde301451095131bee40bc83185ef114e3ffc91c8a0b204634cc723938d274a41b4a028e711cd638b47148dc726c23af493e8f871bee38dc4038aad21e23e447ae91f0a4fb49f47d58d6d1cc64e42a89d2dd2a2644f46138e47271a4e948368e711cd6371c9b08fc112be4e449fa921aa27b44f46138e47271a4e948368e711cd6371c9b08fab0ef24e4429093f5275944f689e94cb1dc23f6c7e8824d21f2478c7a091a527da54aa90dcd6d275b36749fb93aca04347ac8998fdb01a64be2760cef10e5a4d849fa8d6d293d398e7158e291cc53c86723938d274a41b4778872d1f561de4a4f93f52721531666790cf240244d47578dc7282e29f40cf8dd12112391c88a938d283a4e9483694051ce239aca0d936f214626b476b8ef10e5a38fc6fb8e372a622044267831f1c323e0ca62941b1f063b5c70c831f1c3e333c867920126de37d46fb8df92a6236dc7908ed71b6e3864a0d831f1c3e333c8679201226a3abc6e3941714fa391c88a941d274a50147158e29271a37d471f8df71bf238dca9883ed1d8217d4927953f2042329c8028fdb248217bc6978e592436423c9c88d3b29b242f2790cf2125ba44d47578dc7214626b48984f21a32a54faa62d023298a44d47578dc7283a445440884cf1e42408c6988f831c320c7c6e890891c8e4e349d2906d280a39c47358e2f1c5638a4778872d1bf637d471f8df71c6e0fb4a23903d1c0e53c46988f831c320c7c723938d274a41b4778872d1c7e38dca6c9345209a47cca529391001a4534aab54f1a11e53c49a2904d209e52940068ca11dbe44fc94891d31de644941ba80d9268e0fec711503d87da408c6988f831c320c7c8108ed9194e08d481e9007266e42d4a2190d9209d3c8689892dca98b54fc8178a0b26a6407482680111942455c85a8fdb1f66165c8e98ebd25ba544c62394430e324e44a428f071fc23f940c5898129893af69c694470ad23af2a23ce47271a4e94836810909b215a49c88f07211e511c46390f6a32b40bc5059015114e2c7c92051318baa15249c24ccf999e44d49009131224135b61b682d52759503e6b4940ea62f34740cf8d6329b248b41359132a6c736a46d19568a263506c9e68ed71bf637d46fb8df91f1a3d6c6da83b122624b749b18e0f262e4d847fa925121e636a46d19568a62f54fc7c3902f1416411c4538f9b247a4cd4920924314423a048cd84e10fb24b829b1d13125ba4d847fa925128363b5c87993cd1b5237dc6d19531298655a4a9f54c38762530a898d41b1dae0ec46da8f5b1f1a37d46fb8df91c6e54c41f691311c2a40bc8239363263d44c666791352402506c88a8ed726c23fd4a9f9131033e2084613834b262e3b5ca0d83ed07623d6c6fa8df92a62383c8455317a04654446988e0f22263cf498b8f8b1efa41c424b8b5d268a466490792f91ada34449649037211135b67ed8fbb076236d47d49115271a391c71f8e371ada4654756906d2a823c8478f8d8f0b564e446d292bd021240340918d892126330c6ac91c4a62f4d847fa93171dfa3cf46988e3f1c6e3c4c55b836d25f24e449f28e4521c60fb41d88db51eb6391caa09009100e44148cd8e9b144215a4a8a5317a59240dc844531f914e40742b4933524823a0498f4efd87da0ec46da8f5b1df9422e6da8f8d249e329c99a805d248144c666791352402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d547ad8eeb1de21cb487d8da322724ddc9bc8d0119fe37d46fb8df9298643349b1909707da383c8455355a0464d547078f5b1b6a3e34778872d21f64de46fa8df71bf238dc82383ed1c1e408c6998f5b1e9236d47c68e471a124e2c9a68c271afa4e348368da322724ddc900913526f242247f38ef10e5a37d471f8e451bf238dc79e8ce3211e15a476c8ca700223b7c91e933524823bec740921725c20fb46da85691db240142f780111df6227492e89db1dfa534489b91ad1efa46e2970d39d25c2466482f8f7d2099411e866902f263e411a9aad09726c65484866908f208e1c647e08f0726aa454c33c934ea6ff4d846a48d9f20fa4dc46da8ef10e5a43ec7238d0927164d344b38573271a368c89c937724023f9c9bc8d4b1a8e38fc7228da71c6e4dfca7990cd1c2a477483e93711b4644e49bb92011c8e34249c5934d1fce44d461393611a92367c9bc8ef10e5a43eca7990cd287a425c077817b269d477681191dd1c2a3bc4396937f26e236d47238d0927164d346138d7d271a41b46d1913926ee480489a9379211237ec6fb88312ac63eac0dd939d0212529c80a81231f1245449b68f0d06ee3bb28eed09701de4d3c8a98f0701864774684938b269a2e3c6d1913926ee480489a8fab0a8a4e742908bb728654776a90908f0e321e248ea889d24be498480592df23ba32f42108fb8a37309fc9884ce3833e373ca6c93171dca338c9a755219b9e247c9aa92bd041e424aab1cd3329b6483c7d995632099544656d91dea87b385479f8db51f1a4e2c9c68df70bea20c494093b1273a423c0dd943ca9e7340467f8ec29a9333f49b492c723fa41f49b88ef10e5a43ec6d1913926ee4de46808cff1b5250a46a4902329e65444a9090972ad24332a79d07d26e23bc439690fb1b4644e49bb93791a0233fc6fb937f1d864334a79909701de05ec9a74d499c3250a49b88f8d1c8e35f4684938b271a41b46bd8d771bea37e46a48f5b1f065564aae91ed27e5352670c907d28524dc4778872d21f634249c5934d0696368c89c937724024de46a28d491bee4dfc8dc937f1a0233fc76151b9a19a53cc7c09097237252fc8a854d5877644da8c6c3e72319452e51a81372296369466181851eba466aa0fc807283d48ae03c8eb2a7c73df48385545a2923e2c8554ea59cca0fb479e8d1d1a663d243ed8e0f184e0a246e08e471c8a438c81b90892a6e3a947ed95451d4a339479e8d1d1a663d246138d63146a48b47f2815920124bdc6859542aa8b3a6c2b48e5723a6227411a90df212254ec8aa92f7091e342caa24e55903e38746db9043194e1f6c8ea50eb9a723cf497c92fd1caa43aa942d537206e422277ccd391e7a34747a48c27033e3704722954b1d3640dc6b190892a6e339477c922d250a34e479e8e3f1c6e395461691330b724f8a942d2f725f2342caa191a89e6f01e4170514f8b8e5532926cf7d18b6438292dc48f22a93dc62c4949111a6469a752cd391e7a34747a48c271d524bf47f28d0b2a8640227b9ce5b1f1e36dc7b990e8aadf38646db8dcd1c8e39141f6956f21d2288c6539043248954769b78dcd1d5e44d490090cf28363b5c1448dc1222a4e349e68e471c7e37dc71b95310c8a3a9c76d93a5206e41b4844953719ca547496e8ea52046383c3ed8f711a66496c6e0954921e636a46d19568a4b74ebc7c3902f1416539c7fb84571f36380c86f8a212a7655448388f3524b6408c67294b912be4fb45d6908f198649348a7525ba4b64e4479b928519ca3b6c6fd8df527223cdc60182d50bda48aca6a8f1519863e74909528598060b549428fe124563cb491b4f719dae4dbca8e92dd1b82373475791352402433c81b954921e6506c9e68da91bee368c88990fd001a3e6c81795691da13a96a8e92dd26de373475791352402433ca0d8ed705124f346fa8df71bf254c46db93bf1b8255248798da91b4655a29dfd3af1c2a3e1c8178a0b29ce40544538f9b1bd22c7c9208a211edf3dbc75b515d9efa457279bcedb24b64e4416a92fca1d70b549c85195a32a4ebaa8ed36f1b82373475791352402433c81b90892a6e445476d93a51d4e5524a0d8ed705123ea49c6953107da547476b941b07da4dbc6e68eaf226a48048678289222a37dca988db70bea43ac79b83ed1c8e4e3476d93a520da40dc87982891bee37e49df8ea51ee2370481b90892a6e391c9c68edb274a41b4322828921e60fb49df8fe10efe35a47528d391e7a36dc7538dcd1bea37e484e908f1c3a39646c58ca70022490477d8f671ede3adc8cd8a03100e276c838938923324e427b8ce0f0fb601e47b890e89e6f4ab49d750eb9dae36dca0d83ed1c8e44549c68edb274a41b49b78dcd1d5e44d49008fa5222643acab790e91446329c8218ea4aa3b408c70787db2a3a1f6c70783ed206e445476d93a51d4e0a249c68e3f1bee37e471b8f831ff2077487e8ed1001a32846988edf252e44fc8e9874321c23f0408485691fa641c49c8908f1e6e2d746b194d9250644caa8ed1131a6654743ed8e0f07da370481b90892a6e391c88a938d1db64e948368ea70c8a552487982891bee37e46ff87db1c1e0fb47239115271a3b6c9d2906d1d4e0a2471f8e371f3e15a48e98011200a3bec2f78f1713b6534ca2a4f179e7a34cc6728e47222a4e3476d93a520da191471f8e3724b6) (q (ReplayFast.packedGroup 6 0x3cf49ee904d14063df49278dfd1c3a423c6b194d91dca4d3c66492bd1ca2424c89b93311d4244bc0ec524f87da36dc7238df51c8a37e49278f73113a49b486f924ca55b4ab48665363a12e4d8ca2d4f379c1e1f6ca7390cd26c6425c1f68f37249d405e8118e0f0fb6405c6cf8d33273a4d849be90171b3e34cc7a487db1c1e3bac9b48c8519ee37048398e471a124e2c9a68c27033e4e349bc90891b4644e49bb8fe71b9e35ec6bb8d0119fe33f47d28ef10e5a38fc71b8f3d26c64f7467190971f4241348478f7d2aa215a4a8b8314a73b43347c3902f1416539c7fb845719ce3f0486f82db2aa2358c826908f1e6a46644af939ca79b3b5c7238dfb1bea38fc7228df71bf238dca989115279a4e34a0d936f1b9a37041448eaf226a4804867951d033e309c2b9834b14fa483ca8e936f1b9a3abc89a9201219e506c76b8289279a37d46fb8df92a6236dc9df8db7051237d46fb8df91c3e38647c1956f25ba46546e0954921e636a46d19568a77f444c9df8dc12a9243cc88a8da91b464a6c84883ed1bea37e47078f72a123383c2fa83ed051237347238e451bee37e4874889d046a401485090df24da42442f78d8d249a41c469c8f3d184e4e4469c8f3d1a3a3d246138dc11c8a552c81b953b21124bdc97c95371a163f6caa1954123523a6c72c925aa723125c8cc92f927223f6c4ed914ea53755a496e520fa046383c3ed920f0fb6383c8118dc12a9243cc1448dfb1b5237d471f8df71bf2368c71b8e1f1f06077487e800d113232842238edf1f364a5c94c929b21ba4a8c89f902f0e8655449d790711a624d147d095691fa2474c96e84d90ad23ae48298f911cca3a3c8e183e7261646844039338a41f444c699920f1b82552487991151b52368ca5c8f3d1a663d243ed8e0f184e0a246e0938d1c8e38fc7228df71bf238dc1f68ef907da3cf469987db1c1e309c0cf82891b823a949d285691cae474c44e823521be424494290eb2a763f6c97b915505aa3f449c8934527c64522942d537206e42229d2cea5274a39941f68f3d1a663d243ed8e0f184e37049c68e471c7e38dc9428ce521d64c5c7ed908f201252cc7f2939103e6551277ccef90fb6383c6e6856923a62274850922b24d93be677c93a5250a339487593171fb6423c7f494b3005a55149c854b9aad24b72907d3af1f0e40bc50594e71fee229c22b90631f36381c7018ce71f82428486f9267144255448388f35092e466490792f929723f6c6fb902f1f36288483180071f0e282c1448ff71f8234cc7228e6109b215a49c8911d1d36552c4638d63146a04dc125907b1b4a3f44a0f54b9a5ba52e451087db1c1e0a246e08dcd2a9640dc84495371a1a5354aa58fdb1442223c1448dc11b02452c74d895f2a5a484c8cd8eb71f3a3e5c8c654d5a48a01e43a183331d36092c8a554b9a74a4e44a5c895f05624fb466190372a4a42247f495371cca342c6869053228a1d0c8558deb29a9405e3ed8e0f1dd64da46428cf71b8241cc778872d21f6391c684938b269a067c9c693792112368c89c93771fce373c6808cff1b5238fc6fb8e371f0643f40068ca11dbe3e6c89f902f2aa243348268d31268a3e84ab494d923a6425c2b4908ea25f3ccc8a88f5d24854f7679e8d33092e4d148cc920f25f253649ee912e9a8f36dc83e8eeb26d2321467b8dc120e6391c684938b269a29f49c68da322724ddc7f393791b9e37d471f8e451bee37e471b8e991f0655bca8c9097299a340467f8da91b4655a2a66d4cd219935f69b88ef10e5a43ec7238d0927164d345c789670ae635f49c6906d1b4644e49bb9201226a3f9c9bc8d4b1a0233fc6a393611c7e38dc83e90171b3e3cfc9bd93611de21cb487d9371202e367c6d1913926ee41f4a358ef10e5a43ec9bc8d091c8e37d47228df71bf254846db8f3f1de21cb487d8e471a124e2c9a68c271afa4e34836937921123f9c6e78d0119fe34cc76190cd1c2a20c4a248f671ef63e249d8904d233e4db2a90ce0f0fb654846808cff1d85548686688311e6e43a2a35d09701de05ec9a7537ba0463b0c70787db219a4dec6998d0927164d3461393792112373c778872d1f56379497e920f209a3deca35537ba6f6383c684938b271a391c7f38df71062548470790231c8e34249c5934d0ae6309c6be938d20da352c6a28ef10e5a37dc6b191cb1fee43247e08ce705b5548684785690d6e540c8e9537ba12e03bc9bd9521269e4e74847915312be5344783816f0f12476c44e828728ee47528edce451b4e498480591daa39734cc9bc90891ef63e24826936d092e472a9bdc521176e4dea79bcf73113a428479b926ca02f391c684938b269a259c2b9938d1b4644e49bb92011fce4de46a58d0119fe351c6fa8e3f1c8a37dc6fc8e3720fa386474c8ec3219a3e0480b937919fe34046e78d092716391c9a68df91bee39146fa8e991d8643347c08e1920fa50a453e8967271a368c89c937724023f9c6a58d471c7e38dc6db8ec91bee3fe476190cc9d93425c077934f2a32454c7838ec917a2334c8ea8ffb1971405e7fc90970fb6077480b80ef001a4d3c94b91530e863c1c3c49521211d4dc6778872d21f6391c684938b269a259c2b9938d1b4644e49bb92011fce4de49b48d4b1a0233fc67e8d4726c238fc6fb8e3720fa4dc49638db523fa35246cf937f1dd6) (ReplayFast.packedGroup 6 0x368c7e395311b5637049108d091c8e41847628f95233242ac88884cf23fa3c0483991ff219e33d484492011d863c1c9258f8b271e3ada7e3d3e72256252c67a90f3259654dc8678f8b2112480475b938f1e0d4df68fe937d20e53adea988dab1f423e546e0922120c23b1488884cf20fa34247f793611de2391c6d48da31d6e46648558fc71b5634747a59111099e41f4830954b1db634247f78ef11c8e36a47228da319ea43cc8079073219e3d646b48d6127ce4b0474d877d292a4f4a7e3cfc719e6552483990cf1eb24f9c85a877d1296328484b90171df635d27e3d5311b5648846848e4720c23b148cc90ab1f423b6c0cf9111099e41f4778872d1fde36a46d18ec322564f9c8fe8f01249647fc8678f59211242d47e38ca1209a3bec9a2913708de3b1a6bac807226d3b1e40390969d6f36aca988fa11b824444267907d1de21cb483090fb1db63fbc9b08da91b464ebc86690cf1eb247fca9b90b523fa33cc67a8ca127ce3bec9de93ef2492425c75b8ec71e2a36ec9cb5199aa623d347a590611db6067c71f8e371a3a3d146748e9f210635941cc900f26623b9466488cea71f54c48308edb184e067c9108d091c8e38fc71b8f3d271e36aca988f3d20c240dc86792211d8a3b6c613819f2222133c83e8ef10e5a39148cc9531244241847628edb14fa309c72293a902a235d493892f9243e07bc1bc8997272e3eb474d5199a09a4d149e891991fa211bc7ed824b272e425c74d8c1f0bb649729c7d0ab271e4be474f80d321060e64899525d9d16479a7d6c7df1f593e56778872d21f63fbc6d48da31a6234d486693e723fe47f2724c37907763e2c03c8ae10b8e37047328a2106aa2b344178713114a55348d691af1f7a3d749f68f99235646447268de907ce1014744907f236a39247ca827324de37e46fb90cb0e8536ee66e80f111f6489279bcef10e5a43ec9b09249216643348ff5471aa62418476d84591c7e38dca3891bca0533f448bf4d53aa62418476d8a7d1c7e391471b8fc111ae3a6c69b8ed31aa53d8e5fe8f5b1b722614513933511a6477a72fce5f24d249b47cb8e22a76f3d6c27b93b69daf4e7c76b913a9b6336c47b18f871c1637dc81484571f36418c51093ed1e6e0eec1fe8dbb24d2497486f8db11b7a36b4213931124d638dc6fc8e3f1bf63e3490993251cca557471190230b2e3bca6ddceb71b763d6c9354f379b624dd489b8dbd24d533fe8818e4ca84f3f54a13509ba13654c66d595309a033d040f98ea899ef0db49b4c2d503763bae7759248a02f49246798cf91dd74b2c9becdc1258d4f7e7058f7b27bd51ee54a947b234d3f7e2a58fde9afb1ba41fe91aca6e3247c8bb53d59b6e4f52ab6c1dd1b6e1f6cab6534da8e245c2a47d2f3291d4fc669b8fc105624fc2847c50921472fdc85d506d9e824be29b2d2451cb64d92a01cfa125cd4f4e72c94a9268d55d678c9574a28f17648a34ff1a58e40ea807ccd919aa48b2a00d009132e2424a0051399ace44e2745cadf20b642943898e8b2159520619994810b8e381c80791ac9ceb39d46a68ff127a63a7c71c940320d9426673a906c9adb4d9c6b65579a6ce55e2a85d50b21314e169b39384a3034d9c8c05539a14654e29ffd36727fd44ee73a913aa1a7423c869524ba146492a74ad0a31d29374e73a8dd2a40f39d4903526b9cea49aa963d367258d482673a92089cef39d473b52179cea485a90cce75243149b673a926ca48b39d4922520b9cea482a839d0a320e548fe73a923ea73f39d47f852cba1464b2a9acd36726b152a6a5481cf015a4e7a676ce9f0732420a674cce919da48baa8dcca52a354e3630b92fc9ceb39d4830546d9ac251b29c5c2f125e144e67a7839908d24cc29bccd3126893aae9f38eaa9a9723eca914d45840a40e296bc1611d7554ce3b09377899245c288ac7611fc9549e1079526a26b06eca1d4d6f9abe3d3c6b7541995765062901cf85107a40e28adcef10e5a4d8479a8f3f209a492484491fea44338fc71b93e09c97418471f8e371c963a7c8414d759fb641847228d750496550474d8f7f02a20ccc91093a8a69738349a5506d9fe2438c3a04fdd9c263e0499a88991fb9552eaa58e4121a6456c83650d3897e434c71c9099240654c495e909aa1a74264901953121a6426a851cc8526cf26b49b390a2a133426489a9201222a4ddca994cc1997e32ec62e8cc125ad34268308e4521c541866d590612a614ac69588472a78f35349e353cda06e42c47ac4ed79c623a7aa98c811099e41f4a988da31bee391c77893610e5a3b5c9e68d091a8a352c9bc91391fce4ddc9c5908924024e349a69135184e15cc87d93711afa4df4775901720fa4d846be937d1dd64da46428cf726e237048398ef10e5a43ec7238d091b4644e49bb93791a0233fc6fa8e451bee37e46db8f3726c23bc439690fb26e235f49be8db720fa3bac9b48c8519ee37048398e471a124e2c9a68a7d271a368c89c93771fce4de46e78d0119fe38fc6fb8e372a324d8c71b8da322724ddc684938b271a391c9a68a7d1b9e3f9c71f95191b6e4d846be937d1dd63bc439690fb26f237dc1f692ad26c235f49be83ed1de21cb487d93711a8e367c6998eeb1c8e34249c5934d0696309c0cf938d1b4644e49bb920126f242247f38dcf1af635dc67e8cf71f4a37ec6fa8e3f1c6e))) (q (ReplayFast.packedGroup 6 0x4132773d3d11d523b8c77350d5a276309c86a53858b4e4bfa65dc333213132fe2ec91509b8b3ddc6504d51837a4552712cddf1bb2490444c92ee9b673e7472b819b0f6a38e4943d05b264d3f0e78c8d631a6e45dc7e1847f14c24a1a7e1cd371ac60e548b8535f8bb622f49af532f824e2edc8c554bb9c3240e28dbd1911d0646da862c4cf20fa3f242ed88bd1436425c862915120de559c7868a691e7e32dc54c94baa6db3fac6da8ed8a133479c70091e8a453385c19991e6a44f257c96c512985aa44a28e8c3b123a135367c2934aa7d352acabf5223a21651eaa99cd372a65363e8de8d8f22fd4d067ce8a95267534a67ac9070a06b40d46858d9722e54ddea3f8ed0a1373ea47f950d3a44254c276bce4b2a6144866d59120a8ff36ac9e655679b56559aa97cdab2a5d4e5e9cb9530a1eb420ca9850cf9b56433a96dcdab22254e7e72d933aa16307744e892eea7e750dc7294ebb954e45f289dcea71a114e5605591bca22b02ac5a78f4f2379438e706833326963d948f25333a53a4a4c14188af0f0a394a943d28726654f861b693f69cd3274451192ee9ccf399c7328e6927c2438c8049115215539d67ed8fd11cce39947c78e691f2e1d9c55685df10de438c9f090091fca36443278a351cea4e5489d81091f0a081470c8ebb1a8a4fcc44c8ca1200e2a5457f8da71bea36a46fd91ad247e490c6f891491ec144ee6d58e6921c644ec267907d1d4e29f40cf8f971ac63e3c9e690891da234ec88990b120f648047ac8fc115763c1c9cf90231c1e030c9bc90711efe3fac95d8369152a55fc0b79149235a17bc57f92db1bea37ec87a52bba576381ca3f52bb9f2e4aea7f5c5d30a8a55faa3fd1a728fe4eaa9cfcf971cb6162495dd4912652234c8d38da71b52174c2a28dd2a72b4e54a984e759b561d9c4378e6921c644ec267907d1d4e29f45568fd11cea42c47f34e758ece21bc73490e32276133c7328e6727c240247f28ea714fa177c6b18fd11cea21bc734876721c6177c7e88e671f82079c3ad92bb1b0239947348ea714fa35dc7e8939f1fd63f9474f8ed712621d9c6b390d3213635bc3b08c9b204634dc9bb52bb899e4aea73ad10720f6408c73a953116064e5a73acd41257544ee6bb8e7522754f869f09530a57739a48718ea71d3e54c484192bb2a3635ec6d58f01219e48048a88a9527e627444a39180a4ff36bc6fc8df5254943de8c08d7a9d770da44a393f39f2e469c2f788d322164cec70092029fcf36ac6b193cd1eb23b447808d3b20f6079c6bdcda31b524f9c7f74d77910e35dc6bd8fe71cce39b49f94e75910e3a7c9cf8fe71cce39b473a50d3a1a63aec7f3939e9c634bec7188c271d4e3422718cd9b0b4e3d248a18f311e4a3cfc7a08e3121ee33d493f92bca1ef29f46bd9023200243dc81190011a522a7c8bc92bca1ef4af46b190f722e248b48078fd12682488c6bc90169c8354c46b18d672106434c7208eba9af354c46bc8d731c8e34249cb8fe921561624a3e83bb1cb63e5c9f4533fa19a54da720cd791ae639a47208fe8a57b391471f92bca4ff40046b18f272046339493f933f0f763534913527fa00233946b18f271e4a408c93f928724521cec6a6c24122f14f1e70891e49c633a9c6844e3b8142349a73ace751aee35ec9f94e399cae073c70d9154a3672b341aa91b2a137426c71c8e3b1c624f1c6a690ab26da4262661c65911a64c1a887c94d1e22443a718d5311c7638e4718908322763f9c6614e9599f633e49de54cba0463e1ca6554b197fa3f3ca58510d9ebe395c8864ef79b7213dc77b54ab9f9e2ff4a5551079a6e3f5488354379c221034a1b506b9a7a1acc8354fed9fda317474a55299e9e083ca944d4b99ba352a843cd33210d35c66b8932e9b7f36fc6d58fc29ca7394c6d98e24a57b426c74d92bca1c7426c87192bc9d773a6c3a04cc3a1c61d02962d2c519854b5e6b1891f16fe140461f95310ae63b6c96b8ebb1eae354274cce99200145261f69148a1e33ebc878547b8bde51ea8a3c521228d3a2e1bc8e8aa68f386c9a3520588124812aaecf8f2ab9514e69e9452aa5b3d6ca9654699f9e51a2864ce15219135f65708d7ca7ab383c9ea556d9c1a55b29d5ce0f27554a061e99280a7af26ac9eb501b99be406a660ce0d2aed539e70a94e6a9f734dca7d51179f5e445a6a5cf111a95351670c8d44aa473c44a9150b39c2642caa43ccdf290d43867be90e0aaa33df4aa854e19ad25382a26c4872899502627d9408a74f35849d353a99efe4ea2815c8d720554f4669993d0a95352a444354519c265142929ce1324a55506aa09060a94b3834a5254939212524a9adce1326b5405e80b8cc0a1cf439c6e250759bee37e483a4fc79f8e54c491090611d8a34747a58edb1c7e38dc65f8f3119d23d4c74f9082997f54c467c8cbf197648846848e4720c23b146fc8df7120a3e548cc90ab26c23fd47788fef1b52368c9c28dab19e637e46fb89051f2a1d0c88884cf1b82427c6f18de91be25524a9b8eb7219e42249c794fca70b49449c292c723fa4f9c8b395311a3a3d2c8308edb1c7e38dc79e8ce91ea63a7c84151679eb2459c3e3934b19423e844a58efb25124d643ff90169f8f37e46fb89050e86427c6f18de91be254c46d58dc12442342472390611d8a3e548cc90ab2222133c7f793611b52) (q (ReplayFast.packedGroup 6 0x38dc8d990d32562391c68490ab257a34ec7da920119fa3a7470693031de21cb487d8ea708b229f48048dfb1bee3c647a78d6f1abe45dc8b89533072a3f9473286331fd23d2ca369199245a332c687930528e242ec7988f471e763f5c8cb91ff2112433482692ad1b29465e9b0903b24921ffc7ad955923d946ce74f90f49b2b0c547794cfda60634247538a7d1c7e38dc8008d6322ee079c6ca8cfc9a77434c95892bd1c8e34248558e3f1c6e34dc6a08d3b1f6a48046ca8e9f21e934ee8698d37200234ec6a08d3f1a5a4c0c88884cf20fa391c6848ea71de237d471f8df71bf238dc96d947f1eb248047688f011af636dc74f90f51ade54a4a8d8fb7131a425c8a8946d10623fa47c78e5b20863e743da92a5114e46cc7b592e69b2b434c70f900126063424753845914fa391c8049111099e4d846fd8df51c8a37dc6fc8f4f1ade546c7db8c9b131a4544824946d1fd239947ce87b51fca365485d91971f923cc47a390511eba3d7c92593ff1d3235ea981ce3f1c6e4c0aa52cd6f19fb3a7c87a4fb5a1a6342472390cf206e42248ff90f31f6a387c95892bd21563a9c0cf93611fea37d46fc8e0d19fa434c7238d0921563d1479d8f471e624d8471f8df71c6e433c96d9037275e41c4706908923fe492484d94a526a6003461b8f9b254251ca67eccfd21a6383470f92b1257a391c68490ab1bea38fc7228df71bf238dc7c092ad001a42d490b8dcf1cb641e40ee957f1b7249049b14dcf9c7e38dc6e7947099fb3b4406a8d3b2266367c67e90d31a123a9c53e8e471a5e396c8b88fe9061251b4a8c900099fb4a9467e8f8324923b0c78d8cf32a9533f68698e471a1242ac06a8ea7206e422422c90091c7e38dc18a800d10ba42d47f28d4720e22fdc6e791969b3f3c048798db71b7235ecaa4912aa6c7229c4899362a16b434c7068d091c8e39943198fe920f23d34a385079a3fe4d8483c90b5272e426c05592489a8f37ec71f8df705e2388a958d0d3257a391c68490ab1c7e38dc9588d5f1d3e43d2958d0d31c8e342480492b11fd239947f290231d4e29f471f8e37260654ca711cef3224a036471152ad9f0238fc6fb8e371f364a849b1d2e324a63bd2981ce9f15a243d2958d0d3204634dc6848ea714fa309c88884cf20fa391c80493611c7e38dc7a58d731e9a3584a3691991fca3f2c74f90f51e3235bc5688ed31f8645c4960839503de433c9169037275e339c6658d0f211254dc8ff906d25b64c14a388f4724923fcc7ad8fdca60b29dc24680df260a4ac498155199a123a9c71f8e37131a35bc74f90f49b9f3d3ca4a5325a1a634247239457216251067c08ef10e5a43ec9b0957f27fe43349b39440a91f3f6c6a254679c8e36a47228da71c1a4d2c858920b1ba639dc72d8f9728cd35166a28e0d216255e487b53119f0a383470f8e471b5237d47228da71bf2368c71b800d113232842239007221648f491f928915fe27440ee93111f2e3e6490c91cf1f7a48142e392a5235e477c9698a1b0be2523a988cca1214a22646fd8df52486464445e8f60a50f4a1c8f24f959c7e38dc1cc94949daf38446fb8df91b46408c6c183330c663b5c7ca8dc1128e3724006905b252a4a5c84c8d530e853e566c18ed70c663844778872d21f6408c7ca863306663844778872d21f64444267907d1b52369c006889920b64a5c91f9099183e257c8598fc7219a3cdc9d791ff219e47f484b83231af53e5685892f11b9255fc7c08205219a3e548cc4d539aa6257c974506b9fa23f248de4ec799f633e46d6cf891d863b42894d0d32276309ca5991289b7b434c7238d0920123fa46b98fe5183e4e5c0cd90230ad2021475388dd2222133c83e93611fea48049608f07290a42ac6de8f990dfa36b476390d31c8e34247539485215640246b98fe5184e3bc43968dfb1bea40dc7ac94b3210e41ac89a904d1af63dfc0a8924b22b2434c7238d091d4e39947f4948521563e2c900834b2222133c83e8ef11b52369c7ba8f151eb63d748a8940f2966121c95e8e1106664d1484b8807091e46dc45280071f36416c94b910b1ba63e4c84c8d4d00f215a47ac8fc7275d3b1e84491ff23fa35eca4388fb1d8d36b66a68f85194242948db4dbda1a6391c6848ea7183e4e5c7f4819b2222133c83e92c1290a42ac4019201201235cc7f28e110ad20214778872d21f637dc6fc8da322a25034a598fad211251fc3198d4d001a4a5494b90b30e86433492ecfc725d13eb60cd9111099e41f49609201183e4e5c81191ff23fa342475388dd2222133c9b08ff5010a15a47838d7b1a96521c763c9892a954d163558fde9aeb434c7238d09201239947f28ea714fa34bc72b92bd0eb653ea9e9d0d31a123a9c6138e4729663cf475454959d3e43d2aa5d2c91b8254da767d111099e41f496092011a123a9c71f8e371d3e43d41cc95292a36425c7d08ece9c8334247538a7d1c6e390488392bca2cf3bc47ac9036a9fb40ec82090fd258d410681d8ef123fe3d64820530196764c02a13cf07284e425a9c7c9891c85344e68992fc9d6f34fc97e4d139a264be2a86d50d219d52ee07594baa71738349c5542f85e250ba84fd13b184e32da755d13b184e34cc79f8ba9244a362497e4f0b9e1603c40508ce1244937263198e0d25dd372e62e8dcb1b923aaa771d0fb2276067c84490cd26f2) (ReplayFast.packedGroup 6 0x18cc8dd8dc1128e4bbc0068f9b252a4a5c3a18d531b063e849ad4d83a6063844319894725de00341998df91bee4a5c3a1900715fe4a5476f8d051de21cb487d93611fea43348ff954b23fa33e467d8d831f424db28bfd0d31c8e34247f48e6d1d3a4c0c8048d731fca0ccc70890ab233231d49cb95411fb64444267907d1de24b6ca3f8f5921123b4478092212afe55242e3917f00f23c046fb8df91f364a5c3a187db2a6145fe417871322fe35ec4af8feb290235ac8ef51ed9c3e47b4952800d0e2639a490389471ec947b64f98e591b52369c6db8db9096a40b4903923f20b61b3444c91eb23da3a44a209438a3db2d9c8f6502d9cd2171c4e8902c9c2f4444267907d1c36385c9bb52eb9b824d847fa8ef1128e2ff47ac90f31e024944ab293bd1af53d9686993031fb6391c68490091ae63f948558c75272e3d944c28db91f1a27cc72c95411bea38fc6fc8e37279e477c8d393c915b64bac949905b253a4a8495291e91ca6385c8a08b3113954bae6829111099e41f49b08ff51de2003498a8f6b1eb64baca3f8f5921123c04ab2954b1d2a35ea7b2c9851b723e344f98e591bea37e470e8545254a49d438983af279e47aa6a9d0d32606391c68490ab1b46354a8ddd0d31d3a391c68490ab1fd246648048d731fca4c0c778872d21f64444267907d2376307c4af8f651c3e38446fa8df71bf23e049a5800d1f3636bc7974f65a19a4ebc93990cea377434c9818e111c8e34248048fe91ae63f94778872d21f648a4866957f2162171c4e88899200e48f457f91baa4e7425c4af8da91b4647fca9b91fd19e633d49f78d7aa4533e049a590b300194c366be930ca2ff4444267907d22fe418c83083af2451488686993031c8e34248048d731fca0ccc910905b0e26434c9b08ff51b8249447238d091e024c0c70890ab233240246b98fe5075e418c939895f2a6149ce1d7900520c64d847fa8dc124a23c0487993031c2249cc2cb917f1af636d47b25273a4e6401493791ff26060ccc7088df71bf21d0c6c18fa126d948869b08ff51b82494478093032222133c83e92211af64184914d097183e1adc91450619e0243cc6d48da327dd488686993031c8e34248558ea72222133c83e8e3f1c6e257c84c86b7212e54a474f90f4aa6335ec8bfd0f31f424ef475f4f658a8a47526c1cdc126c2368c6bd92e91b062ff49de92489cdb434c7238d092156466463a9397201235cc7f28f4d2a823f6c9819111099e41f46fa8df91c220ccc9a38e6d2222133c83e903728fe433c7c094111eca4d2a736d0891cda434c7238d09201235cc7f28df71f024d2c0068f9b1f424d6a736d2db2582504472c89f3243b0ebc377905b24de48747c68e6ca43b1c4c96d92011de23d648ff91fd1a123a9c22c9111099e4d846fb8df9208255fc2e38079243a1d0c7eb87db1bc635ecaa691df19ba3f24a15917f0f72541ca98953719ba48848308ec51db629f471f8e451c6e3a6c79d8f452afe3f3c7988ef10e5a37dc7ea924d1c36404ca85800d209a3e6c7688fa125cd493679d8f411e623bc46fb8f59225a41c470b924d062a3e6c7d092e69d373a6c4338d61290635048008f23072a4d32736cdb92481392e6e08df71b4652d49748d8395b654c46c18e4b2442342473690ab1e9a4444267907d20c23b6c7788dfb1c7e37dc71b8e6f23ce3f6c2858e8328f23a6ca368fcb234a3f2484194711e623d0479d8f591b5641c486f8ef29b5736ac88884cf20fa4d847fa8fef1de236a47ac93cd21e63c04928908927ce55fc6dc931b1eb64ef4ab25083aa6236aca368f4d08b229f48118d371d3e420c5688d6f1da646f45308f412582444a8f3d5311b56298c8658e651b06392c9108d091cda42ac7a690611db615cc88884cf20fa3fbc7788da91b4e38dc73791ad23be3f247e5804923ce54c47e48a632196360c72592211a1239b48558f4d20c23b6c22c8ef11bf636a471f8da71bee38dc737925f24c2402c934926b22c226147eb92df1f7e2f8c9868fb913b63a4cabb8f311ef645f48bf802d1eb233b49d751e7888e0a1c8f38e5d086645ea8f3d2ef28da3a6c87f91e724b237746978fd724664874016929d229a3d6488992df1e024804a088fbf27ce45445df8cdf212e0bf4a924ddd8c260a1c8308edb08b237ec6fa8df91c6e3ef47c68ddd1bbe420490a93211e6240a48f353478666384488884cf20fa37d46fc8ed1275e51fc8678e1f0c664b04a088e5913e60ebc9a3910b24ea3e0c6dc9324a33334c48cc5303a1a6391c68490ab1c7e38dc95e93031cce53ba981d0d31c8e342485592bd26063a9c53e9009256234ec8d98f19260634247538a7d1c7e38dc6b191771936529278cd0011e32382c8968ccb260634247538a7d1c7e38dca998d5f1d3e43d2665cfe51cca432c7f493971e9a3584a36947101be45da78cd0d3236634ec9588e471a1242ac95e93031d4e29f46139111099e41f49b08ef11c7e37dc71b8e9d1e32434c7238d0921564af49818ea714fa402471f8e371cca3f94a998d5f1d3e43d278ccfe91e963d346b0946d233245dc8b88fcb1d3e3f040f7839521ea41b478c8d6f28fe3d6491690891da23c046738ccb1a1e47fc820930528e23d1c79d924920e252d47ad8ef51af64cd442d8bfd272d3bd67bd8e3f1bee38dc4538913295a3bd49ef51b39c7e)))) (q (q (ReplayFast.packedGroup 6 0x350c86790f31e22257c6bd90051da2489c895894b20e24944a8592489e23434c6a190cf20463b548448e471a1242ac8048d891cca3f945a793972606395c7c78fdb26c23fd46fa8df923da41c479d92271da23c449648dc121622744911800d1132401c9528aff25a6532c96a8f8121a6408c7238d09215640246c48e651fca2d3c9cb93031cae3e3c7ed8ea708b237ec6fa8df7208a40749718fd124863ccc73f91451b1d39a64a38ef6a3c333d4679912aa00b3e048028df7001a3e6c7d09032a00b42c4a2889472afd45167e491a69e2339946788d072a6e0da44a39451001a111c803905b24ca2bfc8159306a44f3424753819f1f2a4de28f6d0232606362472b8e651fb63de4822913f2522351a6a1d0d320463b548448e471a1242ac8048d891cca3f945a793972606395c7ed8ea7033e4444267907d26c23fd471f8df71c6e48049608d4321a64444267907d2582391c68490ab1d4e38fc71b95291d3e43d26a1d097183e379c7688f451f2a34c474f8ee521ea546c8a8922322723f349645223a16227449114de7a0463e04929901d20893b5686990891c8e3424855954126064444267907d1d4e4d847fa8e3f1c6e4b6c76a90232582379c7e88d431a0a552c85486b7212e54a474f90f49a87434c7e8954125b64444267907d2582408c7238d0921564c0c753819f26c238fc71b90411a8633948f690970d6e3b448968d311d3e44cc87a826b2ae9379e8698ed52a824b6c9008e471a1242ac8048d891cca3f945a793972606395c7c78fdb2222133c6fa8df91bce370491390d32a824b6c88884cf20fa3b549608e471a1242ac8048d891cca3f945a793972606395c7c78fdb1d4e0d2c9b08df51bf237048208f11286a25347d59145212e307c8aa83af0dde401493a92d30fb63e848e95227a2a22a547ce9341264e4ca437792a5244e45526f3d0d32a824b6c88884cf20fa3bc47ac90f3211247fc8fe8e471a1242ac8048d891cca3f945a793972606395c7ed93611fea36a46d1957f24a20da47369155183e257c84b93ef1af542a66848ea7033e38fc71b8ed1225a34c474f8ee521ea44e47e651eda1a6391c68490ab1d4e38fc71b95291d3e43d2947cda91b464fba939d111099e41f460f92729cdb42248ff91fd1f1e37d46fb8df9075e1bbc8319275267636d47b68d7b25c644ac7684ed5a1a655047788f5921e64b6c900908923fe47f47238d09215640246c48e651fca2d3c9cb93031cae3f6c88884cf1bee27cc2c4921d2a9255fc76a8db71af64db473690d32a823bc47ac954926c2342487992db240247f472390ab201236247328fe5169e4e5c9818e571fb64444267928f21a63f44aa08ef11eb255249b08d0925b6480472390091b1239947f293031cae3f6c8558ea708b244447a891ed0bde234c93890a926763db47ba8de721a6391c68490ab26c23d1c79d95072aa241c26f3cd8f1f920ddc324950720de0f9c8d5528fa2a24d0446991a7052e4ef49244e6da2aa0ebc377905b24e2418c9a0933b0e2645447b691df25c639b47ca8ed09cdb3d446848ea708b244446fd8df71bda37cc374912520de41c43248e6c9dab434c8ff954125b6480490e957f26c234248208d891c8e42ac8048e651fca2d3c9cb8589260627cc7788f591cae3e3c7ed8ea708b244442678dfb1bea37dc6fc9081254a49d486f8713264e0ebc7998f6d1f3a45548a88fd11daa434c9818d891cae3f6c7238d09215640247328fe5169e4e5c4f98df51bf23e3c93a83af22aa162495293271eda0c743899211251e49047538e3f1c6e3eac6f39435277647844578b3122813b568ef91a71bda37cc7e491251daa363a9b6d36115c24ef49244e6d9e76363a8f6d0d31fa255047788f5921e64b6c7238d09215640246c48e651fca2d3c9cb8fdb26063a9c22c9111099e41f46d48da3234e3f246c7912d0d6e4fbc84b521da1a636247238d09215640247328fe5169e4e5c2c4930313e6395c7c78fdb1d4e116488884cf26c237d46fc8db91dee4a9493a8bfd264e0ebc9248f331f3a45547a391511fa2385e1bb8d8e9b13434caa08fdb2606391c68490ab2222133c83e90091bea37e47f48d731e9a31d47f293971b12408c72c89f31c22385c7e8921d21a64c0c6c48e11204639648008e471a1242ac7f48c75272e40246b98fe51fb636a46fa8da71bf247b290ed47f21120ccc90e90fe9c2f408c4f98e591b5237d46d38df922aa0ebc82d926f20ea01e49038f8d1b7249d26c4d0d31c8e34248558fe918ea4e5c8048d731fca3624aa08fdb26064444267907d1d4e4d847788df51bee37e48cc8e171cda3f449b690d31cda3f4498195411c8e34248558fe92332385c63a9397201235cc7f28fdb1bee37e47348ed7066618cc7c18b672a8e00347cd905b252a4a5c97190990e864d1c6a98dc123754db696d947f1eb242247688f0123fe4db472c89f322aa0ebc83192e31ece3e1c93a924919ce36dc6dc8d7b2082526e3dc949aa6db434c7238d091fa24c0c8559111099e41f46fb92c10666360c84b8c1f21320ebc8318fa120ad360e6848ea71c7e38dca949494a2ff37dc7cd8fa120ad39a670f8da91bea369c6fc8e5913e645541d7905b221649d47348db9240d39b68698e471a123fa473690ab233231d49cb90091ae63f947ed93031bee37e4708833322fe) (q (ReplayFast.packedGroup 6 0x133c83e8d23258242248ff91fd21d235ec7788f5921e648046848ea726c236a46fb8da325b233cc8f08d4b1da2454485492491f0e3e849f7909703361adc1ae90f0a5b34c0c72c8ef11eb24224aa093611fea37d46fc90412a963e346dc8cf92422407475f50a999e64ef275fd0f31f424ef48958ebe9a4742248ff91fd21d235ec7788f5921e6342475388dd26c23fd466f8d2321a63a7484491ff23fa43a46bd8ef11eb243cc96d95412606391c68490ab2222133c83e93611fea51e485490d31c8e34249819479211247fc8fe8d7b2a8236248559111099e41f47538df51bf233cc68291e1251e540ca858ed1212e3fa435b8f8f1cae4b62854d0412a9633e4854950b20c2488484b8fe90d6e395c7364d23a72e2d04abe938fa71e552a96cd155075e4b6493a557d99e634d46848ea711ba55f43718d23119d39b61b48e6d22a943a68698ef11eb24b6c84491ff2606391c68490ab2222133c83e90091d4e4d8487490d31de23d6487992db2112391c68490ab1d4e067c88884cf20fa4d847fa8e3f1c6e362c960912d21a64b6c88884cf20fa42246c592c11c8e34248048e651fca4c0c72b8f8f1de23d648ff95411b1242ac753845926c237d46fb8df919e241046da9211203a42a481792491f4240cc82b8f7b1fa21adc838908f212d44b6964954b19e644b48698e471a1240247328fe52606395c90091ff2a8242ac7538b8f2222133c83e93611bee428c7e88d83212e15a4418905720c640741d78ee11a423eac7f582891e0e4e5c92486cb180602ac71a50a3a1a6391c68490ab1d4e4444267907d1c7e38dc8518831212e54a473450a3a1a63ebc67987db1c8e34248048e651fca43cc8ff95411b124c0c8558ea708b24444267907d26c2428c8698cf32606395c90091ff23fa55046c48e471a1242ac75384592222133c784903f1c7645449cb8f9d152a51e4a858feb2676329c8e950a3a4923afc7c3828908ae3fdc86f895f0ad255449cb909720e21f14851512da25a3b446988f951dca3a7c467913921e943a67f48d731e9a46647f28ed121d233c4820921d21a636d47c69303066655046c48e471a1242ac753845926c237d46fb8df91cb2207c93a94b5075e492487f91651e8e4e5c7e89394a43b4b04a42939728f24882874d0d32606391c68490091ae63f9419990ab1e9a47fcaa08d891d4e116488884cf20fa4d847fa8df71bf24b24aa587db00f2540c3a192c1142e428472c881f21d240741439097205e45949248fd11e8e14248de4e699d3e43d2854ced11f2a42a26c5d3031cae3e3caa093611bea37e474e8db7103e410c8408ca724c24094678904109ee508472980c31f42458a812d5411b6e410c653930326c23fd49648fa11bea37e46678de32049540e3bf93fca1d320c435b950321d14ff67a693fc9ffb20c435b90571ffa362a878caeb21e147b667989d3116e233aaa0ce112605385e8fe8d7a9dab47846bd4d89a60638448698e471a1242ac8048d891cca3f945a7939726063a9c88884cf20fa38fc71b8ed5206e433c70b8c1f13e6425c96095291d3e43d270bd0d31c2e550488884cf20fa391c6848ed528fe42ac8048d891cca3f945a793972606395c7ed8ef10e5a43ec753845923da1624734921d21a63f6c6c48e471a1242ac8048e651fca2d3c9cb95412222133c83e8ed528fe39a46d48da71f02350c91f889928a22d9ca47521da19a3d1490e8da91b4e27445b3923f28822264a47521da64a003444c900720b64cec57f91551e66469c7e88fc91b1d47b68698e171a12391c76a9037219e550488884cf20fa51fc8558d892606395c7ed8ef10e5a43ec7538e3f1bee38dc81192c123da413491390cd1bce425ca948e9f21e9385e8698d091c8e3b5481b90cf2402550488884cf20fa51fc85590091b1239947f28b4f272e4c0c72b8fdb26c23fd48ff91fd1c2e34141b48947243a552c8118cf919f63ad47c08edd1bee3e848194eb5aa163ad4a2c92ef1eda264ca6e93269c2f434c8ff8d091c8e3b54aa09111099e41f4a3f90ab201236247328fe5169e4e5c9818e571f1e3f6c6fa8df92afe2744992800d254a3c446a190d31c8e34248559111099e3b5481b90cf240240246c48e651fca2d3c9cb93031cae3f6caa0907d28fe4c9444c934122a23d446fc8df51f1e003495292a120b63b7c75384591de21cb49b08e3f1c6e45548f58eb51fa245042c4902325a647b4893904d07da3cec70b9248aa174444267907d1b52368c60f895f212e4fbc6bd4f1192be27cc6d75325a072455c9924eb5a1a6391c68490ab201236247328fe5169e4e5c9818e571fb63a9c22c93611c7e38dc0068899200e416c950933b15fe455479991a71fa245047e489db1b1e3d1c9244d43a1a636247238d09215640247328fe5169e4e5caa09111099e41f476a947f13a23f6ca2890b300193b568698e471a1242ac8048d891cca3f945a793972606395c7ed8df71bf238dc8448ed51a8627cc2c48e692afe274475a90d31c8e3424855908923fe47f48048d891cca3f945a79397260637d46fc8dc113a254dc8f08d7b1f42333a75aced12a0251440068899200e4a4c94b9299253a4d0457f8e2123be37c46f9816f1ca60b8474e8eb49a87434c76a908923fe47f47238d09215640246c48e651fca2d3c9cb93031fb63f549b08ff52046) (ReplayFast.packedGroup 6 0x3fd4682954b1b8242c48ff8d89171e37ec7d58dd52232484c055924907623df49768ecaa12b434c7238d0920123a9c8558f872002330c9cb94851fd239947f2936d204613dc6fc93031cb237d4aa08f8d1b724a94566835521124d847fa8d052a9642c46c48b8f184e44442678ef7264e3eac7ce8dbf22323f243e28aa7212a4b6c7a093849c7b38f49248127015644663d891191422462a661d0d326da3e346fa93031f0e408c72c95411bf236e492086ef21124d847fa8d052a9633ec67c8dc123fe47f47238d0928f227cc4c290ff286e330c7f58bfd1af64ef4924536da1a64c0c6848e4726da434c7238d0921564224a9b91ff23fa3e1cabf8d0720463a9c6c490012a063fa48128d7b23c23b448048e651fca33d485893031cb22e3c88884cf20fa4d8460188fb21522d04a04924922ea45cc96d87c51302509c900536da72e51e4869908923fe47f47c3957f1a0e408c7238d091d4e42ac6c490012a6e540c7f490251af633d4679936d21a6391c6848ea7215636247c39001211254dca818fe92046162498189f323fe47f4abf8d07204a35ec8f08ed1201239947f290b11cb2550422c8df71a52434c7238d091d4e42ac6c48f8720024224a9b95031fd2408c2c4930313e647fc8fe957f1a0e40946bd91e11da23964aa08df71f364a5c6f991df11a64cec7b68fa125cd34a618a8713264e477c8d38f331eda37b46f98fc91cfa285c694901d2782363a694cef11e823cec6944df39bee37e46f88df305c142c686993031f0e408c72c9001211255046c48e471a1242ac7538df71bf252a485890d31a124c0c72394a91f0e408c80090892a8242ac75393611fea52147f48ed521a6391c68490091d4e42ac7c39001290a3fa47328fe52606408c72c908923fe47f4aa08d8908b22e3c6fa8e451bee37e47c08d511f02387c6fa8df91b7249049dd4d51aafe54dc0ee8e99180635446bd8fd111f62d0481a8d269aa3396470d8e1f1bf237d47238d0929524bc4006905b1aa24a9276aced11daa341477b954b1e363fca76ad1ff23fa391c6fa8e451bee37e4abf95371d323b52858d39713e65174abf953713a242c40ee9503001a401c7f4929715fe162466682e0a8bb387c6fa8df9128e36e44c292a5262a0034a2e4f87a11247fc8fe95412606391c68493611fea3e1c87494a9297634249818e471f0e43a4a54908923fe47f4aa093611fea4a74a9b954b19f233ec7a790d31f0e43a4844929d2a6e251c8ff8d892606391c68490ab20123a9c6978e071cae39647f48d731e9a46647f292331da23f2c7ee8f5f1eb6434c7238d09201235cc7f290cb1e9a36049b092491e8e47f488884cf1fea37d46fc8e37204644ec22c8c2728ae434c7238d09201235cc7f290cb1e9a3d1c88884cf20fa4d847fa8e3f1c6e408c89d8459184e503c1bb903f258251c47e890cf257a3a7c81b8bb9066643d484483991aca26f4768923325860c9460f954b2076426465b83af0dde4b6c8858f8129ed515e8a892012006433c6b49037246642247e5877f2a9640ec65b8f8d25b6251ca2b8dc9001a401c82d8aff1d2a35ec6da92a5239e0ccc4af909920d6469a7a7cf4f001a3c144af8d7b200a44ac7684f4fa1124d847fa929d2a9633ec67c8f8721d254dc4a38d092606391ca5491ff2a8251448ab8ed11d864922a5dd3972976434c68493031c8e52a48ff95411b1242ac7538459201244449b08e3f1c6e3d148cc8f951fd23a7c7d08e6521ea3f947a79115237a49247e48863154e3e0c84d915719423bec9ba9137233655fc1f38f5d258952ee7688f81297637dc7cd8fa126b552ee006945125e2426c6f292492afe4b24a5d8cf919f64ef46bd4f05a0b6251c6e08d092606391ca548e1f2a8237d46fc92a523d6377c782833313264bbc223900724ca2bfc983529d9f0e43a494e8d092606391ca5495411a0a4d847fa908919e24b244e89325001a387c8ff91fd1bea37e44af8f111af64a948f081c522fe3b4294ecd092606391c7c390e92952550468293611fea422467892c913a24c94006929d2532416c7cd92932216111c44c8e1f23fe47f46fa8e451bee37e471b92291f0e43a49b08ff5211233c49648d092606391ca5495411a0a2744992800d1dbe1f6c7d091d2a45335ec8f08ed12452494c9368e5728f640ac9528e211ca64b4c74e94629f0f434c84491ff23fa36249818e471a1242ac7538c2720124d847fa8d331e824bf46898ea91f564d74964954b26a23f946bd82d51cca4e5c7f4895f23323b447c38a0b0fb63fda874d0d3211247fc8fe95412606391c6849111099e41f480493611de238fc96d8f5921e643a46bd8d2325824b649cb947913e65084820957f2a92478476892610f7249247c393c50b123fa46b98fe50666171c03c90ff15be0a1c82d9291240a4584389930ca78b27cc88884cf20fa36a46fb8da3278a4fbc84b5261a11247fc8fe90e91af6348c96d9111099e41f496092d9272e4c0c4f98e591de23d6487992db211255049b08ff51bea37e49309201211247fc8fe9111099e41f46848ea726c23fd46d48df71b4633cc67891e119ba50ac9f793bd25923b449e59096a4c34104aa58f8d1b7233e4908901d1d7d5086869930313e6391c68494791cb255046fa8df91f1a36e44c29421210249d493083af27e54b6698192db2222))) (q (ReplayFast.packedGroup 6 0x37d46fc8f9d0f6a4ca49959275251642e461d8e269ffb3d4475d4e69a1a637e49818e471a123a9c85594851fd2395c6fa95411f1e0034952905b113252a47c39037219e480488884cf1c7e38dc25a81bd267638e47ce8fd122a2546c7344ccfa1a644ec7238d091d4e42aca428fe905aa185c1b68dc521a6391c68490ab1e8236247538c27201239947f28ea920464c0c6fa8df91f42333a6e2d37d1af544ee86993031c8e342475390ab290a3fa472b8f8f1f0e40dc86792012a823624778872d21f6309c88884cf20fa4d846fa8df71bf244ec7e480ab0f8a2a9c84b91511f3a37143da90772492492c8ff8ffd21a64d8492491ff2606066c72b8f872a8236247238d0921563bc439690fb1d4e309c88884cf20fa4144a3f94a91dee540496591e121993ff66bd8db71ffa4a948669327293e52a4a3f4dc5a1a6391c6848ea7215652147f49111099e3e1c81b90cf240244ec55391511f3a02ac8048e651fca3e3caa09303184e41f46fd8df520463404a3f94a91b8a434c68493031c8e3e1c88884cf20fa402475390ab290a3fa47328fe5184e408c680947f295240dc867920122762a9c8a88f9d0f8a425c0558e571f1e55049b08df51bf215a49e190d31bee4c0c6848e471f0e4444267907d20123a9c85594851fd239947f28c2720463404a3f94a91cae40dc867913b0f8a425c2b48de724022a9c8a880ab1de21cb487d819f26c2370468394fd02ee3ae2a7ed4fd2492405c67a8d2723fe3c9c78790cd119e34c47ca8ee4a7874f0c6848e4729523e7472b8f8f1bf637d47ae8f831eee41129e1d3ff013a36d49e14dc59c863d747c18dc522ad41467a08d3d25f941de869835d0f6a3e747238d09201239947f28f8f1f0e36249818ea7184e4444267907d1de21cb46fd8df520ee3d74a54905128fe3cc47be92ff0d864132721cd091d4e23749b0924b1af6337c5a08d351c8645bc7758cd72af944ee8698e471a12402475390ab290a3fa47328fe52606395c7c78f87206e433c90095411b122e3c6139111099e41f49b08df51bee37e488c913b1e8a40ec963949d21a6391c68490ab22ea3d1c7538b8f1b124024a428fe91cca3f9488c913b26c23d1481d92c720e63e1c9818c272222133c83e8e5521a634247538b8f1b12391c80490ab290a3fa47328fe522763d14a9b93031cae3e1c81b90cf1de21cb487d84592222133c83e94a91b063f0412085212306425c6cb950121763e548664e55a8fe4bf469e8e551af545d6869913b1a123a9c72390ab1b124024a428fe91cca3f947a290732a6e2e3c88c93031cae3e3c7c39037219e4804aa09111099e41f46fa8df92a7253f48ba90d31b124c0c7238d0921563a9c6138ef10e5a37d46fc8f4125fa501c69e8d7b1416333a8bad47f2952455c0068899254a36dc25a8d7b26762d047ce8cbf22e952768118d0128fe52a40ee92ef001a4a5c9528daf0fb61d0c3c48f070d9652726c1d0d31a124c0c72394a920123a9c85594851fd239947f28f87206e433c9008d8908b22e3c88884cf20fa45d48c585d91b2e454485d8fd11b0636cc84b54fda1a6391c68490091cca3f948558ea7184e408c6808f872222133c83e947f2606395c7c79037219e55049b08df51bee37e4a9c94fd1f0600346508f9b254a3bec6d7902f21a6391c6848ef10e5a43ec9b08ff52a96433476790ab21124444267907d2582408c8048dfb1bea3e3c7328f971fca459c8698e471a123bc439690fb26c23fd4aa590cd1d9e42ac7cb902305ca0eeca4b90d31c8e34247538ef10e5a43ec9b08ff52a96433476790ab07760b947cb8f8f2222133c83e92c1240237ec6fa8e3f1c6e490c7ae91512aba437c10d91911fa2546ca4a555da1a636a46848da71f1e37d47238ea71de21cb487d93611fea552c8668ecf21563e5c6fd92431eb648fc1dd82e5201239947f290892046309c410955d2aa2001c826910b070e2d747d094fd226e3b9c7d393a2aabb434c8118ef10e5a391c68490fb1bf636a46fa8da7219a3b3c85583bb1f2e490c8c88f5b1fa248fcaa88ee2a92f14e433f91911fa23b8caa892c7292e40ea8b3d39727a6459c6ba94a328b22264885952d24853d1622c8b8f1806349c8c18f2d1e4e365c8be513ba1a634247538b8f1b12391c80490ab290a3fa47328fe522324c0c72b8f8f1f0e40dc86792012a82309c88884cf20fa4d847fa8ef10e5a37d46fc8d051b82552c96391fd2276434c6e08e471a1240247328fe51f0e40dc86792011b124c0c8558ef10e5a43ec7538459184e4444267907d1f523d1c7a290d31c8e34248558f472606395c7c78f872a8236247538c272222133c83e8ef10e5a37d46fb8df91b723bdcaae924129523dac453947f2806501a7a2d0231a0251fc660904d244e2fdc866917d1f023d448869150a27749247ad955d20463404a3f94a91f06455c886800d22a24a947a88db51af643ec7069089227611645c785d9154e2d3c5a091851b2e45f485d8f3b1e8a3f44826942f21993e1e86995411b124c0c7238d0921563a9c5c7900926c23fd46fa8df9211247fc7c39001204639649b68d052a96330c9cb94851fd2399427b8fe51c7a434c7238d091d4e42ac7c3900119864e5ca428fe9212a39e48048e651fca4db47c68df52606408c72c95411bf236e4920862501024a941e5908926c2) (q (ReplayFast.packedGroup 6 0x5504a4587130bde442c992945f1c0e36e47829022a917434c7c39111099e41f47238d09284251fc9818ccf272e51e481b90cf240255046c490091d4e36a46d3948b21a644446848e471f0e40dc8679201199e4e5c9819479234e477c2ce906f1f92133c83e942128fe55046c490ab1d4e11646b987f91fd242ec72b8fd122aa0ebca4686eea9173f94732902d279e4f247f492ef001a226482d923f23d65044703940f291550868698e471a124c0c667939728f255048558ea7184e4024a108fe51ae634047f490230b1227cc6e490d3199e4e5c9818e471a1242ac7538c27201250847f28d01204627cc6b98fe90b12395c80094791f0e40dc86792012a8244442678e3f1c6e4d0499d91511e664664389905b22aa3f44a8d9494a333434c66793972606391c68490ab1d4e309c80494211fca340481189f31ae63fa42c48f4128f23e1c81b90cf2402362422c9111234e477c7e4859d22fa1fe48374dc98cb2234c3778df3286e4c1a6f9c62511a637cc8ef54219a123e1c6c48ef10e5a3a9c613942121a6391c6848e651fd242ac7a09303199e4e5c7c39037219e4804aa08d891de21cb487d8ea7184e4444267907d26c23fd46fb8df91b92408c9608333109634cc8cc950327fa503c6898fcb22a2552c8668f7b20da434c7bd8e471a1242ac7328fe91e9a4c0c667939728f255046c48ea708b237dc2e3920508ae135c971906b235d41b6963903b1ebe41b4703933526364c54040862511a6393c8bf8743038a392a836d0d3260637241998e471a1239947f48f87206e433c88884cf20fa4b046b490231d4e309c8558d891a6641b40f78ccf272e51e48fd830f08f6007a8fdd1fb1012199c19651fba3f6058c2dd8aed080147ee8fd91f923ee47d4967896103394b3e8cc8ef10e5a43eca8193611fea3d04689954b219a3dec9be80d3169a0564900940f22a24ff47e592fd1e9255046fd8df71bf23e346e08f5f259e556c6738db5245a35ec7958f1d0e6e4b34233800f029a0802966ceeb259a4afc5918baea57f4afc95b8fa11b61556e7c68df51bf2556aa10d04d27a2434c88884cf1a12391c7c39037219e48046c48e651fd23a9c800940f22a2408c6679397260636a46d390ff209e0ebc37780792aa6374a6e4cccf272e37248698e471a1239947f490ab1e823624778872d21f63a9c6138d33233241b497e8d131f6650847be8f7b219a4d42a10d0d3199e4e5c98189f31cb2391c6848e651fd251e47c39037219e4804aa08d8921563a9c88884cf1bf637dc6d1942127fa503c7e591511d624f3c8ef91a723d6171c14b9234a8433e1c81b90cf2a824c0c88884cf20fa36a46d3941128420ebc14392051ba53726425904faa824c0c87f908d20e93ac6aa093031bf637dc38985ef20b649c48f58e891de5333e8698d091c8e3e1c81b90cf1b124c0c8558ef10e5a43ec7538c272222133c83e900926c23fd46fb8ccf20024b0475890d3260634247238f87206e433c88884cf20fa333c9608e59200255048558ef10e5a43eca548f6b209e434caa08ccf1a12391c7c39037219e4444267907d25824c0c72c94a91ed636248558ea708b236a46d38df71bf218cc1998dc9001a2264223905b252e48fc86091e50e86066c7e88df1212e45843e28fd72175413e945945125de0774827957f244e4332758d47f1e823aa49e88eb1226a4f846998fe5209a552c9be8eeb25fa39947be86171fd235ec8cc881f1b6e5332945d0d31c8e34248048fe5260652a47c39037219e48046c490ab1d4e44442678ef10e5a0034650905b286e3c1c4c0818b1a8e53b48264d47a52244fc7bc8d469ed7387c7238df51c8a37e477b8db9254a00346e49216999f434c6848e471f0e40dc86792012a824c0c8559111099e41f475394851fd2395c667947f29523dac8698d092606391c7c39111099e41f4667947f2952402475390ab290a3fa47328fe52a82362422c8ef10e5a4a2c8698f871b12391c68490ab1d4e1164778872d1e623de485c528ba072328489f92911a8e413479d928a9ed745447ce8f6b013a44ec9948db528bd44ee869913b21a634249818e471f0e4444267907d199e51fca5490091d4e42aca428fe91cca3f9472b8f8f1f9e40dc86792012a82362422c8ef10e5a37ec6fa8df91f06455c0068ca122164a9489f92911cd236bca968d47221a3ddc82691511e663cec5fb8ebaa27734249818e471f0e4444267907d199e51fca54913b20123a9c85594851fd239947f28e57206e433c90095411b123bc439690fb08b24d847fa8dc11dee408c660904d1e76489c5fb8ffd22a23e74886809d1f024c9c86693991e6d3dae8698f6b20463e1c88884cf20fa391c6848ccf28fe44ec8558ef10e5a43ec9b094651f023e0c7bc904d244e43348ff953701424922a32d0d32a82391c6848ea7215652147f493031cae3e1c88884cf20fa333ca3f94a91ed6519481190091cca3f9481b90cf24023624778872d1b52369c6fb8df92072003444c8ca1252e48fc89f92910fb607746a38743209a3f4c3c48bf7070e513c8b554659f1e36a46d3927f001a51948574f6ba1a634249818e471f0e4444267907d199e51fca5490091d4e42aca428fe91cca3f9472b9037219e4804aa08d8908b23bc43968e6920723dac9958f311ef2454485cd04d25172fdc7fe532b9f1e) (ReplayFast.packedGroup 6 0x391490b8da91b4e37d47c78dfb1f2e484c6ea92071bca3d048048fe51e2a5214a9b91ff23fa505496d92011bc63eac0a98ea72222133c83e8e3f1bee37e49cb8d272582396c8e08d091d4e444426782891eba35ec6a59150a38347049688e0f1b6e1ed48219327194e189435294010e86414c42b8fa122c550568698fab1a123a9c6138e47222e4e5c69394b3282a400288bcfab1a123a9c6138ae10ba6456c6bd8d3d228552168698e471a1240247f28fab2222133c83e8ef10e5a4224826948521a642246d48da71a1237549038e471c8a485c8048fe51f563624778872d21f63a9c6139111099e41f44e88ae128fe4b448ad9143295e22f469f90cd222e4af2a42d39728fe3cd4a544f418e8a383497854a9a1a634247538c271c8e52cc36192fe999f0c546c48e471bf636a46fa8e451b4e3dfc7c392171f1e3e5c9098dd5240e378473e4f879b12212c9d44d89a1a63bc43968d091c8e3a9c6139111099e41f48048dfb1c7e37dc8558d891f0e333c7d594a928fe3d0497e92ff1a663ecc8119485272e4144a03904f21a6391c6849303290a4e5ca3c95411f0e4444267907d295251fc8558f41199e3eac7538c271b124bf469990231cb227cc82d9155200240dc8678ef10e5a38fc71b94070d6e425ca948e9f21e9413e827831510ba3f94361904d1ef6388a828d0d3290a4e5c6848ea7184e391c8558d89199e3eac7c39111099e41f4a54947f20a247fc7f58e16a90b434c9818f872222133c83e8e471a1252a4a3f90ab1e82333c7d58ea7184e362497e8d332046396480092ff1f664144aa08df51bee37e4a428fe91f1e36647e79297254a36dc87b8de305c13f3e8698d991f0e3bc43968e471a1236248559111099e41f4a54947f1e82333c7d58ea7184e4bfc80492fd1a664004a428fe91cca3f94361904d0b4e3f3c8118fb31bf636a46d38df702a60c5490390e11bc247048928f7b280e40926ccd0d31c8e342475390ab1f0e4444267907d295251fc7a08ccf1f56309c6c492fd1a664004a428fe9206e433c900845925fe40247328fe51b323ff48a88f9d1de21cb4361904d0b4e3e3c98190231cb255049b08ff51bf637d46fc8d051baa375caa592a5280e3dec90954a9a1a6333c7d58d091c8e3e1c81b90cf2a82362498190ab1d4e116488884cf20fa4024778872d1bea37e470f94a92af2408c96091bb272e52147f48e651cae3f947c08dd71bb203ac3ff92a524224c9c7218d471e663d1c055904d17ee45f27c0d0d31c8e34248048ea721563e1c81b90cf2222133c83e9579258246ec9cb94851fd239947f28ccf1f5636245c793611f020c7c0bb93ff01563d1488c8ff09f03434c7238d0920123a9c8558f87206e433c88884cf20fa55e496091bb272e52147f48e651fca4c0c72b90232952387c6678fab2a823624778872d21f636a46d3927f001a481c6f286f125e2390c7c08f79015641347a29227267d46ee6848e471f0e40dc8679111099e41f4abc92c120464c0ca548e1f199e55046d48da713a2251c10291bb240e395c93f5579999e55e486994211a124c0c72394a9199e3eac6c490ab1d4e2e3c8049361290a3fa47328fe51b8a360c8698e471a123a9c85594851fd24c0c72c8ccf1f563e1c81b90cf2402550488884cf20fa4d847e480ab0f8a2a9c84b915120ee4cac9658f151a4d360e7a291191b0640ec0bb92c69b07434c6e28e471a12402475390ab284252147f48e651fca333c7d58d891b063d145a090731af555e69cb89d1128e08145b3957921ed37168698e471a12402475390ab284252147f48e651fca4c0c72c94a9199e3eac7c39037219e4804aa08d89171e44442678d051baa03ac9959151154e360c88c8b411b89508686993031cb2342472394a91c3e333c7d58f87206e433c90095411b1242ac7538b8f2222133c83e90091bea38fc6fb8df91c6e50849cb90a91bae37649209275114e244c3778891063a50dc7838e530dda3f040cd90971f421f149ad918b228226049fe91e4a153434c8008d092606391ca548ccf1f0e55048558ef10e5a43ec9b08da91b4e42a48699421272e40049818e591a12391ca548e1f199e3e1c81b90cf240255046c490ab20123a9c88884cf1de21cb46fa8df71bf2416c94b92a5286e339c6db8f072a9e37946f187431fa60ccc7f2898129da4134945948aaa9f342475388dd26c243dc69a89c126ce553a854c00d240e37940bb86f125e23e047bc904d244e43348ff953723fa492467a90a91af54ff61998fe4a9173de49c55421999e27444a3820516ce55e487b4ccfa1a634247238f87206e433caa093032222133c83e8df51c8a37e4667939728f25084a3f8e1f29164ff4992800d1132416c7a88e590b12490492284b528213d468698e471a124c0c667939728f255047c39111099e41f4a10947f27fa4c94006905b1942226470f9037219e48046c490ab1d4e11648048ef10e5a37d46fc9023258246ec7328e5726823f946a3924122a241347888f511e762fdc9da8e38a7fb434ca458fcb199e4e5c6848e471f0e40dc8678d8921564444267907d1d4e0da44c28fe927fa4b02a45d0d31f0e4444267907d1c8e34249818ccf272e40dc86790ab1d4e38fc71b948b13e6307c96090972a523a7c87a548ba1a63e1c88884cf20fa391c684942128fe4c0c667939728f2))))) (q (q (q (ReplayFast.packedGroup 6 0x481c6678ea710420ae488884cf20fa4d847fa8ef11bee49bc84491ff259247f4924909f25b63d646eb93611fea49bc84492c923fe492467d8cf923fa36a46d392071f1a333c6c48e471bf637d47228df72822212c90b8f970b2e484c6ed8fa11e364ef476890c91af5375e8388f391bae19c49eb91891af63e8478d80131b6a3b4484b810920294d1e78d92c8a5d70c547c35313a1a636247238d091c8a504442592171f2e51f445287691b46014c9898a1b1c99504618a87691b1237ec6fb8da3282149be18a87691b124444267907d1de21cb46fd8df71b4651fc86a8d33209a50448698da91b4e34249038d891c8e51f47538c27201239147d992fb10963f9490b8a351f2e0da46ec92bca8233bcc892838b2625376672b93269ecf434c6c48d091d4e309c72390091de21cb486a8d332966413497d8fb302864ea47f24de19b123dfc6fd8df71bca37848924f41a72e33d4abe4ccfa1a63eac0068d0926c23fd47238ccf1e8239947f48d4d1ece4e5c6ec92bd282249bc75b908923fe3faca0591fd249235ec682954b19f233ec9de526f801a3d046a68ccf1f564444267907d1de21cb4800926f25d64222937d0012822376495e8f67272e00347a08d4d199e3eac9b08ef123fe3fac8fe8d7b24de434c8ff91fd1c8e34247328fe91b123a9c61393611fea092c76393f722b63924964526f9eb243cc9248dd71b8255249de4eb79a123a9c6139111099e41f4778872d209a51fc79a824b1d6d4bae82690d528fd375e87993611fea49449de54119ece4e5c7a08d891b52369c7248bfd240d37667b39397001a3d046a68ccf1f564444267907d1bb250447a08f67272e432c7d593611fea37d46fc91ff1fd6502c7c68d051bae2ff4aa5924925d6408c72c8ceea8234004a0890d320023eac6ec91ff23fa3fac6bd8333219636246848e4728fa3bc4831926f1f264d1c8ff91fd1af634d46848ea7184e4d847fa8ef10e5a43548268ed11e7a3c4c97b92c91f663f1a9a3cf59268e43cc8958cf3290950461d79411219e4b6c86a90709bb3432c6c48ef10e5a342487d8ea7184e4444267907d21124134a3f8f3521aa408c87f83af20c649bc7c99075219a3ecc69c92f6a5d734247538c27196e4baaa05d0d323fe391c6848e651fd2362475393611b52369c90395371c92502c9244f67a1a600347a08d4d1c8e34247328fe9199e3eac6c49111099e41f46d48da71ece3764705949f211247fc88b92db2402501c7ed84871b0e4af41998f93049a418c1d791e52132381472c8dbd2582425caaf91fd1b123424753834b0ae6444426793611bf637d46ea92131f3245448a3934519be3c3473d555fa40e37946f1955ea80f434c6848ccf1c8e00347a08d4d1de23eaca4f9089222e3d6487992db240237647058f671cca3fa46c49111099e41f47538dfb1bea37e4a0392c12766434c8ff91fd1c8e34247328fe91f5636247539111099e41f49b08ff519e633c407892c91bca378caaf92bd289a3cb49128dbb19c235ec4678289206249240bd9096a76754dc7c68dd51bae484c7998f9922a2275ca0693a71a5e4ecc95e555f9c1636246fb8df90666557c7c95117a1a647fc8fe8e471a1239947f48fab1d4e309c9b08ff529663b1c7948f2722b6532480093e12592552c1448dbb1af5527e8698e471a1239947f48ea7184e4444267907d1de21cb4826947f1e6a4354a5990011d8e4bfca64825b1e5a349c9be4dd9a1a600347a08d4d1f563bc43968d091c8e43ec7538c272222133c83e8dd923fe4224866947f2966527a6eccccf1e8200346a68fab2222133c83e8ef123fa37648698e471a123bc439694b31d8e3cd479e91169bb351fc7ac90891da243cc8fe93611fea52146798cf11bb244ac9649249051235eaa42d1fd26c23fd4a9b954b19f23c6c8958e7ba4920ec46bd54079f5636246848ea72222133c6fd8df51ad2503c401915124663e647968d272a6e3e346ea92129a9b434c6c48d091c8e528c6a64ec7a1a636246848ea7184e391c97e92ff1a5a34fc69e8d331f664af46bd902328020ccc72c881f20ea423684691ea9ecf434c7238d091f5636247538c271de21cb46fa8df91ece3cc47c48ec72966501c97e92ff23fe34b469f8d3d1a663ecc8fe92bd1af6408c72c90751b6e39ea763cd891f123e2c7c29111099e41f49b08ff51de251fc7ac90891da243cc8ff92491bb23c6caa54dd999e63b0a7a0d0d3199e3eac6c49111099e41f47238d0920124d847788e451fca485c7a08f311f0a3e2c7c48dd9272e52a4a3f8f5921123b4487991ff24923b1c6798ec29d8f434c6c48f411f0a391c6848fab199e40247f28f311f12391490b8f8b1bb24e5ca548d891f163e1488884cf20fa4d847fa8ef128fe3d6484495651d8e552aa54cd091d4e309c778872d295e52a488bd04d1da137667d58dd91de21cb468490fb1d4e309c8fe8f0123fe3d64a5790cc9bb336247cb8d091d4e309c6d48da705ca37646e09111099e41f49b08ef1222e51fc7ac8ed121e6552476195069bb3481c6ec8545264e35ec72b92bd1a82450c9754f41a1a636247238d091c8a485c7cb8f8f20123f94667800d26c23bc46fd8da91bea369c9098f151baa481c6f28f41290a47fca9b91fd19e633d4a0a8f5923822b842e99507277a35ea8e0d0d31a12333c7238d89001a) (q (ReplayFast.packedGroup 6 0x4bac81b90f31b5a3622975d21325a222f454a8e4d235e1ba46f68e7d22053926869910f1a9e341c6e08d891a12391c66783150ed24444267907d26c23bc46d48e451b463fa490b85c71c924bac7e488bd0bb6286c6819201212e45447c3807925e648343ed90411eb2456c9658d091d4e0ae4778872d1e1a43146798cf517523aac8638ce119ba3fb2862d53720e642246bd90c520994b2e775924b2ac141069b090f31e025524a8393bd1af5340e8678d0325b54bae8698d89199e3424723947d1a9e391490b8e490b8e3fa48878dc1114a1c4c3b48ea714fa4444267907d26c23bc46d192eb2a9a46b403c904121a61c4c6c48d091c8e51f46678d4f1c8a485c2e3954d235a4bac724910f1a0e370418a8ea7184e4444267907d1de21cb468190cf25824b2c844904d21aa4f4465d92bd12be307c84b927317521cdc07790731b9549ce9b090171dd6492c67a950aa59736247248d071b824b2a820d47f25b63d64820908924024b04780950724e6502c6b487b9257a35ec9f887db1fa248348568abd25e55586ab08d7aa18b1cdc86a4d039a1240dc8448ea7184e4d447c38d02a21f434c6a78d071b8236246848e4728fa333c3898e452002408c6778fe9242e171caa68fc9077622f42ed910f219e4b6c81b908925974d44a05510f9a123a9c1a59111099e41f49b09201212e45445bf8fdf1eaa443c78692ca99df3e5c72d8589264d353e8698d891a12391ca3e8ccf1b52369c9038d4f204636e44c293151eea33bc72d932699df434c6d48da71a12481c6a79001204633bc86290d32222133c6dc8ccf130a4c547af920122a23c546c48d091c8e51f43898ea7069641f46ec89f3268e3fa2862d2bd2222133c6dc8ccf130a4c547af920122a23d6c78a8d891c8e51f43898ea7069641f49b08ff51de23fa4a078cbb28fe3d648448f012aca4b2474a8d7b07a64d1a677d0d31b52369c68492071a9e408c6dc8ccf130a4c547ad8f8d1b12391ca3e93611fea37d47228df9219e4b6cab390371e7e42249648d13257a376472c8e1119de485a9a3d1a71f92176c7ef90969a2734247538c271a7e32ec6894d4fa1a636a46d38d09240e3624723947d1d4e309c7228d4f1efe4d1ca08884b242e376495e8d371f6643148698d891a9e3dfc6d48da71a12481c9a394111f66391c804884b1fca51f472292171bb24af42648d371bee0c546fd9313237e0e2c7eb8d051d4e309c888936120de49bc65d92f928de3cfc775526fa1a644446a78d891bee0c546fd8f7f1b52369c6849207268e4c4c8df838b20de133c6d091511c8e51f472294111096485c6ec92bd1f2e0da49938d2f1fae49bc75387a120fa4d847fa8ef128fe4b6c7ac90891e024e4c9648d111a2a492434f8d7b146247bc75685db212e03bc3058fcc9d5b434c6c48d091c8e51f466788a50e263a9c53e9111099e46448d38fd127e1431690092db2ace32ec79f92f8a68f36247bf8f8d1c8e37ec6fa8e451eb64bac9098f97242d353e9378da91b4e481c6828ccf114a4444267907d26c23fd47788d4f21a636246848e4728fa3bc439690fb1d4e208488884cf20fa4d847fa8f8b1f124d1c86292c91dd6422477190cd206e41343028fd108de18e486784971d594d1e6c48f891f164444267907d26c23fd4778947f1eb2422476893472ac9353e6a78da91b4e34249038ccf144236247538c271de21cb469993590b1a4dd486993590b1a34247538c27196e34cc6d48da7240e3624723947d199e3bc43968e451bb2485c94090e721a64d642c68d091d4e309c65b8da91b4e481c6c48e4728fa333c452871314421da46d192811af6257c668824d218a0eec7ad91ab237246b2668d0d31b123424723947d0666257c66788a519a2426486283bb1d15439e6bd93d11a2636d44af904d22b63cf492a5375a57a32ec9e88d13209a456c79e908907763b448ff937523fa282c6bd4d4fa8fe4b6c7ac90892592353c780869f246235ec6da9111099e41f46fb8fa1202a042484b80ef02f63f326a7d565199e28846c483bb1f424dd26d0cf8d1b1237ec6fa8da0a4633c6c7684dd99f2e0da46ec52819b52369c9038d89199e288492583bb1f424dd29accda91b4e481c9b08ff52592434c6849089206e433c9008ea7184e3bc4396904d27a2125c682937d199e2294510876914fa4444267907d1aee37dc6d18fa126b21cdc3028d7b1b6a375c80a92810212257c9609097257a358c1258a3527e248c40b08d4ea6b34d648734cbba1a6391c6849009049628d49b94cd1a1a638546da8f8d1b123424723947d199e37d46fb8df925c6229c831924119a23bdc72c8fe904964af2668d0d3075e36246848e4728fa39146688e5712be32ec90b4cd1a1a6391c68490091c6e4af498e8a35248d375e8698d091c8e422481b90cf1de21cb48268d8928fa43ec75388212222133c83e8ee3219a3f4423786391d5b425c75685db1bad43168698d891a12391ca3e8ef10e5a43ec7538c27104244449b08cb7156e344492491ff21123b8c866904d1fa211bc31c90c51d5a375e7eb90aca4df362488884cf20fa4d847fa8ef124de3cc47c58f7f1f12375c6848ea7184e4d847fa8ef10e5a435469992f7209a2adc6684dd7a8fe3d648448ed1268e5592937cda91b4e481c6c48ccf144249bc1dd8fa126e949be6d48da71a12) (ReplayFast.packedGroup 6 0x333c6fb8fa1277a35ec6da85972191368689a92db293e42248ff91fd1b424d847fa8f0b15ca52a2785cf1b2a9536866d08ed11a9e4e5c7858f09014233d46798d091d4e0ae4a91813519c2431c4674f0b9a123a9ca188e0b19ea33cc4528d892222133c83e8e471c8a37dc90092c122a23e647858fc9176e425c55694ad236e229c90b90431b6e4ef46bd4f0ba1a634247538e0b1e12028467a8cf30572391c6fb90c71f424ef446790331af63c2c4538db720863fa26d0cec71a9e4e5c18a8d891a123a9c15c9111099e4d847fa8ef11bf637dca9b954b1b42049c84f92db1eb248048a881351e1a46247d3867114d246fc8385539a1a634247238ccf001a36247c294a328b144d68698ec71a9e4e5c6848ea7184e391ca599134a37f41bc1c591bea93f42246c48f891da22b94a5493611fea3c6caa554a999e633d4693cc01119d3b1e6a793971b12342475393611fea40047638f311f0a3e2c7bf8f891a4e434c6848e472222133c83e900926c251fc67b94a9293e3f92693d0891da247fc92494311e36552a763d0d32046353c9cb8d891a123a9c6139111099e41f4723900926c237ec6fa8ec71f1e39947cb8e5b24263f946938d0509ee3d6c9938fdb2946500495e9539211251fc69f8e3103760db47755539a1a640046a793971c8e34246c48ec71f2e408c72d8d2709ee4c9ca0092bd0eb6528c7ed8df51bf63e3c9098f5b1a0a0d54a9c8dbf201239947f28acd1d4e2e3c6139111099e4d847fa91ff2a9649243d88127265e4464a8293f925b5349e86995391bea37ec6c48ec71f2e3e3c9098f151c8e34248048e651fca408c72d90011a9e4e5c6678ea71b5238fc6d38df71bf2481c9688d2721a636a46d38d09240e408c6a79397199e003418a8ef10e5a391c87d8ea7184e37dc844903721fa55447ac904d29661b0c79a92ff25f20b5430b8d3920e635ec8668db70fb6539a693d1ff2a6e47f469388fb1af636dc70787db2102410c8509267194e141c8ea881f20c954e68698e471a1240247638e651fca37d46fd8d891f2e3e3c90990231cb640046a793971d4e309c88884cf20fa36843da8f5d264e41fc7ed94a3280247fc95e908928fe34fc71881bb05aa54e2763d0232002353c9cb8ccf159a0d540068315144236247238da91c8a369c90b8ec721a6391c6848e45242e3fa48009111099e3924704950d2111382686990011c8e342472292171fd239240068d4d062a3e1c6a793971d4e309c88884cf26c23fd48ff93452a6e552c70490231a9e4e5c80091ff268a54dc6dc8f8d26c23fd4aa591fd1006333c6c48d091d4e44442678dfb1bea37e41b6812713124b6c9248d7b24023d6c7079151262a484c7aa8739270234941ec89f7274e0ebc8aa92bc9c1338248a89201219e4b6c83894b304b63cd497f4ec79d8e3e646d092071a0e46ac83f91ff21123e1c6a693689d8f434c8008d4f272e391c6848fe91006391490b9023001a0c547539111099e36a46d38f871a9a3b1c90091511eaa503c7d68e09274e3f6c84492072a6e4af403c94351a1639641998e1120ea29147ef908ca0ff34247539361207650c492451ab9eba46ac1f3907f236a181c8d84ec7a1a6391c68493611fea433c96d8f01206e41c4a5990891e6a3b1c16a836d2a95543681b8fad2a1938268118db91b823e3480088031a123a9c6fa8df71bf2368c7aa940f274e3f6c95e8e5906663844704924105561894377850723d650dc40f92e8a68b36246848ea706964444267907d26c250c49248807286a0b5468592db2402425c9a29150a86b33944018d091d4e44442679435244a4544796920129924b6a724c00d1a9a0c547c38d4f272e36246848ea726c236a46d381851b42481c6839369211247fc7245369a222133c83e9361293e4da4a3f4e49a49254dca18c0a128613eb66a793971006333c0069111099e41f46848ea71eaa503ca6493a71fb651fc95e8e1b20713f7e4018d091d4e0d2c88884cf20fa3d547ef93a7212e3eb495e4d4fa1a6333c0068d891a12391ca3e8d4f1f0a51626a7d0d31b123424723947d199e229442e8315144238fc6a78e491cca3e5c9758f8b2aa20eec726910307ce3e8489b52eba1a636246848e4728fa39247cb8e651f1e353c6e08ccf114a2174389831526c237ec6fa8e3f25d6434c7238d09201239247328fe51b123e5c7c7910f1a9e341c6e0947d114a3a9c6138ef11bf637d47ac8d33028633bc79f94db1d524d4465d92bd1cae4c9c54a92d124263dfc7c486051bad33be8678d891c923e5c7c78d4f1a0e3704778872d21f64444267907d26c237ec6d48df51b46405c7759249249633d48ff8cef117a176c968909724263e24ab490cc99df434c92588a5221e36247248f971c8e34248048e651fca433c7788f5928fa33bc88884cf20fa4b0480b8d4f1a0e4d84775924923fe36b48698cf5028634cc6c48d091c8e51f4778872d21f63a9c6139111099e41f427d928f286a4bdca57909726be3cc48668aad232136b66bd8f8f1b82333c42e87131d4e309c3968dfb1bea38fc6d68a9525a2484c7988f7f1f123aa47718cbb1fa24af4856895f22061ba48d64dada1a636246848e4728fa39246779111099e41f486792c124023bc47ac8f97221e333c3898ea714fa4c9c8d791a71cae2f5495e8f0719765062975d5492a0e))) (q (ReplayFast.packedGroup 6 0x22642238ca1227e44948528efb200e383470f8ccf252e3e6c6d48df51c8a369c6fc8ef321a6391c6c48d0929463e14a2c8ca1227e383466792971f363a9c53e90091de21cb46fb8df91ac6384c6a090d31c263f547238d891a12528c7c29459194244fc88588991c1a333c95192971d4e29f471f8df71bf2512c8698e131faa34247239089206e433c9008e0d1b123e1470f8ccf1f364444267907d1de21cb46fd8df51c8a37dc6fc8e371d3a4b5c8698e9d1c26358c7ea8d091c8e422481b90cf1c1a36247c28e1f199e3e6c7538a7d2222133c83e90091de21cb46fb8e371b82554493f8ee3239e52b473290971fca247c88352d7a3023d6c9218f971f323fa4922931d22a23e1c952854b1dc6339c96b94ad212d512e81193b7230207749b2890505c24e5c7e987550eb641248298487289535066bd81e71a8245dc83d8fd31b223f947c38633120a386c7714ef3a57a3e4ca0f9023276e396490592a503ba12d483a94912489507e8698ef10e5a342472390fb219a422481b90cf1b12528c7c29111099e41f47718fd11f4211bca0f9096a24b36247c28e1f1bf636a46fa8e3f1c8a369c6fb82f12aa23e1c8928ef3247e013c72f8f5b2485386e7d0935a9a974e5ca7dc75b29f5384e6678f9b1b123bc439690fb1bee3f447ff90cd1c264f627ffce3f1c6e16e4a4a54fba1a6358c6848ea714fa391c8048e3f1c6e53ec7f28e651fd2200c9d38f53292948ee8698e471b123424a518f851d4e44442678899194248ec7ff8efb26ca352c9cb5365a00e2bfc44c8d891c8e39149b253b7a1a636e47ad8d891f0a387c6848ea71c8e37ec6fa8899276e556492193351fd2386c7998fcb130a4af49d39396a6cb0eecaa685c726c944d667c8cfb2255333e8698d891a12391c0068ccf226a3e2c84394a328b1421e8439217271d421e90b8ef1210e353c9cb8f67211254dc6018e471a1235dc76391291eb24b6c67a8cf31b52369c9038f411da247fc8fe8d89226a3e2c66788a510ba2884753819f2222133c83e8e3f1b4641c49bc8fa12ad23f4484b8807226e466c1f38f75236e42da843cec71ece3d047688d31211247fc8fe8d89226a3e2c6a79397199e22945108d091d4e067c88884cf20fa391c7788da91bea39146d38df91b46485c84392c11ee64444267907d242e421c96092011ece42246c491351f16333c51087691b4646ac7d093829ee735ec707938f240e54dc6798cf529d23d6483893791f4255a47e893d5212e08d44038f731cee466c7ba91b6a9d3434c6848ea7184e391ca5982d529d14e3e6c491351f16333c51087691b463e849c14f419ece42248ff91fd1b1244d47c58ccf14421da488884cf20fa368c90b8f411ece422490b91ff23fa362489a8f8b199e28843b48da3271e35ec505938321a63d9c84491ff23fa4e3c6bd90631bee44d481788a71c2a282c6c48f8b199e28846d48df51b4e37e46db94c3202a43249038b1f1bd23dbc92050639bee44d48179063114e282c6c48f8b1a9e4e5c6678a211a12391c6fd8da91bea369c90395370fb6539c7fb8e071c06484c8698d4f272e3d9c84495371806391c6848d771d8e44a496d92011f8236a46d39207226a333c4178a211d4e2e3c8049111099e3d748af915120de434c88884cf1a9e4e5c6018e471a1235dc763912925b648048a88ce51ece42248ff91351b1241f44039345212e3fa496b9493257941be89b83e720de2d248c2920123fe34247539111099e4d8478a8fdf22a23d7c7ae95371c7649228c2cfe91cca54b47f28fdb023e4612909d21323363e5c7cc93451fd13d06843920125823d046c491351f16333c51087691b52369c6fb8da3141636dc9c190c90fb6481a7a0cd7b23563e849c151ab9b1244d47c58d4f272e333c5668355144234247539111099e36a46d392072a6e352e6a591511f3206148d550879d8e353c9cb8d091d4e309c86792db210e41c29c7cec71a9e4e5c6848ea711ba4d847fa8b4119be4e3c7638d4f1e81485e6c491351f160c547238dfb1b5237d47228da72aa23e1c90392171f1a3d6c7cb92129ecf434c89a8ec71a9e4e5c18a8ef10e5a342472390fb1d4e309c88884cf20fa4d847fa8e451bee40dca3f90cf210e52cc7b3904d27c20b5430b937d2a9635eca9c90d31c8e353c9cb8d0929663b1c69983151b123a9c61390091e7a4f4c97c8fe51f664ea2a9cd0cd205e3854453953925823e1c6db9043242d54e66fb9135205e229c70a8ec71a9e4e5c18a8e471b5237d47228da71bf255447c39207242e3e346da8d75248144d67638d4f272e0c5488884cf20fa4d8489a953928fe33dc7b35135a1a6333c0068d891a124d84723908923fe47f492491351f0a528c81c94511c323b444a58d7aa26b4d8484491ff249244d46a79397062a362488884cf20fa391c6848ea71de237ec6fa8e45293e4b6c7ac92011b423d0c79c8ed120e23c2c7ed94111a0a50c49608f87242e3e3c7cb8e5b24264c9c3da92d0a82343cc9b091ff249247f47638ccf1fea37dca9b954b1b8233e4a088fa1277a35ec6da859721913c2e879936123fe49248fe8ff51e16434c8ff91fd1a9e4e5c66783151a123a9c5c78e4720124d847fa911119e633c405092c91cfa3e1c6f486df1fca41bc08f8c6f23163f047d093bd1fee35ea785d5372a96370467c94111d8e) (q (ReplayFast.packedGroup 6 0x3624a518f8528b2226466793611fea34149d0954b266a3d6c85992312acd4a26aa48ebea48b434c6d78e072072391c6c48d0929463e14a2c900715fe328485288991c1a333c9509297252a38fc7228df71bf2368c71b8e592086491431992891b824e84aac91df21663dd45818a27238e4ba48729192a513434c7238d891a12528c7c28ef328b2328489f8e45113238346d78e07208649147c38633200e2bfc944910b088e400470f8dfb1b5237d46d38da324164d942e3954d117a286c7b092f32486470c15b8375243d36be86990391c8e362468494a31f0a51648038e0d199e4d847fa8da91b4e36bca2e920b1a0e4d94859936b23fe552c8fe924919e633d49de8d7a9b5f434c6fc8e0d1bea387c66792a52072391c6c48d0929463e14a2c88991b5e37046ef9491253d526e6848ea726c23fd48ff954b23fa4924a4d8d7aa073434c7238d891a12528c7c29459200e383470f8ccf252e3b7c6d48df51b4e37dc6fc90391de638348008d891f0a333c7cd8d091d4e29f488884cf20fa37dc6978f1107a6257c9609003257a433c9f88fd11ffe4b8c9d74f119c0e38346678edf1f423b6281cd2a51b6a482c0ee87db0e8640e48698da9200e369c6848db5241636dc65090a51132391c6c494a3199e4a847cd8e3f1bee38dc7888103021242b49ad91c7262140e67d091d29de7434c7238d891a12528c7c28ccf1dbe36a46d38ef31c3240e444c8e99247e36d491e926512be3e8476c5265a1a648f46d48d091c8e3624a518f851de6386481c88991b4e3a6491f8db51bf237d470f8ccf254a4e8499a8f5b1a5e401c57f844724ca3a9c53e90091c6e4af49838fc107a6408c8e78d371cca3f942648e4122f2434c7238d0920123f946b98fe91c1a3f447ed8e3f1c6e37044a383691982399c7068fd11fb6408c72b92ef21a6341470f8fdb1de21cb46848e4721f64d847fa8df51bf2003444c92a5292236d485590b31f2a433479b91ff2a9647f474a8d7aa5df4bbc81c89931eda4a1a733d2bd1cce3e149018f9719424a4485291912326286c88153079b52369c91f8db5199e3b7c71b93071b52369c91f8ccf252e391c7228df71bf23bdc92293cf2792543a983d1cf27563994983523da1a636a46848e471b12528c7c28ef31c3240e444c8da71d3248fc6da8df91bea387c66792a51dbe4e5c91e90d31b5234247238d8929463e147798e19207222646d38e99247e36d46fc8df51c3e333c95293a1266a3d7c7ad8f75194242949468edf273615a40e2919123b2464a91ed2bd29f6408c58f8fa11db147664cd91d89d33434c7238d891a12528c7c28ef31c3240e444c8ccf252e39146fb8df91d3248f48698d4b1de6391c6c48d0929463e1470c903911323a646e08ca11c3e333c94b8ea714fa37ec6fa8df71bf240b44af952ca05b4af46b18d3703ba1f6c74e8743262240b466792971c3237e46fb81dd0fb61d0c9518e471bea38fc7228e371c0e473c7748e651aea414c1589396a05b3f4c7e8907b1f8240b47de8f9726823d84921523da72e53ec95e923d1cae49140ee87db1d6548f68698dc11c8e362468494a31f0a386481c8ca1214a226491e8e1f199e4a5c6fd8df51c8a37dc6fc92a51b6e07743ed87432a5a0ccc28192451f2e5244921919111c2457a7ded00715fe226491e8d891c8e39149228fbd1d1e22f48d6502da1a6391c6c48d0929463914a48902d248954b66678e191dbe1f6c7d091d29a97434c6e08e471b123424a518f851de6386481c900715fe32848529291227e442c22388991c3e333c94b8dfb1bea38fc7228df71bf2352c8698ef31c8e362468494a31f0a386481c8e991c3e333c6fa8df91b6e4d9495293971cb253ec95e4d4b83ba1f6c89287431a960ccc9228f971cae490c952952d1e220eec6be8cfe9a973a6495e8d4b215b434c6678f9b1bee40bc70c8e471b123424a518f85254238fc7228e37077645248e39191215a3e5c74492449d33391c6fa8e451bee37e474c4ef3999e3bcc8598e251b82341c9b08ff526d647fcaa591fd249233d48f68d7aa6d73bc439690fb219a3fb69b08fed12960a341d9901726d63baa7f6cd7b249641cc5728c0119e633d47f64e25999e42cc778872d21f63894866931d258e33e467d8f1b2256492c6bd531da6c247f4924894b1af538969b08ff523fe4b248fe924919f233ec9de8d7aa53f434c6d48d091c8e3624a518f8528b222646d3923f200e2bfc8858e0d1c3e333c94f8dfb1bea39146fc92450c6638948698d091c8a391c6c494a31f0a516444c92450c6636a46d3923f200e2bfc8858e0d199e4a5c94a8df71bf2368c71b93a1263a0ccc3a192e911ae5442712d2a51c4a376c92191df235e333c94b92951bee37e46d18adb1d1e4e0a8d7d1af0bb60adc1ec921f21c6298c8e651df999e4a5c94a8df71bf2368c8ef93cf15b64e0e97487429de7434c7238d891a12528c7c28da328b222646508447227e3bec94491251de64e0c8698ef323fe47f46bd93b71d3a391c6c48d0929463e14a2c900715fe328477d8899247a383470f8ccf1b8254dc93f8cf52afa4e5c1dd8fa1226d4e0eabf8fa1270544de6e0913727da37b48d78e811f794ede8698e0d1c8e362468494a31f0a51646678f9b20464edcabf953719e648ec90090cf1d7d3bce8698e471b123424a518f8528b2) (ReplayFast.packedGroup 6 0x382c6bd8d631da2079c7ff907b22ee36449b98fb1a72e432c7f25381a04636dc667905b1b12391c68490091c1e45b47f48d731fca4e047028fb11c3e4444267907d1c8e34246c693811f1a55fc844947f1de21cb480490231b6e383c8b68fe91ae63f946d38da9241244fc7c3904d1e6a44849008dd30bde400466792971d4e309c9b08df71bf232ec69f8eb7281e4be47d58d6d22a23ecc9cb869d120a0f4c9e74fb1a57a434c40f8fb0a70336347238d092012408c6db8e0f22da3fa46b98fe52002387c6678d892222133c83e8ea71bf636a46fa8da71bf24a9472c92bd2702422481b947f1ad2433c65d8f7f1f0e4804a07853921be454491f8f991ebe48529c0d0231bf236dc6fa8e0f199e4a9472c92bd20022c7c6c68e471a1240248b68fe91ae63f9470f8f9b1b124d847fa8ef11bee47fcabf92c92702212c6b48d051eb23b649248f1b275e3e247d092e6a7033634abf91ff2046396495e938120022c7c7238d09201236dc707916d1fd235cc7f28ccf252e362475393611bee37e44828e8528023ca4a588f311c1e387c6678f9b1de237dc79f8f431eb24ebc7d092e6a9634924a5893a7272d50067078ccf1bee4d847fa8d8d259255fc8ff90231cb24af48008b1f1b6e387c7cd8d891de2344c7ac8ed924923c6c9d78f891f424b9a9d3c803274d434e8699400a967434ca59547da1a651f27f4d0d31fd1402686990089b1b434c7238d092012408c6db8e0f22da3fa46b98fe5199e4a5c6fb8df91b193b667078ccf1dbe0ec47d08ed89a0b34149b08ff52112552c689915b1e7a0ec492a4d69a1a6408c72c92bd20022c7c7238d091b6e383c8b68fe91ad2387c66792971dbe3a9c53e8c272222133c83e8ef10e5a37dc6fc903728fe3adc82690cf197634fc7d58f3524024eac97c8f071f662aec4828fd322f145b66678df51bf245b270fcccf1c8e36a46fa8e451b4e37e470f94591fe6528c0bb8e19247e482c44c8e771a9a3fcca2c94a302ee55fc9b0831f27fe08149cb8d89199e3e6c778872d21f641fca7d92c7257a3e4c78d90cc9a9b35348114e779b523fcc6d39459294605dc91f88992242482c70c8e1f199e4444267907d1c8e37d47228df9258235366a68db71dfe39daa51d0d31fe651647238d891a12528c7c28ccf2222133c83e8ea726c2383487b8d071bca27443788efb25e24e5c85990cf11324dac8ff9537213647f49248f091b764b0287bd0d321ee3fcca2c8e471b123424a518f851c3e333c7cd9111099e41f4778872d1bf636a46fa8e451b4e37dc91f920b224255fc90486cd113219fc6a6938b1cee3e5c7bb946721a636a47f98da71a12482c7228e47247e22646a68e771c1a43dca2c8d8929463e1470f8ccf1d3a49fc6ba939716ce3512a33d2c128ce463c09e8aaf23224d6c7e88ee2a1ef333c70690b328b2333c94b8df71bf243dc6f28de305c143de7f98ef10e5a43ec87b957f219a4d9c876509b9fe651648ff909b2afe41fc4e893969fe7333ca2c80eb0ffe42cc6828ef10e5a43ec9b08ff328b234140758ccf21663bc439690fb1d86333c8598ef10e5a43ec9de894b21994ef668293611fea552c67c8cfb27793b0e6bd91fd26fa47fc67c8cfb1d8643327f9cff32496405c77590cd1af633ec8955459a1a6391c6c48d0929463e1470f8ccf1f364d847fa8df51bee37e4a2c8e0d1132401c6829039219e3c0481b90892a964e8480393611fea40e48678dc124a238346678f9b1d7d4e866bd8db5254a4e8499a8f5b2ace386c9185039a1a6401c81c93971c8e362468494a31f0a3bcca2c88991c1a4444267907d24024b047b58ef72aa634bc72c8fe922a24af424389d72819401e8699039272e391c6c48d0929463e147799459200e226488884cf20fa3a9c9b08da91b4e482c68390a52512434c8528ef31b52391c6c48d0929463e14a2c90071b4e482c88884cf20fa4d84aa48ccf1dbe3e849ea5549a582433c87995492a0e349c7798ccf252e38346fc8df703ba1f6c3a18fd320724e5c7cd8d891a123a9c53e9111099e41f47fc8f9327b24b0c95e8fd10c824dcc8244d27a75e2b946935289a5123bec86792c126d647fca9b91fd24923c246ddcd7b1b7633747f4949b1cb63f2ca484efba6c243cc78095492a0e4ef46bd50a5a1a63bcc6d48e471b123424a518f8528b2401c6d3920b03ba40e49cb8ca1214a3bec89f8447113238348008e1f199e4a5c7cd8edf1d4e29f488884cf20fa37d46fb8df9224a36bc3ed902f0e86507c7e9953719e633d4ab690cf258236dc952904323aa3964a16556da1a6391c6c48d0929463e147799459194244fc44c8447224a3bec8529001199e3e6c6fb902f283e47fc8fe87db1c1a3b7c753819f2222133c83e8da91b4641c49d793791f4255a47ff956d23a64af42b492c29b5f434c7238d891a12528c7c28ef328b2328489f8899088e44946d490071b4e482c8528efb1c1a40046678f9b2512507c8ff953723fa33cc6bd8daf21a6391c6c48d0929463e1477994592222133c83e920124764b026d7d0cf1d7d50b67f48fc1285a4af2944cccf1f3637dc7d0935aa48b45dc6af9494a6e7434c7238d092012193c2439372a0733bcc7068ccf1f364444267907d2072491496090cf1e0235ec94490d31a12391c7799111099e41f492292c1219e40dc8448daf1c0e)))) (q (q (ReplayFast.packedGroup 6 0x37d46fc912b2a7a233c6648cc5198e4cc49168d871ace356c7f4922f1f1e39947088309205624a46b88fe5254a4acc95a8d931c6647248b48f072402400c8678d9ea45b3424753819f200234c4ab48f3d22663d2468e826b24594cc66848ea71c8e34bc72b93311c0336147f455699c8e34246c48fff257a434c8008e1f199e416c76f9111099e41f47788da91b4651fc96d8f59211243cc7808cf3225655a47d08e1d1af6425c7008e070ad2123c8b183752131387670f9111099e41f47238d0928fe42246798ef11eb23c0487992db1b123ffc95e90d3199e416c6d48da3225655a46bd90971c3a15a492d4cf3a6c23fd46798cf92a953ffe8008d091d4e29f472390091c7e38dc7ff8fe7220e3f9c6848ea7033e40047ff93791a62347470f8a7d2222133c83e8e4720124d847788e3f1c6e3d2c6b98d611fca403c8bb907b1fb632ec9b98d85118e51fc96d8f59272e3a7c844920120e243d48ff8f07266233247a18adb1b1205447bf92012222133c83e8d091d4e37ec6fa83bb22ba55fc7c68f5b1ec645649608f992a3645427a1d24915ca3d0c67488cea20f3fa47328fe5220e357c74f90f49fcf3ffc8008d311a3a387c6678edf1a123a9c53e819f2222133c83e8e4720123bc471f8e371fce435c7f28e651fd23d2c6b08ce71c8e342480490d71fca39947f48fe71f823a9c0cf90011ffe4de470f8d892222133c83e93611de23f6c65d8b051b0a51fc96d8f59272e4224960907123fe3edc7a19249077645749f44fb7a00234c46848ea71c8e402486b8fe51cca3fa47a58d1d1ac2403c7ff819f22663b94674826b119e33149164ce7a2e2231c1ca83091d3e48b489990f519ce0e0c7d08f291e7a3d0c998923328fe4b6c7ac8fb71f96343c844920125823c0499995372aca3c1c6bd8e010186474286bcfe71a123a9c0cf90011ffe4de46138e471ae63fa486b8f3d2359435e6c48f971f1e3f0470f9111099e41f47238d091de237ec6fa947f25b63d6484492c11e0241c472d8f7f257635ec42d8413272e425ca3e85890bb64cb486b932921be2bfc93b91a71baa3784abf51ad99763aa295dcccf1bea37e47078db725493f9e7e08d091d4e067c8008fff26f234c47d78e1f1b1229f488884cf20fa391c8048ef11bf637d4a7d891f15764e5ca3e8f5319762974a3f92db1eb23f9c8449201212e41c47f58f070bb63dfc95d8d891fd63424723947d15b646b42f792711f0d4aee7f28d731fd23e3c7cb92bb1cea0da454a91911c1e030cabf80070cfe452496a92769ea7358c8008d091d4e29f472390091c7e38dc8b884c91fca3a7c73290f51fd23d4c7a58fc3246540066848ea714fa309c800902321963d2469e92bd1ac632ec69f93811a3a3ffc79e900f22ee45c497c8a9f1576366c91693091a3e155a9c0d38122f2432c69e92bd1a7e32ec8008d631b22333c7cd8d891de21cb468490fb1d4e29f488884cf20fa37dc8fe8f0123fe433c8668f8927b252b47e89371212d45e66bd90cb1a7a4af469f8cbb2002358c6c88ccf252e3e6c6c48ef10e5a342487d8ea714fa23749b08df71bf2337c0f3917722f23f447e993d90a0e43347d1935d22dd34f6865938120464004667905b1f363624778872d1a12391c87d8ea711ba444426793611fea434c7c98d3d204639647238d091b12434c8658f491b224e048008ccf20b63a9c613819f2222133c83e90091a3a34e479e91811f821a8c8aa91eb201e3f4424783331fca35cca578fe91f5602ec8b68ef71af6367c83990cf19e654f484b5181a1963cf469c8e471a1236248698d912702408c66792971d4e309c8048df71bf246048118ccf20b6391c6848d8921a650dc8658d391b224e048009297252a3f6475388dd2222133c83e900926c2368c66f91351d223e8c9748def22de41d43be888926ba13ec30b8fe51dd642247c58d79210a54ba748d0cb1e7a34e48118e591c8e34246c490d31b22333c94b8ea7184e40249b08df71bf20b842838fb31d224bdc7f28fab0e6e13ec30b8d731dd64e5c7f489f307763dc28c0cd7b2302408c667905b1c8e34246c490d3286e432c69c8d9127024a5c94a90091b464ba46f78dc11bc641d48398fe529d235cc9cb8fe913e63e5c2c4939f1be5460617085071f663a4497b92f91fca3eaca598d73272e3fa44f98f970b123bdc9cf8df3230134f686693af23fe433ca1b91fd240235ec7838d3d26ba053c80d954b2022407a865d3811c3e333c7cd8d892222133c83e93611fea3bc4a3f8f59211243cc7808d7b2196387c88884cf20fa51fc6c88ccf1f3636246fb92e72702342470f8ef11eb23c046bd90012222133c83e947f2112364466792971d4e29f49b08ff51bee37e47d78fff226a3f9c9648fd30a0e37bc48252e79da23e247d092e6a1974af47c98ed1226a552c679912a9b234e048008e1f1a123a9c53e9111099e41f472390091de234b46c88d2d20023bc43968d091c8e43ec7538a7d184e40248658e111c164af48668d6319763ffc79e917122ee4be43ad8d9b1f61432e7a48d2d270240046848ea7184e23749b091ff23fa35ec66f935d21963c9479a8e11257a358c0f38cbb1e46403c8b78e3125f64cf468b9300a1974d849c091ff23fa35ec9ae8d2d1a12391c7538c2720124bf48a194b31fca432c9cb4d91a8fe3d647088f01257a) (q (ReplayFast.packedGroup 6 0x4d846848d89199e3e6c7c993af219e4b0470f8ed128fe3bc439690fb219a3a9c46e8ff529560bf4400901f2a9538166969111099e41f4ab493611c8e34246c48ccf1f363e4c9d790cf25824804778872d21f643348ff91fd1c3e3b44a3f8e1121a6400482d8ea711ba425c2478e0522aa15a40428dfaa58734b4ab490011de21cb468490fb1d4e29f488884cf20fa4d849618d2d2ad2387c6678f9b2222133c83e93611bee52547a992452582104c86792db1e0240dc9d78d7b211240bc8ff8fa924914b0e9618f5329f6358ca0c8fd1272e4b9470590cd275e47fc7d490cf23fa492490090971e0e4d746328ccf1dbe383c7f580c307da474a9aecd7b26ba337c0f39452a58734b4ab48d892222133c83e92c12586433c9d78aad1c1534b6ab48e1f2222133c83e8d2d28fe3b446c48f89199e3e6c6fb8fa1206534b669695692002333c82d8f9b1b123bc43968d091c8e43ec88884cf20fa40246d48da31a664a8465d94b3257a4e5c7c98e5921fe123c4f990cd275e3f948ff90cf1ae6450c8fe90971fd23cfc7c7903b25765582950d0011a6634b47e89569199e3e6c6c48ef10e5a342472390fb1d4e29f4613900925423cfc7d492f91d5243340f78fe51f26399495e8fe91ac245c2950cccf1f3636246fb92a11f123e8481952a1aad24004778872d1a1243ec7538c2726c243348ff91fd24924a8467893f706da52ac9cb8d7b07a640ea950cd091d4e309c80093d11de21cb472395691da2413487d90cd1a5a333c9508d8926c23fd471f8e451c6e552c964955121be49c459a8f29272e51f47f1915d20d248647ba94f4a48b34247538a7d1c7e38dc92254f59cb653d2794d0011a6634247538c271c8e402416a92fd25f63ca479381431fca39949fd8fe89f5340046848ea7184e3ea465b9351287534b66968f3123ca4af2798cd2d1c16391c68490091e62344c8a18fe49a5b55a48008e1f199e3e6c6c49111099e41f46fb8d2d1a664f649bb4f359da23e4c95e54aba00234247538c270b1a4fdaa4ace3f1c6e0584a4a503b9b123424723947d26c2492481d83bb29553cc67988f292ad2400470f8ef10e5a342472390fb1d4e309c88884cf20fa40249b08ff51c16433476891ff28fe3cfc79a9249209a479495e8cbb1fb23f947328f871fd24a9c6b092331e463f2c8ff91fd26c23eac9ae8d0d1af654dc6db8f5b26313c8e9fb92fb2a9605646878f229fb340046c48fd91a123a9c61393611fea050c6bc92fb27c20b54aa551e5aad23bc43968d091c8e43ec70590cd23fe47f470f9111099e41f4768947f2002333c82d8d891d4e309c804936121a63964708915523ca504c667905b1b12342472390d322d9504e4f983331af64e5c7f2935d2966504a689ce1f2222133c83e8d092ad23b44a3f8ef10e5a43ec86690011d4e309c9b08ff51976344c97e93d12a963cf416a9396a2db396440f9154a28734247238d7322863fa4707916c9c17333c7cd8d891bee382c9ec516d9b6e45b28a1d5691c3e3bc43968d0921f63a9c6139111099e41f49b090cd1da247fca3f91fd22864d746bd4f3daad23624778872d21f64d847fa90cd1da24b249a8915d20994b96ab48e1f199e3e6c6c49111099e41f46fb947f1da23e247d092e49bf735ec7839487a6ba521aab4ce471a124024ab48dfb1d4e309c8008f3d1d523f9469892f91eb236247ff92bd21a6333c82d819f0666034c7b490989eb355a47ff92bd1eb24e5c70888d712be37ec8008d311f5e333c94b92951a123a9c6138e47201237dc6fc8da31e7a3aa497c8fe51f660ccc92e87429eb337ec8008d311a123a9c6138f59271a3ffc95e85692ad237ec8008d311a123a9c613819f2222133c83e93611fea3cf49f094e925f2552c0699089226640dc68e937ca71b35ecab48f3d27194df684b90ce9eb337ec8008d311c3e34247538c271de23c047ac93e129d24df2702cccf20b6391c6848d8921a6402472b8fe91ae63f9419990991c0a34bc88884cf20fa36f268ece3f1c6e1fa4a4a4dfb9bf63f447238d091b123ffc95e90d3200234c468e8e1f199e416c88884cf20fa4024753846f10aa38746978e051cae3fa47a58d731b0a403c7f28ce9066644ac84c8ee5272e52cc6de92da9c3b37ec7238d091c7e38dc70e94b319b23f447ff92bd1c8e34246c490d3199e416c9cb93c71c3a3d2442a846f200234c468e8ea71aaa355c8078ce91b4d336674f90f49b7b36f484b4da7a2563b9406691549dcb4444267907d12be307c6bd9097219e3c026fdce471a1236247ff92bd21a6400468e8faf1d4e309c8049111099e3bc43968dfb1bea38fc71b95691e923cf4a598fa1272e3a7c87a8ee51c6e38fc6848ea7200234c4ab48e9f21ea391ca5993971e9236247ff92bd21a634747d78ccf20b64444267907d26c23fd4778872d1b5237d46d38df919b2335467a8cfb21e6403caba954b219e34bc6c38ee325823fa470889f30b123e3c7cb92a523d64cb499492bb1b72264c86f8dd321c23fb2772cee519f233a46798f331b0a3d5c6ae90891dc63fa499890371efe3e3c73290cf1fca4804a5791511f562a549a088bd26520764469927727da469c7af895f1fd93b9671b8e3f1a123a9c0cf90011a6255a479e8e9f21ea391ca5993971dca44cc7a493791ffe4af468e8ccf20b6259c8049111099e) (ReplayFast.packedGroup 4 0x34b488884cf20fa55a46848d89199e3e6c6998df51c3e32ec95e8f93275e433c9608ea71c0a36147e895271d3e43d294bcd331bea387c65d92bd066655a49b08d89199e3e6c7c98ef10e5a43ec86691ff23fa33cc7028e11252e3fd46fb8df919e233d494792c91af61f6c03c87429c3f34cc6fa8d2d2ad2400470f8ccf1f3636246848ea72222133c83e8e47201238fc71b947f25b64b9476892c11fa23e4c55692bd212e247c74f8e4121ea3f94a938e651c0134ceab490011c3e333c7cd8d892222133c83e8d331a6e51fc79a4df59a5a55a470f8ccf1f363624778872d1a12391c87d9111099e41f475393611fea37d46fc92c3257a434c7c98e11219a3b449d791ff19e651fc86791fd1f5248049609249295635ec9fb8fab2a6e55a4778872d1a12391c87d8d89199e3e6c96192bd1f2643348ff91fd295635ec7688ea7184e400470f9111099e41f4a3f93d1209a3dfc9b08fa92492434c7fa8cf11e524b249cb83bb1f4251d2a9bd54b2a6e33ec1b68f8d1b6a4e5c952950b0776395ca348fe9281e45429fbcd2d2222133c83e956926c2391c6848d89199e3e6c96192bd1f264ebc86792c11c3e3b44a3f8ef10e5a43ec86690011d4e309c8048ff527ee4bf497d954b29c2050c9238fe8a9574b0c95e8e051a5a4444267907d2ad2))) (q (ReplayFast.packedGroup 2 0x52cc9cb8d2d19e63fa48158f0720fa4b04778872d21f643348008ea711ba521a6bdcd7b1fd6257c8f591551f42449a679d56926c2391c6848d89199e3e6c6998df51c3e32ec95e8f93275e433c778872d21f643348ff91fd19e652cc9cb8fdb20b640247fa8d731fca0ccc94b954b19f6542c84c8e3f1c6e) (q (ReplayFast.packedGroup 1 0x32eca5992bd272e3e4c70890cd23fe47f46798fe91cae35ec88884cf2ad24d847238d091b12333c7cd8d331bea387c65d92bd1f264ebc867920120b6) (ReplayFast.packedGroup 0 0x391c7788d090e5a43ec6c48ccf1dbe3e6c82d90012ad234cc6fa8fdb1c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080080000000000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080080000000000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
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
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,163,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b81,b87,b93]) rfl
