import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 57990033)) (leaf 70926620958785)) (.fork (leaf 4210971) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 470893077275) (leaf 18144022454287)) (leaf 846815668756404478836625424406)) (.fork (leaf 48856629288) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 85221748859011)) (leaf 4407799)) (.fork (leaf 693292364427837485998026178580) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4292987) (leaf 136905641074869)) (.fork (leaf 139103053652125) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 43435608825863)) (leaf 4588001)) (.fork (leaf 1049843277800734667185862017064) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 54499815)) (leaf 4407803)) (.fork (leaf 455456154355) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 88521357615247)) (leaf 95115071070253)) (.fork (leaf 118208171548823) (leaf 66527500509225))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 26941189365777)) (.fork (leaf 68725718556749) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 67626072694811)) (leaf 140202833862815)) (.fork (leaf 53795217) (leaf 56498907))) (.fork (.fork (.fork (leaf 4374829) (leaf 437468783299)) (leaf 4358451)) (.fork (leaf 48934106505241) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1247920940039705221737177874552)) (leaf 99513654485013)) (.fork (leaf 136904298930329) (leaf 12645390409731))) (.fork (.fork (leaf 44964896879) (leaf 742796666782183246296282071052)) (.fork (leaf 99517413531813) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 16084304263614980227)) (leaf 53330676293649)) (.fork (leaf 112713566101581) (leaf 437737251523))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 103916265447477)) (leaf 106115691372703)) (.fork (leaf 132507057627309) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 89618989211651) (leaf 4555261)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 112705109844037))) (.fork (.fork (leaf 47834058006599) (leaf 66524279119913)) (.fork (leaf 58384717) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1084509830141125496230477217846)) (leaf 4440573)) (.fork (leaf 444985893593) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4227393) (leaf 132506252353737)) (leaf 123710025162911)) (.fork (leaf 140204713140347) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 56875785)) (leaf 55958169)) (.fork (leaf 439213826761) (leaf 24740957921293))) (.fork (.fork (leaf 112706183635021) (leaf 48185458718)) (.fork (leaf 68726792233005) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 822053844696854088489839919116)) (leaf 1158785629363639204299945443412)) (.fork (leaf 50601672770) (leaf 466194883345))) (.fork (.fork (.fork (leaf 476933612333) (leaf 657)) (leaf 4391281)) (.fork (leaf 68727329169461) (leaf 4489709)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 106115557138605)) (leaf 18144022437905)) (.fork (leaf 141303956250817) (leaf 139104933028021))) (.fork (.fork (leaf 4276601) (leaf 475322802985)) (.fork (leaf 4391267) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4538849)) (leaf 136904298930377)) (.fork (leaf 99515801968661) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 51129505521691)) (leaf 46440415236)) (.fork (leaf 665) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 23641312026627)) (leaf 129207851311203)) (.fork (leaf 4358441) (leaf 56335047))) (.fork (.fork (leaf 17043571204103) (leaf 53002939)) (.fork (leaf 645) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53331750395921)) (leaf 4342043)) (.fork (leaf 68727060930605) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4424185) (leaf 55531042086981)) (leaf 4325657)) (.fork (leaf 72019286728707) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 4440525)) (leaf 4505997)) (.fork (leaf 53959077) (leaf 58384719))) (.fork (.fork (leaf 53330676293661) (leaf 18144022454295)) (.fork (leaf 52822711) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 61027123585067)) (leaf 69823350956063)) (.fork (leaf 673482905652448238364382035976) (leaf 42414448713))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 47380054034)) (leaf 118209782210711)) (.fork (leaf 4424105) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 99509359386645)) (leaf 140204578889919)) (.fork (leaf 25840603750407) (leaf 4243757))) (.fork (.fork (leaf 4538769) (leaf 38655893521)) (.fork (leaf 122606352326811) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53221707)) (leaf 58384685)) (.fork (leaf 95115071037453) (leaf 57826173))) (.fork (.fork (.fork (leaf 4456857) (leaf 70926889590881)) (leaf 55433817)) (.fork (leaf 123710025162959) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 86322064891931)) (leaf 452368769771)) (.fork (leaf 437334549187) (leaf 4473271))) (.fork (.fork (leaf 4489697) (leaf 4342113)) (.fork (leaf 4391279) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 3 3 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1218209169838954549289179250796)) (leaf 123705863954577)) (.fork (leaf 57662313) (leaf 54483429))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4489631)) (leaf 139104127393965)) (.fork (leaf 4506055) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 138005018534011)) (leaf 56892171)) (.fork (leaf 29138736029701) (leaf 120406925860891))) (.fork (.fork (leaf 4424109) (leaf 4424117)) (.fork (leaf 4407703) (leaf 1030033819615609698665949691936))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 140200686117047)) (leaf 469282267927)) (.fork (leaf 4374789) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 112705378295877)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 643)) (leaf 136901614280857)) (.fork (leaf 16079734143533146123) (leaf 133606166782051))) (.fork (.fork (leaf 4571573) (leaf 138005152948451)) (.fork (leaf 4440531) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 438945358537)) (leaf 62129454227497)) (.fork (leaf 1124119076801860423673539772486) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 34637770743847)) (leaf 106113677910169)) (.fork (leaf 101716973494325) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 990414902064898750246649167888)) (leaf 111610833232003)) (.fork (leaf 88521223381137) (leaf 53328528777233))) (.fork (.fork (leaf 70926889525313) (leaf 1247920940039705221737177612408)) (.fork (leaf 54303183) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 141304224686305)) (leaf 47833655336967)) (.fork (leaf 4972718) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 43756789853) (leaf 30239724199943)) (leaf 35737416605713)) (.fork (leaf 4243763) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 113810124972175)) (leaf 4456943)) (.fork (leaf 138004481728715) (leaf 38521659407))) (.fork (.fork (leaf 4292909) (leaf 693292364427729395758477246472)) (.fork (leaf 132505178546321) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 72019286745091)) (leaf 120407194820635)) (.fork (leaf 990414902064898750246514917392) (leaf 55990941))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4260113)) (leaf 732911280207620468745741565960)) (.fork (leaf 473846227747) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53025075)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4588027) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 88521357598865) (leaf 88521357615255)) (.fork (leaf 4506061) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4342041)) (leaf 4358463)) (.fork (leaf 124805644050563) (leaf 734096635537178628))) (.fork (.fork (.fork (leaf 4571561) (leaf 4555257)) (leaf 43488321625)) (.fork (leaf 24740152582149) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 57629541)) (leaf 4456865)) (.fork (leaf 88521223397517) (leaf 4473299))) (.fork (.fork (leaf 469013799703) (leaf 4276579)) (.fork (leaf 57088803) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4489645)) (leaf 4260193)) (.fork (leaf 1010214688548219814063071363096) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 464584073995)) (leaf 4473301)) (.fork (leaf 935920755438411884356153589818) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 123708011454617)) (leaf 4399639)) (.fork (leaf 53823291506) (leaf 58384657))) (.fork (.fork (leaf 4391269) (leaf 472369652513)) (.fork (leaf 35736342732817) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 42334217674757)) (leaf 4276521)) (.fork (leaf 44) (leaf 442032743119))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 931005867666333557036501762104)) (leaf 4268551)) (.fork (leaf 635) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 141304358904033)) (leaf 4596271)) (.fork (leaf 631) (leaf 132506789404873))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 62129722466349)) (.fork (leaf 52229017165851) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4243741)) (leaf 4342049)) (.fork (leaf 827006209980988204657079271438) (leaf 133))) (.fork (.fork (.fork (leaf 4325757) (leaf 66528305913909)) (leaf 89620063739907)) (.fork (leaf 70926889525345) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 58384737)) (leaf 52231030431771)) (.fork (leaf 120406926319643) (leaf 26941055115281))) (.fork (.fork (leaf 44535523156041) (leaf 117110136316053)) (.fork (leaf 62129453998121) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 461630923525)) (leaf 822024830477183337389646970892)) (.fork (leaf 112707257344069) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 585)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 66528037642313)) (leaf 132506789159081)) (.fork (leaf 70927023611969) (leaf 4407707))) (.fork (.fork (leaf 453979579121) (leaf 54428711542787)) (.fork (leaf 140204578857083) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66524279136309)) (leaf 69827243532351)) (.fork (leaf 58203051) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 54696447) (leaf 836910939368709853920291733522)) (leaf 53582199)) (.fork (leaf 55530505150469) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 46734412161093)) (leaf 101717107974313)) (.fork (leaf 123709890896077) (leaf 41743278143))) (.fork (.fork (leaf 57056031) (leaf 127008828055651)) (.fork (leaf 139100905971885) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 469148033815)) (leaf 121510330736837)) (.fork (leaf 14844279480323) (leaf 4243813))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 980510172086854270676569718796)) (leaf 57269049)) (.fork (leaf 4342105) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 46173003905)) (leaf 911196409186092209084383756336)) (.fork (leaf 18143888236565) (leaf 472235418401))) (.fork (.fork (leaf 72022507954179) (leaf 4522493)) (.fork (leaf 54876693) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4227369)) (leaf 136904835801289)) (.fork (leaf 48051224604) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 87421711769627)) (leaf 4522465)) (.fork (leaf 4391247) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 5021876)) (leaf 55056939)) (.fork (leaf 137997098901619) (leaf 54319569))) (.fork (.fork (leaf 53565813) (leaf 4227441)) (.fork (leaf 53778831) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 140204578889967)) (leaf 4473241)) (.fork (leaf 44535523123217) (leaf 463107498759))) (.fork (.fork (.fork (leaf 58384741) (leaf 140204577906811)) (leaf 136904835915977)) (.fork (leaf 940910596906454227163330347068) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 138005287166179)) (leaf 727958917284696619459446849542)) (.fork (leaf 101716972740661) (leaf 4243797))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 56711925)) (.fork (leaf 911196408632676376074215096368) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 66528037642341)) (leaf 107211175518211)) (.fork (leaf 42686259806) (leaf 53401953))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54843921)) (leaf 25839664226311)) (.fork (leaf 130) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 34636696870927)) (leaf 85214231765019)) (.fork (leaf 31339638497305) (leaf 4440469))) (.fork (.fork (leaf 40132468775) (leaf 1109271653573446052925511303232)) (.fork (leaf 141304358772929) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 130306155323469)) (leaf 130304007577645)) (.fork (leaf 70926889607261) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 106115288703129)) (leaf 35736342700049)) (.fork (leaf 437603017411) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 1208304440598833875863278780520)) (leaf 599)) (.fork (leaf 1228113899115946189564484649072) (leaf 440556167885))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4210983)) (.fork (leaf 464718308107) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 14844950634499)) (leaf 53332555767885)) (.fork (leaf 34636696870935) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 99517815234611)) (leaf 14844816416771)) (.fork (leaf 101716973658265) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 48934106112023)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4325697) (leaf 4456937))) (.fork (.fork (leaf 69827243728991) (leaf 5021748)) (.fork (leaf 668530540958600925356459376646) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 985462537371051437238592258062)) (leaf 141304224555201)) (.fork (leaf 141304358969569) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4489665)) (leaf 141304358985919)) (.fork (leaf 4424161) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 4456841)) (leaf 671)) (.fork (leaf 655) (leaf 132506252353681))) (.fork (.fork (leaf 623) (leaf 68725987057741)) (.fork (leaf 124808194449539) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 123705863954585)) (leaf 639)) (.fork (leaf 4522423) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 633)) (leaf 106114751766697)) (.fork (leaf 138003407855771) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4358443)) (leaf 134705544077493)) (.fork (leaf 53332555767837) (leaf 87421577519247))) (.fork (.fork (leaf 136901614280873) (leaf 172)) (.fork (leaf 70926621122649) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4292891)) (leaf 4210999)) (.fork (leaf 53008689) (leaf 4456873))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1030033818471898054197563752480)) (leaf 56351433)) (.fork (leaf 80823433846787) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 58039191)) (leaf 4227333)) (.fork (leaf 132505178595533) (leaf 17044242358287))) (.fork (.fork (leaf 4276503) (leaf 55777923)) (.fork (leaf 48934106603603) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4358445)) (leaf 46843117578)) (.fork (leaf 137997233119323) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1105924)) (leaf 58384669)) (.fork (leaf 61026049810471) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 112707257475149)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023825015) (leaf 141304358985967))) (.fork (.fork (leaf 67626206978075) (leaf 66526963769417)) (.fork (leaf 123705863938193) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4571575)) (leaf 114912858317001)) (.fork (leaf 4235779) (leaf 4456929))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 58384767)) (leaf 440690401997)) (.fork (leaf 69825364418591) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 99509896421429)) (leaf 74225826193411)) (.fork (leaf 30238247673863) (leaf 50467438656))) (.fork (.fork (leaf 141304224751841) (leaf 4358465)) (.fork (leaf 66526426865737) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 76424849481731)) (leaf 56171187)) (.fork (leaf 812149115309177476872504115208) (leaf 58384695))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 120406926254107)) (leaf 139105067180253)) (.fork (leaf 133605897822307) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 30239724216359)) (leaf 58383297)) (.fork (leaf 66527500738601) (leaf 132506252353743))) (.fork (.fork (leaf 4571585) (leaf 123705863905425)) (.fork (leaf 434515632827) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 454113813233)) (leaf 448073278175)) (.fork (leaf 58384725) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 732911281978543932467369508872)) (leaf 4309293)) (.fork (leaf 4391263) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 53332287234073)) (leaf 1153833264669796396540917596242)) (.fork (leaf 95117218521101) (leaf 54628696190))) (.fork (.fork (leaf 120407060602907) (leaf 698225385127853240133640929290)) (.fork (leaf 99509627953173) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 119311307448473)) (leaf 439079592649)) (.fork (leaf 55528894341157) (leaf 4227345))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 112713163448397)) (leaf 136903762026697)) (.fork (leaf 4432411) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1049843277800703140339202981928)) (leaf 4596271)) (.fork (leaf 4374813) (leaf 141304224751857))) (.fork (.fork (leaf 35738356211743) (leaf 18144022437911)) (.fork (leaf 58186665) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4424089)) (leaf 67627683438675)) (.fork (leaf 911196409186092210184164016208) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4243805)) (leaf 124801348558915)) (.fork (leaf 86322065793051) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 693292363247137775041065943048)) (leaf 85218258313243)) (.fork (leaf 140204578824383) (leaf 140203907735759))) (.fork (.fork (leaf 4473237) (leaf 53746059)) (.fork (leaf 98) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 5218508)) (leaf 4587989)) (.fork (leaf 44535388905489) (leaf 4243789))) (.fork (.fork (.fork (leaf 4563499) (leaf 137997098901595)) (leaf 970605442699177659059233914888)) (.fork (leaf 4555201) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1109271653573455062323789299776)) (leaf 4210959)) (.fork (leaf 54428443107331) (leaf 4555189))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 54431396159491)) (.fork (leaf 1010224360840251973481320841240) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 105014032031887)) (leaf 4358525)) (.fork (leaf 99516339658901) (leaf 4456897))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 33538661785629)) (leaf 122606218076311)) (.fork (leaf 57449295) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4366867)) (leaf 112713566560333)) (.fork (leaf 76425118900227) (leaf 123708011454621))) (.fork (.fork (leaf 58384665) (leaf 4243715)) (.fork (leaf 129208120270947) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 447939044063)) (leaf 4325661)) (.fork (leaf 64328477483107) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 1129071441495734758279226654792)) (leaf 792339655980340863884071403552)) (.fork (leaf 35738356211759) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4440501)) (leaf 990414901474535384244131266576)) (.fork (leaf 123709085556881) (leaf 5014111))) (.fork (.fork (leaf 31339772813353) (leaf 18143888220177)) (.fork (leaf 4505993) (leaf 70926084202577))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 58219437)) (leaf 138004616012003)) (.fork (leaf 45636067449) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4456849)) (leaf 15976151900248694787)) (.fork (leaf 138004481663099) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 69827109511223)) (leaf 54122937)) (.fork (leaf 583) (leaf 226))) (.fork (.fork (leaf 4358513) (leaf 4391243)) (.fork (leaf 35736342749201) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4522453)) (leaf 58006419)) (.fork (leaf 124802288099427) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4292893) (leaf 4374849)) (leaf 455590388467)) (.fork (leaf 58384761) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4563499)) (leaf 70927023743073)) (.fork (leaf 641) (leaf 4260119))) (.fork (.fork (leaf 134702591025205) (leaf 52228882915351)) (.fork (leaf 66526426767385) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 53328528744465)) (leaf 72022507970563)) (.fork (leaf 4522451) (leaf 39192829977))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 85218258296859)) (leaf 41877512257)) (.fork (leaf 970605443289509498214958530568) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 812149115899509319876720754696)) (leaf 103915996749877)) (.fork (leaf 68727597867061) (leaf 43354087511))) (.fork (.fork (leaf 54663675) (leaf 681)) (.fork (leaf 1015176725534081272640691126410) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 87421577420827)) (leaf 106114751766673)) (.fork (leaf 575) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 42145980485) (leaf 141303419248833)) (leaf 87421577486363)) (.fork (leaf 136905372803273) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 97318389293101)) (leaf 30238650343447)) (.fork (leaf 4243811) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4440533) (leaf 69825498701855)) (.fork (leaf 457066963705) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4260159)) (leaf 851768033450251791294591041608)) (.fork (leaf 66526426865689) (leaf 470624609051))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 47832447000599)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 66524279119897)) (leaf 871577492225609516479488393296)) (.fork (leaf 136901614297269) (leaf 4243755))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 106113677893785)) (.fork (leaf 70926889607285) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4489713)) (leaf 1084509830362490931464203714614)) (.fork (leaf 457201197817) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 58384681) (leaf 1158785629363652716749034913876)) (leaf 470758843163)) (.fork (leaf 593) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 55040553)) (leaf 53942691)) (.fork (leaf 132503030833297) (leaf 4334095))) (.fork (.fork (leaf 136905372803241) (leaf 58384727)) (.fork (leaf 4407759) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 62126769446957)) (leaf 629)) (.fork (leaf 139103322218653) (leaf 4522489))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4473333)) (leaf 4506089)) (.fork (leaf 123709622493385) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 124806046703747)) (leaf 4424093)) (.fork (leaf 1188499817268455153417153937504) (leaf 99513654517813))) (.fork (.fork (leaf 4243837) (leaf 57731139051561)) (.fork (leaf 137997233119347) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4440571)) (leaf 45631544647683)) (.fork (leaf 4292907) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 57285435) (leaf 140200551833759)) (leaf 4301323)) (.fork (leaf 1059748007188411278803332268172) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 35736342732825)) (leaf 250)) (.fork (leaf 1158785629363652716749034520660) (leaf 476665144109))) (.fork (.fork (leaf 57465681) (leaf 467805692693)) (.fork (leaf 138005018599603) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 15971647750865510403)) (leaf 1188499817268446144018875940960)) (.fork (leaf 58022805) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4473257)) (leaf 85221614641283)) (.fork (leaf 4522421) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 53598585) (leaf 53332555702301)) (leaf 473980461859)) (.fork (leaf 56908557) (leaf 124808731320451))) (.fork (.fork (leaf 21441483431939) (leaf 47245819920)) (.fork (leaf 4309253) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1257824460501553204927940493436)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 29139004465157)) (leaf 69827243728959)) (.fork (leaf 4497955) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 577)) (leaf 66526426882133)) (.fork (leaf 1005271995260933923337441165334) (leaf 72020360470531))) (.fork (.fork (leaf 49796268086) (leaf 68725718491165)) (.fork (leaf 4309361) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 625)) (leaf 114912724066449)) (.fork (leaf 140204578660475) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4588009) (leaf 7129)) (leaf 4522389)) (.fork (leaf 35737953558581) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 62125695688749)) (leaf 4571537)) (.fork (leaf 110511187435657) (leaf 55810695))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1010224360840251973481186525208)) (.fork (leaf 4587977) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4211019)) (leaf 4530727)) (.fork (leaf 106113677861009) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1228113899115955198962762645616)) (leaf 4227357)) (.fork (leaf 85214231748619) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 72018481422339)) (leaf 4571547)) (.fork (leaf 464449839883) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 14844413698051)) (.fork (leaf 54494462076) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 673482905652448238364382052364)) (leaf 122608365592731)) (.fork (leaf 4571549) (leaf 4391245))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 138003542139035)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 43433863536647)) (leaf 56138415)) (.fork (leaf 85214097530891) (leaf 47782756376))) (.fork (.fork (leaf 42334217707533) (leaf 69827109511255)) (.fork (leaf 95111849811981) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 140202833862863)) (leaf 693292364427837485998026178568)) (.fork (leaf 4276505) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4260137) (leaf 58384705)) (leaf 4456945)) (.fork (leaf 4506001) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 133606435217507)) (leaf 653)) (.fork (leaf 4588017) (leaf 53188935))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 55024167)) (.fork (leaf 5014110) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 21442020302851)) (leaf 51944013910)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424081))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53975463)) (leaf 141304224751809)) (.fork (leaf 1267728283084202655529647472768) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 69823216607263)) (leaf 112707257376845)) (.fork (leaf 4260169) (leaf 51132995575837))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4235779)) (.fork (leaf 4210987) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 123709085556937)) (leaf 906244044492244896076461097006)) (.fork (leaf 127008828317795) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 56515293)) (leaf 54680061)) (.fork (leaf 141302345244833) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 121510330736797)) (leaf 4456953)) (.fork (leaf 58384693) (leaf 62127843418185))) (.fork (.fork (leaf 4424177) (leaf 112705109794829)) (.fork (leaf 29140078370853) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 70927023808609)) (leaf 673482905652376172523805573128)) (.fork (leaf 136905775308983) (leaf 4342033))) (.fork (.fork (.fork (leaf 122) (leaf 841863304062557166928214392852)) (leaf 4522391)) (.fork (leaf 55401045) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 123705863938201)) (leaf 53331750412365)) (.fork (leaf 1223161534422098876556561989742) (leaf 140204578791547))) (.fork (.fork (leaf 105014032031895) (leaf 46732801155093)) (.fork (leaf 4522397) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53286355050)) (leaf 4555181)) (.fork (leaf 70927023349823) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 737863646672391243276268879882)) (leaf 31339772813337)) (.fork (leaf 841863304062539150880236142612) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4522395)) (leaf 48933703852103)) (.fork (leaf 128106594902153) (leaf 55417431))) (.fork (.fork (leaf 138003407790235) (leaf 57731139264581)) (.fork (leaf 35737416605737) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 67627817787491)) (leaf 4522491)) (.fork (leaf 117111747322053) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 871577492225609516479219892256)) (leaf 121510062301261)) (.fork (leaf 121509793341517) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 1010224360840251973481320742936)) (leaf 123709890928845)) (.fork (leaf 4210951) (leaf 29140078338053))) (.fork (.fork (leaf 123709085573265) (leaf 124805778268291)) (.fork (leaf 46732801122309) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 46574649350)) (leaf 4456961)) (.fork (leaf 4440475) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 435992208065) (leaf 89619258433539)) (leaf 125909315919971)) (.fork (leaf 871577492225609516479488393248) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 117110136348821)) (leaf 42336097181701)) (.fork (leaf 129207986053219) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 53017886822) (leaf 139103053717709)) (.fork (leaf 4456887) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 445120127705)) (leaf 4358529)) (.fork (leaf 35737416622125) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4374827) (leaf 49259331630)) (leaf 70927023808625)) (.fork (leaf 114912858284177) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53762445)) (leaf 69823350956087)) (.fork (leaf 112711552868493) (leaf 4211027))) (.fork (.fork (leaf 53205321) (leaf 136903761928345)) (.fork (leaf 139103322218701) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 97318390276241)) (leaf 35737953542169)) (.fork (leaf 647) (leaf 4571545))) (.fork (.fork (.fork (leaf 4489723) (leaf 110512261243017)) (leaf 67626341195803)) (.fork (leaf 121506572230797) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 137996964618331)) (leaf 861672762837928402911926845468)) (.fork (leaf 99509359501333) (leaf 57252663))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4325717)) (.fork (leaf 53331750395977) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 128107668906181)) (leaf 436126442177)) (.fork (leaf 53330676293663) (leaf 58384765))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 473711993635)) (leaf 673482905652448238364382052360)) (.fork (leaf 69826572574767) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4268551)) (leaf 53332287332425)) (.fork (leaf 931005867408065628105368862776) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 51407077454) (leaf 43085619283)) (.fork (leaf 1247920940039705215139034103928) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4342039)) (leaf 4260161)) (.fork (leaf 1247920940039705221736103870584) (leaf 44025258081))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1188490447982663666200514658400)) (leaf 72018749874179)) (.fork (leaf 52883652708) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 132507192107217)) (leaf 139105067163771)) (.fork (leaf 52212482138) (leaf 4260121))) (.fork (.fork (leaf 123709622493337) (leaf 141304358969537)) (.fork (leaf 57645927) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 649)) (leaf 931005867666333555936184696888)) (.fork (leaf 4489725) (leaf 4505999))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 827006209390692394298373619726)) (.fork (leaf 615) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 4465183)) (leaf 4440493)) (.fork (leaf 4424129) (leaf 116008879808643))) (.fork (.fork (leaf 62125695672361) (leaf 4374825)) (.fork (leaf 123710025179351) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26344c889930cf12dbe59989471496291c10a81510c622cea5b8cb5f139e27344e38b71139a271c5b4823515062a1c5b7859096e324245428a8b046a1644322809096df262432281ef16db23bc5b5c51512412da65af82f101221b3432285150b2224845468b6783de26225b2c8870b1208e24c4c8b9131225fc4c0882f087a01841f8498996621f8c05e870900c220bc4c4843c96c72ccc4a3821502a218c45a04a65846a2a0c2c84a698bc62d7e0da8a638ede07bc45c8b6114c626044c48b5e94c7298c12e86970ede0b240f7890900c229a421e4a63817a0fc43f18b3112fe20bc5318a65087a24242d882c90d2d2d864c1898b16bf24f4598882f16bb1c243f14b5b84f60ce41df4b5988d21c4a5abc987131a19e25aac3b505e2035c35a89410a6e029444d80b70fad2d363f6855510aa1c4c5a64b53930e263449e8b31105e010c3f1870916a30e0c21e4b4f82760fe42dd8469169b0cfc56f81ae969707c40224b49916a2d125a3c5ad168b1acc1cb4b43968627044e48235150a24225a1c59115062a2c11a89c312112d065868b13167f0e9c52186c2967b29145248b3b874e2c2c3614b3996722bb44074b39850a29144078b0f074d2cde46e8b3590e62cce4a382e0966318942984b2f8c6612ea596c2e309752cae3c884ba9653122425d4b2782a612ea592c87509752c8e2b684ba96431af425d4b1f8a0612ea58ec1d709752c6e25d837302ed2c6625d88a902ed2c5e25d824702ed2c5625d86f702ed2c4e25d83e502ed2c4625d87cf02ed2c3e25d84bf02ed2c3625d817b02ed2c2e25d831102ed2c2625d83bb0de52c1e25d80930de52c1625d88f50de52c0e25d85e90de52c06294859c95ff0d842ce4afd8076167257dc6f30c3a12ea57cc6f305b212ea57bc6f30efe12ea57ac6f308e612ea579c6f306060f8a578c6f309620f8a577c6f302d20f8a576c6f3112e0f8a575c6f30b2a0f8a574c6f3046e0f8a573c6f30dd20f8a572c6f307a60f8a571c6f301460f8a570c6f3055e0f8a56fc6f30eb60f8a56ec4bb031e02b256dc4bb063a02b256cc4bb002602b256bc4bb12ce02b256ac6f30df60c32569c6f307da0c32568c6f301660c32567c8d10b392b3614d859c95971d2c2ce4ac988561672563c1030b392b1640f859c958714742ce4ac18676167255fc59d004e091255ec59d089a091255dc59d023a091255cc30d00fe1bca55bc30d11b61bca55ac30d0b9e1bca559c30d04f21bca558c46701592abe09c80ac955b214c0564aab8aa602b2554c1f701592a9e34e80ac954b0e240564aa380d202b2550c8c101592a7e2dc80ac953b0c7c0564a9b8c9e02b254cc2f901592a5e3db80ac952b0f2c0564a93815a240c3e54a91815a0a943e54a8f815a10e43e54a8d815a20ac3e54a8b815a14ac3e54a89815a070c3e54a87815a0d8c3e54a85815a00f43e54a83815a24d43e54a81815a1bfc1864a7f815a02d41864a7d815a1f641864a7b8c86167253cc2ef0b3929de3d0859c94eb0c3424c80ac94e70c3444080ac94e30c342bd80ac94df0c34084800094db0c34292800094d70c34337800094d30c341ae800094cf0c34497800094cb0c3430d800094c70c34169800094c310540bb4a5f81d205da52ec50702ed296e0d6817694b30af40bb4a57849a05da52ac3eb02ed294e0bb8975097529460bb86590975293e1828176949b05dc44f84ba949705dc11e84ba949305dc1ed84ba948f05dc48984ba948b05dc15a84ba948705dc3b084ba948305dc3b883e2947f05dc23183e2947b05dc42783e294770e441224a3980e2091251bc5c5048928d6138824494671c841224a318b1e0f8a517c23307c528b61f1852f0de528ae0e283e294530f8c2b186f2944f0f8c10586f2944b05dc08287ca944705dc41087ca944305dc28f87ca943f05dc0de87ca943b0f8c2c980009437254c1224a198282091250bc85b048928562ac8244942707fc1224a118d4a0912507c38f048928364638244941717041224a0984de0912503c71b0489281612280550b39280e12288ab0b3928062d0824493ff0914124859c93fb09141f3859c93f70914260859c93f309140be859c93ef0914053859c93eb0edc12249f3800217941f149f180020a4c1f149ef894a1f2a4f6c88d0f9527ae2c587ca93d308b43e549e78dba1f2a4f2c3c50f95278e04d87ca93c324043e549df8be21f2a4eec9310f95276e16a87ca93b31f2c35480ac93af1f2c03780ac93ab1f2c46480ac93a7170c3e549d18f961c7c05649cf8f96033c05649cd8f96138c05649cb8f960c9c05649c98f96005c05649c78f96252c05649c58f960b9c05649c38f961e5405649c18f96123405649bf8f9610ec00049bd8f96043400049bb8f9620b400049b98f9614b400049b7848a0b0c2ce49b5825209124d9c845048926c60f38244935f1a4412249ad86f209124d5c00111621f2a4d4c0010b4e1f2a4d3c00104aa1f2a4d2c13d0001268e42b8000934307ec000499f8d4200024cec001081a0c324cdc00101c20c324ccc00110060c324cbc00109fa0c324cac1a70001264e00080250619264600086050619263e000876306192636000844b0619262e000883906192626000853f0619261e00081d50619261600086870619260e0008371061926060008051061925fe00088a70619) (q (ReplayFast.packedGroup 6 0x17d41e684a9057e33245a64d0395d60fe467581ae9a0330b44bb4cff9456293c2fc853b030133f6251818299f730fc35c4cf98aba1c940ef4cc39986203a67bc92b110a11ea67ac47b19e731d42c64cf18fae1c0425a4b33810e0e9c59985d099df2ddc2544ced92be2c5459cc40b0d861e341d14b418906085413d86490672102c14283a30ad61e345a04cd9989215541fc82fb0bea0f3425482bf0fda336434f4cd3985a334a64cc4c91931325e0b68c96992b20cc64a4b37966e1612534c21114d12d3e59c8b4e96c72d8c2dd4ceb967211a2628cae315d6314259dc4831675335666a880099d323e44af828499b7336c4994ce78152000c213865a99cb0944285868e99c7300c5808c09100e31e413f8ce1860e141266fc78119bb109c0014cdb878e32444514cd996222c6458d83a7050a203c2b5866b0816257c47c4b5996722b8c5758b5899af1e641d54cd58d861e3435d4cd3947a28fc0024cd19122124415384e70c4201d2667cc2b15a933265248b11162e2c6c1d386c31992203a59ec483074615ac3c68b3c998f102c59dc3a30ad61e3459d4bd5984a19ca538ca7117a931266248285161a324c28d8cc7074d333636a873899532c64654828499971cc433e4cb58c7232d2664cc450a36331e2b583bf08161922662c66b0d3d330e1df851a98f731ec44d4cc19806201a5a8cbdf16a132fe08a804910dd32f6482893696c704ec59ccb3904522cde0118b3716c609ea65dc4230dcd32c6045879919621fd265cc6390d8d32de2ae8402996b086c02b4b3586722cd40434cb391161d1a658c55d10ca100c0938639195a086c1278056995f128c30f4cad92362d1c3034cab87aa04540244ca996222c6c1d38b5b901e2ccc5ad851a95ab2a0456a8adb160e05fa653c0c7112132965bd81c89947226c650c6b5014a14dc4a04c9f8e2612a259cc1bb02022ce41df4c9d83522b0264dcc3d07e932662cb8c97921a072c64ac629073229a2649caed101d32462518178991f0c1c40d4c8d884e03f2645cbdf02e53226349811301cd321e3eb81870e021f0a642ca5106e92da63f389fb04c52d7e5af8b690c8a242454585909907052c4f08208990331544844c7f8d6a1f5c4a080b70a6e226c0524c7d8a2a1b3411a4c7b816e1f5a62ecc5d12f531e6616824f10462f640914c7798da206a63ac313022620c25a8cbfb0f8d2d864c78b5116c131ce5e0825f0e3a0daa5a1c2f10c1a0d3428a88ef0d9a19145a14c7184b22d164098b4498df222c0c44c6d860e25ea635c73111e131a60c987eb11fe19f423d4c6786460e6a632c88b0625318e25184c698c31cc40d54c5f8cfa20c447f888b0fd60c4c0c98be30b193176183800c98b70c5c213800896db27044e18591121219145b64c5991de145262bc0d705e22d7c36686450a2a16444e48a671212262462ac92103dd29a62798a6903de314e5338a6b1311314619f81af10aa031a59cc80f15da2c3c58a8b39188a1b0c5218a49189d2ce6324840b042a15ac13d83391671313e1d382851666313613d8338989731143614c49842a09ec19c83bf06a6146c47c880f12be2c3c623c40b0ad60e9a622c9470c612cce5998150966b2cd40404b5f81222d7a531c81914c52d161068b44988701ec46a4c418b9609ca61fc727080d30f606987f6987713b40d04c398662007261bc9510c7d30d6176879e9867125c0ac4c3190fe15e2617c21f0d9530b61d8808e985723a42ef4c2985161cfa613c41d01e930961a2802c984724743044c21858a1daa60fc45b02553076423854a983707b434a4c1986fe017260bc0b90fbd3056266818c98270c6c0074c1192ca192a607c2f30f5930364438588981708ac36c4b49893a2d22604c15d1691301e2c08b48980b1b445a44c0396920e542ce4c01969201dc2ce4acf959e2d225ffc4e916912ff60ce8b4897f70cb45a44bf980322d225fbc94d16912fd631d8b4897e70bac5a44bf18f3a2d225f7c49516912fb60ab8b4897d7095c5a44b4796921c0c5a34be996921f745a34be79692132c5a34be59692062c5a34be396920c645a34be1969225845a34bdf96920e842ce4bdd8c4a01625edc8af16912f662d28b4897af094c5a44bd58c4a25525e9c6250a252f46312834a979f19945a34bcd86a22d1a5e5c035168d2f264928b46978f18445a34bc585962d1a5e1cb47003e091250dca1b168d2f065a3864104892efe4758b46977b17845a34bbb851a2d1a5dcc741168d2ede20f8b46976b03dc5a34bb3902a2d1a5d8c50f168d2ebe0d98b46975b0d1c5a34bab969219345a34ba996920bd45a34ba78f5e2d1a5d2cb4709422d225d1cb4702c22d225d0cb4711122d225cfcb470db62d225cecb4907862d1a5cdcb4701322d225cccb4711fa2d225cbcb47053e2d225cacb47125a2d225c9cb47044609125c8cb470d9e09124fac9f5168d2e3e5a3823116912e361e78b46971702745a34b89920e2d1a5c3c5f7168d2e161548b4697071d545a34b818c4a065a5bfc5dd0922139c35882070fea049c3cc88230756015a5becb5501f52dee1838474966f2cdc5998947004613ec13d8285042a05443188b3c96971c745a38a1b142e2d2a534ca6916be126c3d188ef012214544908b4296b30cfc5ac81ae96f3065457581f9035d2dde5758b758fda21540d74b73930e) (ReplayFast.packedGroup 6 0x374e60987a89ba330dc4a74dcf982203aa6e6cc110501372e61b819e9b9330dc2754dc7986e0cba6e2cc4105bd370e620862c9b83308c0394dbf9846232a6decc23040536ee5d587a69b7330f40604db7987a13526dacc4306ad36ce61b863c9b6330dc00d4daf981a08226d6cc230d5536ae61e870c945b28b43df4da9981a219a4cbc9970eed369e60684769b4b30342af4da3981a052a6d0ca530e65367e613857e9b3b309c1124d9b987a00da53ecc0d02d5362e5e08d8a95232b3c5484b43983a2d0a6a6cb751a992dae5648b6a9ae7286c6b94d5f982e357a676cbf719d9349e60e8d2696a3305c5a84b4b983a2d2a656cc2d195934de6208d369adf30446b74bdd94fa2f725c0cb91170132165e18c849a8731046a14d5d982235725a7cc2d0f9a2e9425e4b69987a2da269ccac51a7133665a78cd89ab335641b44d9998460e7c0b388ca9b2f2b3c5fb8a909b2b30f41664d93984e239c42081a50afd364609388650fe9363e21385669b1b30b444a83fd12ed362e60e8045041e14ca6c4cc390e45361e60c873c96ef2b343008a7916c935d660c841a9947328c347850b1ae9340e68182fb0bea0f3425482bf16362dda6c2c96d1b070c1c3644d818ff228246984d7f88ae1fd433a86b09afb02fc06580ea9af7309c06c4c9999321f5a4ccc2fb0799328e3eb8ca315253156310899180ea26362738d3f892217745aecb5d06ee34fa5aec34116ae29bc1284b418c922d042054b3196ba2cc24c9c993130e26344c88368969f29145268b4e94cb35e453285149af335e462a8999130235da6bcc98f1ab224226bbc93d131135d65b98a6f04a135666ac8d75015a21841864d759aea1f2c3cb80ac9aeb000443d830c9ab335646ba80010ae60c326bac7cb05d202b26acc0ad02860c325a9ca07182e27d44418baf0a71264e4c889931ab22d4a5abc99113262d5a6adcc3905421d343914d55988208fa5accc3911992a4660e858c9a77305c5ef8c0d1a761f025b3ca4d1496291c6a94cbb93062604311827d0402274a5b6cc430d4d2d8660882049ad328b45c88b9f1ad12d0e5e080d51412071a62bc0d705e20ed407d8c5705e20ed407d8b431092299c5358a6d16c229ac533898903de29b44e1890912420bc45b683b50a3232ea5b0c98916c2242411a81ef124217ac65d4a9381ae0bc41da80fb1526299c5488b669aaf0d7c1fa4cf394122f043c9835f0e1a071c679838696eb29bc5b9825116ea03c45238a4b0d8e355c5bb8d5516b1355e6ab863896ab2ad4559819b17fa12e264bc0b7192d352e5378b7304a229ac533898914da142c6a5868f0dfa2d5456480fb1ab617ea56acc2b0fa22b526b9c9d5038135c656b8add0e8935be3578be3119d35b660980309ad7289450f8a37095e11926b4c7bf173a06145c0848504d1359e46f8689140135960328d638a761112668c4450a761d626accd5910912de640e876907252cee5898b3d050a29bc5b9825114ce2c545b88b3b0d1e102c285895f011623e43cc8b790fea22443588c518ea624da59eca6f16e6094458b8b15144e293459e880f057e1f5c2058c990c920ddc1df83410a3617746288cd096e32dc43eb8ca301ad358635887f49abf27d40e64d4d977a2ee418086fd1086353259acb3505092de65bc866b101d2cee5238a4b1675357620b8b9d0bb134e660b8d3894cb27144e58a6501ae1ad44a08537014a226c05b87d69ab700bc22f812f16c235661a689089aaf100c254855d0bea0d926aaca271aa731246a8cb5b18952dd65378aeb16e6340c12882fb01e21b1c31c84030aba0d942fa83cd09520afc58d8b7496832cf45a04d4f8d360d9a6a6ca69128214dc052889b016e1f5a6a5ca6f1a7e09446a4c50b03c9351e4a086b49a8b28b460b8b911286045c46f87ef0caa2e045d287be995732ac2b24a6585e223bc366864514c931365678c1d0f792dbe5268b6f189a0a125b5cacf183a03fc4494a9195262a445478a8905e22d0c5b68849046a2d843668b6b1211350e0268b9f0f15350660680f30e161e0a651c0b7194534fe64c87d696bf109c18b4c5781ae2d0c4248a6714d629b45b08c5713ae2d7a69ec9af0b661e0a69dcc5d0f8d34e63b68b509a6f0f7c5f288a09a6b305c3b682991a5d34c660e8bc11a6134ce39a85a301d534c63f28bb70a6534be5ef87c718ba2d92637c31318de2d92665cccb03552d163828b449a5b3034505850d029534ae42186fc9a5308542e84d27959e163408787bc9a4b2b3c1c6878502c9348e60e8acf0f7a0cdc2564d21860e1f125adcb0b16262c541d38b5b0509347e4c3898117a934761b38cf38d360ab2647cc8f0f8933de4428c1d159e24ac6798cf69a370f542214cc9991a0022644cc8917d533d660e8acf08da0fbc67a4c939926290c6244b1998da072258dcb1b101e2c6428d8cc9077d32fe1ea8cbf0601341e60c8d069a33218c68bc3230119332658b8cc8988b2f6441185c6999333245218a450d860a146228ca98672085413d4cc9999232a268ac8231961344e5e68976967f102c1d1856b0f1a2cfa688c81d0e9a233a687c66b03f1343635880d0969b2d342544d0b84fa001c5274d098fda12a2676cacf19d9341e3b4873c99db307428c87bc99272d041df83530a3623e4649880f19da0a12682cc2d061d2d3e5138b4f05f6))) (q (ReplayFast.packedGroup 6 0x32066408c529e4731644e689c71c2a3c8678d8ec69e3f2fd476a4f1d826a27fc4284f1b950631f278cc9d1139e19e2542ca4b148e120c6634a87950e2a146408d7697bf1cac4e68ec51a8a273c72d8c5299b7308c5ef8cda98d327546008c689663010c21e882f121217ec11087430cc22cc262fcc1d159e317a673c54d181a28546988d1d0f0534be5628c171a5d2d566208bfd180a2164563819b19ce2d5267bcacb186e33da78bc043087a20bc2fd802f16612de66088bf116f134d65628bfb1a693c565e08c1d066614ca660ca51022623846604dbb96060c1c4ad8dba93ef27dc050816f121d2e565ca88d30a421862789c9f711a622744874df193aa13141338df09e2327dc2eb83d7121d3c3e5ca854506b21862786c9f70a8a1bac4874f0b94a21cc42088cc09e13275439887eb1be128b65c9818514593c1e5c9817514593c164fb823b121d3c0e52880e519813c06528827f19813bfe528808319813bf652885d5198137fe57a87511bfd3bee4ea84db1be13be64ea87111be13bde4ea80c51be13bd64ea83f71be135ae35b89b31ad5349660e87491a49338e52885af19c529fe53f8c0f050d3bce53f8c0f01dd33ee5828cfa95a32c1461f814e9843308456882189de330ec21b4eef93ea305c3404eed93ea305c4a14c73942e307463949a99352302c1d64bd5944a2f52775ca1f1866127a774cc1b00f926ee60789bb0fa93b9e5e08c1d0cf53b965e08c1d00893b8e5e08c1d06d53b864fa8c1712853b7e4fa8c170a713b765e08c1d038d30565e08c1d0a6527c64f88c1509e930ae6158adb09853b6e60e8acf09593b6660e8acf11253b5e60e8acf02c92bde61d8af705ed29ce6058a7310d93b565ef8c170f8d322e60b8c8a937f2f7c60b88a295bb305c5ef8240984b305c5ef84b895a72b4c6128add0dbd287650e8c2b137e2452538c9b7084e13c45384bdd971e0c1c0f18bdc9913010c21e882f0c1a3222769cb8f0e621a345ee4ed1971e151c5ee4a69982e2b1c5aa4d1f944a347a64bc7d7192e061a68dc96f0602346c5344d4792de346c6a34c9592de029464a4ecf860229a405285369d9b061c3ed87c29d9708d4373857d0845298e11a86e70d9a298a764c2350afa03ea654cca90509266619f80290e261ee25b1c33f057e2d8c4cc4c9f993e0cfa653cca7067d264615f84571322241401f4c99857e0fe44cc4cbd997a0afa62acc55054e0afa69fc12703be34fc43280d0931b263410381269a1b077c6868d3e9a93094437e8d49193132e61288cb901e13b1e2c880d70c893b16010859099ab33541d34d299a52021a761c67508ad335e02b8cd716b9343e4078d0f035d2cde4078739166e146a662ccc5101d3b0642a81ae99d733ac0d74ebf80520fe43284ebd80521fb43dc4a018d36150c5004b818d360fec5c04ebb8d360e1a75cc69b0eb928ae29d85f914553ade29d80c917013ad629d81d09d6714ec10b4eb18a760772560c113081e2b02757c11312f13ab621380e315813aae21380c29d53109c2ad4ea7884e1ec2752c42706513a8e213867e9d43109c1d94e9f884e0ee25f5c30700b62faa74ec3070df13a6e0508121140135ce05082a31ae53a66050826917013a5e050890a9d2b02842ff4a4f91a61f4c5274e9391a6027c5154e9191a620f45004c8591a6114c6424e8f91a611ba746c8d303e53a2e46985fc9d13234c1584e87898a07a45f54e85898a1cbc5604a95898a129c54a4e83898a21f258ec3230a822c72740c3230dca2a5273fc323090139f619180ae9cf70c8c1d44e798bae1d5c51549d38bae08044e949978bae0b3c4cb4e778bae209a73ac5d7092539ce2eb86ee9ce3175c22e4e6f8bae1732736c545055628aa5d3c54500222e9a4cac5450ba62652735c54503b63212734c545104a35ca733c5450fde2e02732c54512c5398e2a286f49cc315143094e5f8dce08841484e5d8dce0ed42114e5b921217ec1a6812e9cb31cc441d8b1c9caf1cc44598bea9cab1cc427f8ac09ca71cc41178a949ca31cc41f44da192fa3682727c767190939360928c849c97197c6424e498162293a723c3d11455391615b8ba69c8707645004e418892280271fc10b1ae538f62198d729c771d3c6b94e398a4e35ca71bc53d1ae538d642e89d29c6711c44e94e318e2a2e02717c4dd170138b60278b809c57047c58e4e2985722c72713c44f163938962d48bea9c470dec5f54e21900a2b026fdc9291bf5387e4478a949c3b1eac47c4e1b832a224270cc7990115385e3ed84b49c2b035c1784d45876a03ea534c94114d12cc622f8b3099132124598c383166130b66168c89024535a66b48d4499eb30dc67a4d11982234426c6cbc91b1934ce6088d329a7b303469e4c83981a320a622cc111889344e6168d12985f30bc2804e13985a0012708cc3d124d383e61e86689c1b30f430a4e0b986e011a704cc3705b5309e613872c9c0f30444714e059826191a701cc0d0965380660688989bff28144144dfd986211aa6fdc9d70ee937e66068782983330644084df798221cd26facc4108fd37ce61684509be330040c94def985a1d926f6cc2d024537ae61682ba9bd330dc3134de7986e1e1a6f2cc110725378e61b847a9bc330dc49f4ddf9822171a6eecc411289376e60c812c9bb331042cc4dd7988202a26eacc1312b9) (q (ReplayFast.packedGroup 6 0x418e6648d94a0c31d3467b505f8c6a313a82eca1f144a07d25cccb9b173239027e3cb411f8e313a82dcbb51dc941663b68d3aa0af2b5c56c8e08a0ab3c4c7485053880a36ca6b9c9b514123b947718b9f173a03546b98e391a16393e51d8e4ea0a3310c2008d9503363cca7b1cf631c75413e6638a1717823a2c746903b1dc636e45cd88091d2141365db8c14a09710647a850498dae2e2c7345047918a216459f504597423a42821c8c510b23eba820cc5d1da940fe3b68d2e998f120c0cc8793198d39ae2f68e6a9f2728ec7c9503d8eda3c9281dc483142e3b946c58199198d2d3e38b8895169d40e60cc87931a15337e79c8cdf16a140de1358f7ca06b29dc69a503399520b942708f30a0632f5c1508c68a05f283c5da8d8aa05b33ac2ed8998a0571c1c53d8c68a05332a409f806d1f75409e5f18f08a04b32a42df85571f75408e5c18e36a04333e466b501f96f63ce280ecc051e15406e5f28a90a0333c245ed8d90a02f37c420950158e7636a2809c5ed147625248095011a02232a2809cbc51c95404613681fd1f75403e8078ca8a00340046434feb936a3faa807c859118a3eea806cc751bcd368646b837d1b41344e44a8d1298bf317c6f15007a00e32a26d2c73b1b49402e67e8df117c62a42804ca3301da326a803c38d08da3eea802c9b1042636ba801cbf5152140065a98cbe9fff282c7fec0f31bf13fee04b8a351c9529865c18fb714c22d047fcc71d199929865db8b83138223ec4da8e3b1ae639a47458a6111a611e2530c07906861afc7f68ee71b66371c6e68a6109ee3fe44b58ee89ff330d451081ea9fef2f146fa4ff589160c947d74ff380da04fc1688fbc9fe3044474585c91ba236cc2d585ed1a153fbe50b871d1dc93fb65048bb71dc9375609f8e589a47348c6ea4feb97161b5c71b4fe98a1a34f27efc68503a63f7a7f3cb831f6d3f965c28fe393662ba27f0c1631ab93f7e6d289e71ab93f765c38f7c9fb703fc79b4fd9976e39727ebc1991f5d3f565ce8e2c9fa73a2c4e38b83176e39a47728d8b14ae293a7e8cb67163632f26d3ce19197a35824fcc6711b7136966d289f91b4d3f3e70c8d61197a3f365888b17167d3f2e2c38fc49f930f047e3cbcd1c953f165c189b51c6d27ee51d8e4a93df245c7d889ef1d8a31f44fd8ee31dce27e45ce8e369f873b945078cf1197d3ed648b8b1716223ec47da4fc1962e2c447dfcca91f773eec6274fbd966634a47ddca4318953ee64ab8ecb1cba27047624fb7936a23ec71b4fb593f63b8c77389f9173a23ec71b49fb9f62229448b89b511f638dc6d88ba5173a29847728c4b13f63e4c6234c73881231ca7d9ca090ff23b8a4f7cfb1114a245c6d885ab13de312c7718ee7188e27ec5cf8e4a9f6313841728faf9896311a7d6c11b1ac63e9c3ac8ee49f5719c464d4fa98fe6336a7d3c48309c20b946634f179e1612dc6eb4e5b9cb6260c4c5898f1e2d3e965c28ae89f47289c7d0cceb13313e7e5138f9d99d6327a577ca0b01e636a2687ca13074a36da574c4af1c59386e70d8ae915de343a7cdc7e5176e3b947ccce071d661d627cbcadf193d3e565c38df69f2717b42708e4a94c72ff46124ddb92b2376a543ce5d150e298a7c8cae719d53e3e1998edc96432c845958e089f1b2cbc5918e089f172a3c58e4c8f9bae323c6ca4f899582062278dce151af2316472e8ec711763c6a6a8c793033235427c3ccd71ac217d465e8365194632dc65a4b5d935a25a46414b7f96fe2d727c2cce91989384e5e68e129f071d340df8f819b22335a7bfc5ab1b8d3df65db8dce9ef72ed476f4f79987230927bbc15b1dbd3dd655a8a6711da197476a8c25051e2f4a7b9ca7b1e113dc66368e2096f30a8449d80dd04da3d6468b886302e22de45a38d549edf395c25b8d549e43385462c83f3070a3c827b6c3f3070a3dae7628c7c9ed335144ab8ec513823b2262acc5118aa358470c8ca29ecf20347834f65922e28ec2f684611c962e7c7724f638b0e32127b0cc7b1d9d3d7e5e78f069ebb26cc5c68e2c9a0717d46818b6719dd3d6e7608ca69eb32ae455a80dd1ae93d5e1928e4a9eab00cc6384b3f89062cfa7a9caeb15c6289c7a8cec1194d3d3e6238a4918953d367a18f47143a2d9c65e4f49950631646408c7b1cba328405f8ec6943b2bac6758ebe9c27384c68983dd14392a167918a851e9232fa7a5caf1198631ec5a08ecf1e93046c5a94c819c2a31ec6504d7994ce35e46408983131632227a3cebd15d63b025adcaf315e22d6c661801516693d1670d8aeb15e2343a7a1cb7314ce314462a8d6116e2386479d4b3b95e62bac578891716762cf462a8e1b1e8633a46874f43922e120c74b8c471a5200545e28e4e9e8300cc5a24b0795d62bc470d8a851a1d30ae5838c2a950b2a145268a4b148e38746748b0d1626335279fcf2b12ae273c4e689c71902372672e8ecb15063b126e5ca1f1442372c3318dc89e7b289450f8a3708c93c8e4e78f2319013cee5378ce49e732f5c6ef4f319e62313a79bc9c71e56273c4e68ec518fa320279aca4b148e3cce6948b331e632c2c6254f2f88021c7459a8ccc990329b46404f2d9e46328463d8b751a553cae3958cab1e532dd42a48cf09e4f273c4e38b7518a6152472d8cf11d9232ac39589569e4b2f5c5628a7b16a234d432e854f1e11) (ReplayFast.packedGroup 6 0x37b2885cb85136616cc716870f1c6d2e9e5088b5c96d32b1407f8bf51a4d43963248cc2a13732fc5fd903ea08335846288f4515e63f447a98ce9167e1f2415990411fea3d1a6d2cb750a9235846788cab0e5631447a28af31fa23d4c6748b3f0d0a35e42fa8365185236946148a0b1ac231447a28af31ea633a459f87c90d0a20dc08c847d21363d1c6668cf913fe43926d2cf871b4a30a45058d6118a23d145798f5319d22cfc3e4868516e6266c5758ae3210a2da47a38ba70f1227fc7d54da5999a1d7c16e8f4719f23a3c6d24fab9f5633e2664ccc91c213a3e38586991ed533fe1418f5096d3282c59f87c90c5e3fd46db8b69146a28cc1af8cfe9b3f2ebc6cf4b6d853206e479b4d6d9ada2db47478424a01338646b08c51196e30a4300862b088e333467c8cb5141a19c4804510995fe3fcc883ce550a2e3652882c15b21123bba821ca4b148e410a881cc0117ae29ec861510187de4072815cbd7205543fe5058d6118a230a45d38daf08c23d1a664ccc91db5367e4418d5ea08317d41b28c290c56111c67c8f870ce20e945b4509b941630a423e909aa1cb3fd44fc4e7b9cf6345c8724ff9888e29e45798b07122e2dbc55a8ff9208234bc5508f36a0af2bac55a8ae3001233f466e8ea9088230946cf90569e4f02fc0318f6a972b3b145c18c7c93773b1445d8c7c9d872acc55b8c031602395285ccc0115662adc58090c51d5a2d1c77e50519496291c461871d1b9633346148aff217241427fccc0114f23d145598ab5156e182c2238ed51a5e197460983bd1caa3fb47a38aff1ff13e5638b8f94a1c30ccc870504d94122edc5e08b85122e074c7918ca1139a2e444c1897f1b9e381c87d904d1fda42bc6188c0f1d8626ec60d8c43190e20fc5f78d87172a345c722817117560e7479a82771aa93f6e04a8fda97bf29b45ef8a831e4d43f66068b7515e62bc4609854d109634ac7a68bf51eea3c7c00490659522349c8324f1f956a33748138f1ea1f7373c4568e06a1f32eec7708ec11462329a852c333214a3c52668ca0706662d4c6688edca1ef29ec383901f97ae407c77b49fd940e3b825d3cc290f12426a749cbbb140e2e145c88987130a260c4bf81d30236381c6e78ee116a622b44dd883f0d163a4c5ca8e6d14622e9c4fe8e2ca1eb427c65e8c7f152529062208de29f5330c446180cb1f0e263412784470c163ea24d6ca0b135a03cc2688df89ffb282c4d68ffc9a47348c6264a3d947a29045d350f398062c047564cd599aa1afa820ca79088e182c8208a7c99ab22ec57889c718aa074c43c8b411fa6330c7a94e1d97620bf47034f1f956a299c66e8ea117a63c7a813cbf5204d3c3e7878ba698932d0424183531986312470e8b0f162a292466a4c938906324a878d0b91c2143be5038bbb1eed376e5d882fd1bb52d9638383bd16c9409e8138f1e9dab3b54813c28f18492d965b28d2f204e25ca876cbeb1ded439e22390e69be329ec6008af315662bc455b8bdb116e43046f890c51a4e38a2875cc5f0c2e34a2874caf31e8a3d4c6748c0115722acc55a8ed51a5e197454b83bd1cae3d1c065806b131a301c69450e797ea182c69750e59aea361c0448a7e9cdb3b845178e6ca1c7373c70388ad1375438666680cd1db9437e5d884ab1c0d437607987f919cd436e53d8bdb116e3c2286cc7e509563e665db8f991829435e4e08c7b1af232847638c58a1ab29e4159858316c9434e5038aeb15c62ed48448ee0a1a329e411390cb16be2fdc0048c4ca19f311c00a8d28a19b272485f50cb888e2d924c9ce5f13263394864cd7919023972863caf315662bc455b8bf7159e42ec5eb8a7b0bd6430469390c51c5237c47aa8e84a18b29ec1c08b0121872b0477c50c194f62acc55b8acf0012194c7568f551e112c266a28c8116e63392581cb031612388a835caff20d5427653d88f70e0e20dc84e50bf98f642f66508ec6a17731fc85350b99caa145a57acca314da29ac32e8cdd1ca623dc5eb8a7b0e0e3bd257dcafb15ea395285bc91f1e3d42d65ec81bf1bbd42ce57f82dd1b2942c62868df89f4f3d145798af11682330c7a98f471f4e33a2857cbad1e29341e55c8ab51a0d367e495861716b137a66f382951bd130d665e8c3501f2144468689910e7609d40f08d9e9d7b3af42aa8ec115be2662856ca3d148239125adcaf119862bcc6548b3516b60554625502d95d62bc45718f4719862d0408d902d1dc142ae55c8ab518360ccc64b876917e2361a854cecb1af1429e70a8c7d1af141665fd9058a14b198c76e50a39caa194a850cb7d16ae339284fcc7f1e4537265418c7b1d92264c6724f2b9e56255c4e689c71b913d760058f5ca13b30dc3a68bd718d1426e67c90998e76368a84bcb41023630e41958ee1177a2cd284ac737212728e47835091853a38da847c4411c1142366ab8d0aa11728e47af50898bb63d42843c5c91b6540268048f5098df2b246cb82c718dd42160768f50a1072e1473350818bb635a283fcd911c3141f68258db6a0f72eec50983a51dc141e65df830b03a623941c58df5174a373a83bcbbb1dbd41d65de86c11dc141ce0358dcea0e32b2c5488d27027e2cfa837cb811c7941b624583251a15418e5658bf509ca418c548506b823213946ca506989160d7c6dc50678b7a21dc6e8506588da3962554caa91a21)))) (q (q (ReplayFast.packedGroup 6 0x3d145798af12222320c6a08f87029a333459b8f531e8e401c84e4d1d9d8e31ec65051239a92448c6bc8c591a3a3b1c63d8ca0a2473d848918c7b1941448e5fd8a0b18aa35e462c8ec71e4239bc3fc86850cee448c7458f871dc6247c87b8fa69ad326cc7a28b7313362bac571868500822d046248ccd1ea628dc8258a2b062a35a27d2cc7118aa3d145ba854914d6299c4c48d7915e629b47d28e191ac23f4465e8f5315122a3c5888b17152633a46788b3f19561a143958f691cb6442c63e8ec5135a351a7d2cfa5182231547a28a6b14ce26245b9899b15e629b46728c351d6e2a0c8508e5b1722352473a8e171a8d39d6853910b0b6631ec5a08c4920de39d47678f53140628645fa8f1f19d2333400490709d6f29ac533898914da260461a8b731f4a266c5c88d4916e633946518c111af2316486b90bb14f63adc7b08ba7217d30d65b98ce514d6299c4c48a6d186a2a0c850912f1cb616cc8538c7b194130d65358a67131229b44c08b73186a2dcc6728ca31f4a30446bc8c5921ae42ec53d8eb71ec238d463d84d1217930d66a4854d18693ade5798af117ea2b0c7ba8ec31e3e389c0048d269f4b2e144d98c551e8a29ac533898915e629b46098fa516ea152475b8c13170a26cc62a8f4516ea15245358a6713122bcc53690051c3235847e88cbd1ea62a245478b11162e33a46788b3f19561a14716872b12d23da465d8e5aa00b304c5b9912f200a304c5b98ce51c6a2ad47b08bf515863b546bc8b7319ca304c71a8f6118222b0c5fa8f75159e328c62c8a6b14ce262455c8a6d15662adc7298b0914f62a5c3698e5b1d86395457d8e57140a2bfc5d58eb114a631547a289ad0d0a19dc49c8b4118922cf45278ccd1e8e0c947355005986a352275bceb71c32358465e8a9319e2351a75bcb7319ca261a7d2cf87095e3e9475b8b4118923d4c674900516ea15246788cab0e562dcc5be8ce51c32358465e8a89151e3da2802ce5b200a280c5088a151432333457f8fcf18222dcc5368ab314d62adc6518ce51a9231ec7b08acf17ea328478f8f751caa2a6470f90a70e923af47a3511598f632524c0cb091cb52e465e08b8513662e444c08a15222a437c718498798f6325273acb8514222e9c4c38e749977282c6d74c35a25e2dcc6728d7918b229ac533898914da435c5848c350cee32ec7458d80986b396c4d68eb0a25f2dcc6728e1719561cac4ab8a6b14ce262453690a11cb6282c8974eb19d8e31ec6504e35970a260c4c08c5514d6299c4c48a6d140e2df472d906f130e26b47588e34930f1a144c38c491ea5380e53c84471c05445e5d690a4930b230c7be4a3d941228f46385121870a41ba709c3c11c25448e25789b3224619dc49c8e8b2242399a80dccfd20363c2a4c3c9b3130e26143118939222e399a88acb4513662e444c28981222938c65e08b4513662e444c28981170a38c488ac6230cee24e478891151d21447643884611b5d38c65c2854d1ce938fe57f8b58947b2ed45c48a1b13662e4445d8a3d1d62305471f88bd0e1e390c71889191d12447275ec06311f638fa871cbb3192d302e5c28e2ca00b26cc8024d1f986236ca74cc213136612bc74c86670be63adc02090991a3e119451c8a0b1b46302c19a805317ee427c62a90f5130e261454790e3192e158475e8e47186a334c6fd898d16f62f640df8de4a25f2a0c83790a71b923282891c9b3224544b651c8e40a25728248575129940e2ed4893c7f9182944966038deaa247084c6d75121973a305280aca0b01b640526b2cc17176a3f0a829ce6920a5438e4d984af223125fe62e8c8a9d63358c7598eb112fe2eec8714d0f946e284c1d28d0f1aca3b8288fc4e51915446688c8b52a10312bc5c289b3140e42047174b03970a26cc5814a3d855a3ae45a98a3ca23b2edc5078edea2372e146be8b8d0d7d3c3e51b85691b7139b62b48db693f3282461483d906de33346868a37207227e251ecb851722261c4c28983055a10fc75c8a3d1cda3c3a802c4af200a3adc020506f971226d48378daf1272399c3878e68a233399c08b506f971226d40c8896920dd445e18a8e7896933584628800b062a36446538b4918f139d65a289b312fe37e46d780db12d226a473a8e2ea1c72d4c87149f1906e279e3a688851bc134c63a68de09a2b38646c88cb71a2a32d286fcb4509a22f0450a8c831bf2135c4f690df1a61405e4388da8a103261c4c28e79095e26cc51c908098f329ec5eb88b7202e31e282ad0551c61437e08882ad1e2228026f6ca7b1bd92e364d9800b171a399a84cca0b01b6426287bc8f70e9a43da737c3f31ff938ae50587f907e6305268ecbb514161fe41f98c151a3a3ff26f6c98d16fe37b25aecb4513662e444c2898104ca2d7433b8f131d212c0e2578b8095f719746368cdd15f62c0c7154ba794222eec5a28b85136613445d384d114222eec5c2897f0c4619dc0208e6f1d123acc86f8ede974f37e45d389e7170215c470350dfa1be27c288ac2651ccd444e34289b51c6e1ed46d751119362084c641510f97ee349a886cdf913da30527a7cb5719ca2ebc5da8c971a9215846764a45948a3d3a6a8c1991aa2311a56acc4314f62c3c5288381166e3be40668793198230147994ded916e407a649c3f315dd31266248a45192539f64b98c610cae39f46f9cdf315aa) (q (ReplayFast.packedGroup 6 0x188c33b893918923d4c7e989d2933f37e44cf8f6d214e37246504f6d976e2e0c66a8e06a163270c85d4a879942429a71ecd7915063f544d88a651e8a2bcc3428677127201046a7848318923a247598f5318f633a465090a7138616cc5c186792092387471e898d192e30cc47d858717da15847a38c470e9211b46048ed70012194c7858abd16023c7c5a290ef1d9d2c267478cab0e563e945358a67131235e45ba8b7314da2c247e68f690d0a396c4d88af5150e42c46728e191ac232f45498f6d15e6358465e8c551fa23d4c7e08a9315ae26c48308d2d1a8d3db66958a151eda37e42868d46a1632c24888506197ee31547a28c2910e2084c0a68f471f0e41846664a879f4a3a3c655872b161229ac533898914da3da472d8fcd1af22dcc7dc8a8714163f3434289b116ea15246bc8cf119561cac8378ec518fa270c4e290b0950f2d145438ce51c32358465e8d4715252a1e5b98a8721ba29b45358a87140628447b08f1f1c3e31ec6508a92a1bb28546a48e1921ea35825aec9b10d0a2d7476290dd18f92bd66bc8a9d1d8a31f44e189c50cf12a764e489cb0cf12a1e4d88685217643762d98b831c6e06446d74b099f4a35e462c8a6b14ce26245b98a6d151232f46b08e1919ca2c2453290cd1cb619e486e8a87153a261c34289b118aa3d146968871042605347c38af513aa2a245788b371596431c6384af59ea63d1c63889d515122bcc863909d1596401c6664a9d9a92261c4d88685142a35e42868df91e4231ec6504a87a1ba245c3428a6b14ce26245368e8f19561cac4ab8a89197a358470c8b091cb626c45b98ce51af231644c98a871a922edc88690bea07328545da8f76a1bb29ac533898914da2a2465e8d611c322c2472d89b11f4a2dcc6728a651af23164866867918f6328476381b121ba40e44c385eb17ee35e462c8c7b19423b1c5798c551e8a31247a98ce9168226c46008ab3156e282c54e8a0b18aa275454486771d122bd46248b411e8a2bac5718ac31596332c7b04af5a18e31c254ecc831a8230a4109814d1e8e3e1c666874d15962a7281ccd49142a3c846fc86230cee3a2c4c38d7918f632847908c591d8e2bcc62a8f4518923d4c6748b41090644a47d98e2b1ec23e9c81c8bb9199a34a45348af518e143765358a67131229b47478cab0e56255c5448cbd1ac238645848e5b1f4a2dcc6728a651af23164866867918f6328476381b118aa31247a989b11336264c54384d102c635245e08bb7142a43746738b5d0812188c33b80411a163c447598a3b208a381a665cccd02b6412c7774e8f96ea1524678506f89a23ffa858c5b3216219e27e6cc551e8a2dcc5798c491ea633a47e68cbd1ac238646729111a1ae42ea543cfa518aa35e462c8b731512275465e8d611c32339453290cd190219e45438987136235e462c8a0b0a1a44443428df909a23b1c63d8ca0a2232b3c7a28d7918b22bcc55c8ab3090631247a98c7b19d2328476384d102c63ffc33b80411d123acc8778d5d1ec22b0c78f8bf500123dd48328f47019601ac4c68f831a5136963d28ede96bb13440d88df89f072f6c6038e22a0cb2a245798af10da641927d2cc551e8a2dd42a48a6b14ce26246bc8af314da3e947c18e191ac23f4487a8cbd1ea62a245478b11162e33a459f8cf10d0a32ac3958f691f72396c5ae8e191ac22dd42a48cbd19e22a4c6a38c71141638646b08b750a9232f46788cab0e562bcc62a8f451fa23d4c6748b11162e2cfc7ae86851f822b6c56c8ad7151e2a244d98d790bea0d9465b8da522223b1463e8b8920de2ba47478cb51a2a3d1c66589f096bb34ac8898c7d1d8a39bc5ae4f8396e633947c18d791f4a2dcc67289811faa29ac533898914da428472d8c7114162a0c6518b7319ca44845418cbd13662ad428c8c7b1942429c5c48e6702363d74574898d1f0e2dfc5ec8d19192e2d4c8914e67950631547a28cbd18f632848538a0b20de1a645c4851913662bcc2418c491ea63d1c6748e67213234343c480f919ee2fdc28c8acf15e62ae45598af117b2133c0df8de1088219f467e8e871a4a35a267bc98d001633dc5798c551e8a3d4c6748a8318f632848538a0b20de1a647a389dd17122fdc28c89b3001644647178b81192e39cc2cf87690ac2341c7098e991a2e311c7c3836d07de279a67bce2f17023d84739859f1586384c62383ef08da31d46cb51219a9244848538c7b19413e0e63d8c94a22728544d98b89070a444a888ca0b17ee26cc7a28d412222320c7a38f83029a33dc6664d1997ee146455c8ab50ed215846c38d191bc931d663a8e089ad3302472c4e6797ee2b3c4d98c55156a24e45c68e67131a12bc5ec8f871ad2448e7b08ac3216d385e16e8c45188e312c3c286e300da3322622cacf15722acc604813f0b5e31127eace5d18fe38524c0cfa514d6299c4c48a6d13023f545b98ce51c2e32ac39589571326448c6384fd596e633944c34b5d922e1a1450a8bc113662d747ea910d942a0fcc8865113a22638b2622ce871dfd42de5fb90b7123e33743c08c44953b33dc8388a9d00123d547564d6995e63d146248f5319d2120c55c8ab315d62b8c33b89391ad23a245c69071131a194c72b8c071a522ef467f8ee0a247328c5b98ce521ae42ec8918d792176282c62a8c59218e2b0c5658f611ad2347450589b318aa) (ReplayFast.packedGroup 6 0x29b47d28b09151e2a0c65e8d611c3233948508a651cb642c433c899f223a267c7d28b7316122a3c65e8d611c3233945328a83216219e45358a67131229b48508e5b201a2c245358a67131229b45478cbd1ac238648508e5b16e6339463d8d4f141632526a7cb0915062dcc5478cbd1ac2386467290b114ca31ec4cf8fa50cf229ac533898914da428472d8d4f192a2dcc5478cbd1ac23864672868518f619dc7448c49168231547a28aeb15c6274c5618acb19963b3a4e9cc550d0a31244eb899b15062dcc5478cbd1ac2386467290b10c4629944e989391362412434c8f470dae2e2c5798f451ea633a47318e610cee3a347398b4109062bac55a8ae3155219dc7448b7319ca2fdc5a98f77192e3d3c2b08d851a0d2aa67b08aa91f0e084c7e988951b1a33347098d29188e0a845aa4d4f98f632545478cbd131a315434289d7150642c43118a6513a624e473086771d1a353c85b898d17b219dc744868518922bac5718b53220a325c5bf8d18a16f3d845618c7117b22bcc62a8f4518923d4c6748b4109062fdc28c8acf13622dcc4cd8ab915662bac55a8ab715c642dc7c382131fa6333457f9071188a00243298cfd167e311c66e8ead1cae11043c2806d1476161c534834f02662eac7268d29199225245908f46a01b2dcc5478cbd1ac23864672911517ee14645b98a8f197a358470c8ce5136231545798af1156a42646968d0d185221c4109814d1f0e403408d8e3d192e2d4c7b08ac31daa2aa432e8c6d1e8e25b459b8d971a4e3752806cbf70a323d145798b41189233347a98f4719d224ac07c874d201a41c288ecd49223a28544d88a8f197a35e42868d3d1bf23c8463d8ca0a23b31ec64a507d93622bcc4ec8f43160e1a145268f4519d2299c5b88b731e7638645b78b671af22ad465b8a0b213233e483e8f2d223a3d1c40e80f9150a2c645338b7116e63cec70c89b113b23d0c583868516ce282c88e8f4718e206fc5ec8bfb1362426467c80f9103a2bac53390ff099e378429a84410cfa3a946c78caf1ca231846f290b505822a9c48f8ccf184232b42698c26963336447ae8f191a5a30a4109814d196a33343a6891f158e410c58c8b50950b27647a18b6713622bcc5838685141635e483e8f2d223a3d1c5ba854919e2046c5268f4519d2299c5b88b731e7638647918ca116de292c52389d1139e2bac5718cb7197e2a145da90d32072321c7708cb50cf22fc467f904b1eba3cd46668d9118e21de45bc8ce31f5d2c6658c8de6a0fb299c5b88b731e7638644d88af313b23d0c5838685213233e43e48f4516de2d9c5ba854915722bac55a8ae3196e41f45618cdf15862fdc28c89b115e627647a18b0707c229347a28ce914ce2dc45b98f3b1c322dbc5258a47144a287c55a8cb71eba36445ec90b7196a12bc1098d6b08ca3c746668a051c2d337e78c8d2d10e2084c7a38aa9196941f65fb8519141633c47918ca116ce32fc5428c870ed215846c38d1705fe33b476b8acb1886333451b814d20f9413e5ba854919e23c8c79b8d4716ea15246788cab17be26c457989d91e862c1c08d86851e8a299c5b88b731e762dbc7918b671af22ad41b28cb71416413c66f89b115e627647a18b070d0a29347a28ce914ce2dc45b98f3b16de2d9c65b905d14ce2dc45b98f3b1c322bcc4ec8f43160e3d746c885eb17ee0f847a28b6f15d63cf46668acb1be231c282ecf191a5a21c4109814d1e8e32d46669043213a31c266fcf2d223a3d1c47b8cdf13b23d0c5b389b115e62c1c3428a0b223a3d1c47b8a6716e22dcc79d8e19213233e41f08a4d1e8a33a45b78f23196e3d746c881bf20ba27647a18b6713622bcc5838685141644747a388f707c2046c5268f4519d2299c5b88b731e762dbc5758cb721a63cf465a8c71199a410c84e505d997e417466690430d0640ac6384cdf9e3234b481c8213029a32fc65a8ccd17f6247c3a68ac719bd413e5ba854919e232ac5ef8a0b13622bcc4ec8f43160e1a145268f4519d2299c5b88b731e7638646b08f2316ce27444e78d7913362ae455a8f3f181632fc827904ca0bb2fec4d88a37029a35ac82e8cb5123e43da79ec9b11c322d9c65b8a37029a35ac82e8f3d196a3b045a4504d9e5a15346fc904d0a1a3c62605ca0b02362bac57190ef0cf243e4605504f93622b0c78f8bf51eea43f40048daf20ca21c47a64d3d942a2a0c85889b114ca275c62a8f4515e61a1431186771272120c5a08c491d123a2c7a989d3207233a41c28f61209242bc5fd898d192e2f646858d29020e34f45348ccd146e05348274d3d8ed20c2466e8d170f02341c5518de49a172ee46c58ee5002a342a6cec0ab0de236b43708d9c9c7b2fdc28c8f4515e62bc42b08d071a2e0bfc6768ed71596333459b8f53200e3d1a6d2cbaf1b492aa65fb8ed5123e31b466e896d0f022aa46764fd39cee315461e8a37210a355c64d8d0b0ce2161c5ea8e7902ce11924cfcfa516e62c245478cbd1ac238646728a65150642c433c8a6b14ce26245368e8f19561cac4ab90a11cb626c44eb8d791faa267c5848b73151e32f46b08e1919ca3f4c62a8fa516122a3c65e8b731ac238646728a6b14ce26245368e8f19561cac4ab90a11cb638f46bc8a831faa299485886791416143469e90a71b9232827e9cc7b1929267e6a48a150a9a267c5328c550d0a))) (q (q (ReplayFast.packedGroup 6 0x25453b8ac518e22bcc62a8f4518923d4c6748c0115122d045758ae31be241c44c68ccd170e1c5c44a8a37141a1adc8428dbf0efa00e416b8e731d1a398c709908ca1d335248748f87130e1f945798f451ea633a453b8c0115722acc5048d810ff20ab43ac8b031d6619e40b18fe11f320e2c38b88c3171e34a44c68f4717fa301c05d83bd21d943a662a8f45189229dc6008b4109062b145598ab5156e182c874860b1af2316463d8ca11d8e1f948668a6514ee31547a98ac51e8a28246c087f902220ab43ac8e711d763acc4fc90d9172e2e1433c81631bb641dc6ae50e9968a111c5b28fa721d2285c7b88ccca1d3315455a8b4516ca3d1c8748d7918b231ec6508ec70fca2edc5e08a651ea6266c7728f9b022210fc7f88ba11e221fa426b8d669f371f945db8ee51f361d644f48eb321b13dc62728aff1ee2322a874caf31e8a3d4c6748a77158a43a40358bfd1a512d9653b8ac516c943665db8a77158a43646999077992e2fbc8745047a1ce31c283ecd7916e641f45478a83197a358470c8ce514ca42c47ea8f61208e046c83b904720fa2a0c5b98a8f197a358470c8ce51ec227d46bc8fd5177642c453289d718aa26246a98a83216229945b58c7113ea2eec5418c7b1942429c50d8b83215a26d45788cc301fe2b2408d90b114ca275c5798aeb15c6111c64a90ef16a619e464b8ceb1eba38b47498bed0ac2263418a8063189a266467e900706b6133c5204b6ba14644526a9cd49141e354c8519114a0ef3e1c7f2867921de44526a9cbc1122e31ec65090a71e362e0c7e58d8b215a354a851c11b15d62b8c50390ef214619e2823d07d15062dcc5478cbd1ac238646728f611af23f545dd89d718aa3d144c48af314ce2d046248f5318f633a465090a7136a2e0c8238d7920fa2a0c5b98a8f197a358470c8ce51faa266c63d8ca1214e2e0c4da8a1b15e631547a28c491ea633a47b089f5177642c453289d713122bac5718c2320ee31546388ac9150631ec65090a7170626d45798f4518923d4c6748b4117762acc5788ab714f2111c5b58f471d7a358c8848a07222941de6a48a0f1e36335470390fb1b9e41dc4da8835022e3a246b18fad20920d543ac8d0b1bf941de83b89a31d8219e465390f9147a28e482a50479f0e411c6bc8fd51ec231c45418c7b1942429c83d8a07222941ee53c8ac9170626d45798c551e8a31247a98ce916822eec5598af1156e41ec8848b6b1ac63af481650479a92283c78d8cd521f6373c4c88c3111863d1c21485111462333437690471bce14d45af8ea117a22ddc6384a318d6e331c6874b6b94f203fc5648acf151e39847568ac11d0a00240c48e01155a2dac1c6846d1c51398607f8b0100662cfc3c2838d084231d45b5507d932e41f47c38e8f19561cac6bc8e6120fa3e1c7478cab0e56255c62a898916e62a2465e8d611c3233944c98a311af231648668a652102046c7f2867921de261a840cac9012a35e462c90cd14ca29dc62a8f4515e6120c6248f5318f633a46508ec72102261a518cd491462261a730cfcd1f72046c7f28af521de444470c8d61197a351c5494bdf9af22f7c62c49979d1e2dcc65f8f611526369c6724e77a1123b82888cb7319ca4442836cc431b2941ee5dd8c551e8a30a41598601205a333483d8d0f20da20d2840cbbb13aa2dcc4cd90810cf243bc0ad828902c620d408b8e891d2a39dc4cb8e611cca21e44208bd51cf228e42ed8167145a2e945e58bcf178e34cc7038c47131a34a4042848f00be155c77590b91e3941f67478cab0e5631546bc907d1c3235847e88cbd15122a4c7e68fb9197e26546a3507d9d1e32ac395895718aa2dcc6518ce5132632f47b0907d13122dcc67291111946435c4c3811b1592025453b8d7918b2433453290ef0cf23d744c68ef718e1435e4c48b7319ca444486b8ca3130e35e462c8c7b19423b1c8668a6518e22bcc7a28c491ea633a42418ac9012a2eec53b8b731336111c77b898d170e317c5dd8b87223635f454e88791d1243ba62fcf470e0e317c7448b8d10f2277c8758df698bf281c5798f4518923d4c6748b4109062bac5718ee119fe412c6948ccd05a210c462f507d9a9228c44c34e7b9cf606da884cacf15e63d147a98ce915662bac55b8ae31dc23b0461c904b194e33341419108932b046c5758ae3140e43bc57a90a393662e1487c8e2ca1072ae45598c0717e630b2518cd7918b228c448b8d8118fe3b1a518ca0f177635e462c90cd14ca2dcc4cd8c491ea631ec6508ec71b020444156843f1d723b848778e790cf228c44d99082a0e32acc55b907115fe428a875cc3104d643aa5c6cb87022e3a245c6899510f2058c70350658cba31b44b690649def2f6c45b8df1049e3bdc5f28e9d19c237ca605cbad1f1d413e3a68f4697bf3b1c4e090a693132dd42a485f506ca26247918cf119562f7c8278c0b20fa351a605cb750a9233c47918d4716ea15246788cab1e7e413c5ef89b115e627647a18b070d0a29347a28ce914ce2dc45b98f3b1c3235847918b6713a2273c6bc899b15722ad45058c0b197e41347918b750a9233c44e789d116ce27647a18af3160e32ac5ef89b11e7e302c65f8a0b0d0a29347a28ce914ce2dc45b98f3b1c3235845b78ac317ea3c7c87e80091b5e21c40a68f47199a1d248218a90931329ac533898916e6) (ReplayFast.packedGroup 6 0x3d8a797c1a51082370278acc631d063c526dac30918da345c0068f15972a2edc5538aad222a361c5048f15192d2e5653c8429056638027c5cda7151e32f46b08e1916e6262483e8ce51af22a0c7ea90e91f52352453c8f87216229944eb8ac518aa3b0c4b9865d0cfa3e2c5f28bef17fa38745ca81d3122e22947f286791b6a369c5b98a8f197a358470c8ce521d235e47ea898920fa3ea46a489d71d1e32ac395895711763c6c6e48ca09b6b36d46268f4711862a1a6daca791d8610bc55b8ab318062c047568db507de3bf46218fed222936d67a98b0b1e8a2bcc7a38db5073e230c7978db318663bf2543cd5d1efa0bf45c18ecd150d2e565798f451ea633a45758ae309062e5469487371ea138768588d791faa29946248c7b03a63f946508679214e2e0c70e4f8b958a29e476186ad0cfa19744b98ab3156e300c5808e211d5a2a0c8588d791faa29944eb8aeb156a2b8c6128c391f8a2e540e980ab1fca19e47c58b0118062ae45598c051c462e3c5ee85af1dfa07f47a3813113093e2e5ac8c4d1e8e04c466a4c4d8c0229e421483ef10b238047cacaaf1c1133561cf88c31aba26946e04b9595e63d147a98ce91af22a0c7ea8bb713ae120c5a08c7b1942429c78d89b517062e546668a691a520e2c7be8cd5141232525caca37142e1adc81d8cc71b5b0ab475d8db69f8b35e47ea8bb7216229946248c7b03a602ac7f28ca10cf2429c78d8b831f8a381c0c8870f134a36b27d4ca791f0e2a0c8588a65151e32f45628c5515e62acc5758af1156a2adc5718acf01fe2fd47d480ab1fca19e45ca8ac514f203fc7ca8bf5159e2bcc5598aeb15e22ad455b8ae30ac23134004865312da0bfc66e8ea91d5a3b0c6c18c2515fe3e2c7ac8b589f2b2a0c8588a651f0e3ea47f2867903a62fd45678a8f197a2bcc5598aeb15e22ad455b8ae321ca31ec65090a71706325c5d882fd1f2a37dc4c68c3106420e2c4c88e3f159e2acc55b8b011cfa30242d78ead1fe63bf271fd05316d200244b68cdd1d523ab46908c251a0a38fa5cace7320a62da40048cfd16be33747548ead088230944268aff006630e45ac8e010b7e23645578e091a1a3d1c0d2884111863702739cbf51d8639f4329813f152134162df8c070ffa3552829c0ff159e29e45478e591f1625cc3298c9d189a21345568e009f532fd407f8acf14f23e1c5478cbd15062b1460b8c551e8a2bcc5598aeb156a2adc5718483168231247a98c7b19d2328483890a7199a26d45c186b71cfa2cfc6238b690b0e002466e8ea91d5a30944268e6116b23d1c7d48063064a414a73ecbf515d62ad45718ec30cba194c3568c251522155c5ac50e99b4e2a3c65e907d18aa31c44c4860b15062dcc6b08e1919ca42c46bc8fd514ca275c5478ac515e62acc5788ab5156e29e48738d4914fa25cc0068ec31cb231b476a8c8b17c22f8c5f28bef17fa139472a90e90c1e00cc0e98e7d131a2e1c7ae8e1d0cf143a66bc8fd5176e3d145798483168231247a98c7b19d232848538f1b188e28ec2c38b3b2076333270ecc7b192e328478d8e1c94fb111c53c90cb154229f2873ca7901fe439a6d3ce8f19561cac4ab8d791b4e262483e8e8f19561cac62a8b730bea0d948748d051ce6339470c8d611fa232f45ca89bb14f231c24ddc7c9114a245c0e98c7115e63d147a98ce91f822c5c5888e1919561cac6bc8b751376111c3058af31e8a3d4c6748bdf158a2acc55a8ab7159e2fd481390e71ee21974609815f199a39547a3860f1fea351a4ddcd2b13762edc223860b162e2c445628ab51fae33342728aff1ee2322c5f0865d192231b46978c6b052e1ffc6b8906b1c0a093c3bc8d911f7a2e1c81b4b959f0e31c45798f531f822c5c5888d7916ea2e547f28af515e63d147a98ce91f822c5c588830b0156074c5628d7915d62b8c5fa90cd18263c9c7a382b320ae2a44621892b0c2e33347de86b7210a2efc1c58dc11bea26945d28df6a19b2fd47f28af515e63d147a98ce91f822c5c5888ac51af243347a3815f0566415c5488c431256185c66690791f792e5669589bb176e3f9457a8af31e8a3d4c674891703a62b146bc8fd7219a33347a38aff0c022e541c58a3f18620e2c38b8fbd191e36425cacf7d1fc22e526d3cfb913262a246d34a3f97fa3ef2647c7790336301c6474fd7942e362c7eb8ee49a3f30c40658cb09feb3fd42b48a37182e28348348db7189630e46238cdb0bda347a4ddc7e513753dc65598ab5156e3dc2739cd0517be31ec65050cd83a6230c7f08ec51fce31f2682d0e9131241f45b98a89197a358470c8ce51a0a35e462c90cd14ca2a2465e8a77048602ac0e98ac518aa2ad404a8bf5208e3e1c7f286791ce628fc5fa809515122b1455a8b9f173a31c46f8898d0e2e2254680842d03223d1c6df90651ef128fe6bc8c59147e35e462c90cd14ca3f9433c816303a602545448f95131a37c46384a3f9d8e31ec6504d059a92261c6bc8c59122e36047638c7b194139ce5788cc31ce6025453b8a8915e62e7c5ce8bbf18e237c44c68717112a34046828c33078228fc6278b350aae42e2739cd7918b231ec6508ec702c602545448f95131a37c463850e9931241f462a8d7918b22dcc2418c491f9a2a2465e8d611c32339453290cd18f6328476390e9151232f453b8ab5012a411c7c3898717ea)) (q (ReplayFast.packedGroup 6 0x2bac5718cc720963ae45a585691b593ae67a38d111dba0ab475c8ebb1402357c19e8daa9a2342ac1998d17192e218c3b48bf11a2130765798f4518923d4c6748b4115662bac55b8ae316162ce46798c1d192933ce5808c0314f22b347c48b76983b03545da8c1d199a28dc8258cf2a1eb31c45ba90f5194634ac5b98ce51c32358465e8a891f9a229408d8af318aa3d147e88f5319d22c5c5888adb15ae43a47478cab0e5626246bc8ab50bea0d9473b898914f22dd487a8ca31a562dcc6728e191ac232f45448fcd122e2bcc62a8f451fa23d4c6748a93162e2c4456d8ad721d23a3c655872b1af22ad42fa836518460b1c2238997088e0b1c6118a79122e2bcc7a28f5319d23f045498b1716222b6c56b8a8919561cac5758ae3208e34c47a38ad90a6a19f45af8e9f18c2432c5bb8d15157a33346b88a372096307c7af8ec1194d265e4cb8bfb1a7234bc32e8c130b0631847a38d151f623fac63e8ec51f66351a73bcf871cee265c5628d390eda19746368c61001a43547a3839f1f623dac7da89ef18fa10b42f68ec51b22311c5ec8c4b0b5637448338c31224a3ef273bcaeb15c62ed45078e769a632dd42a48d791f623dac6b24ad995b22b5c698504795e63d147a98ce916ea152460985831aca3ec47a34ca398e243a45fb89891592089c5678b7321ea339470c8d61197a2a247e68e8f15662ad455b8a791946262453c8ac921d2089c5678b7321ea339470c8d61197a2a247e687c915e631547e88f531f822b6456b8f4515662bac55a8ab715c60b1c82384472196265c637897318c6310c72a8441140a2bfc4f88ccd1e8e284c8258e6c9947328c7c38d61197a2a4c655872b1a8e358465e8a8914f22b245798c551fa23d4c7e090c715e6358465e8c551fa23d4c7e08b1716223d1430090411999431e503811b15d62b8c8849105173a3f8c57a4ca3932e41f669c876d1a5e19744268e549ed7097c0f88f6a9f9328ec7e4508995d62b8c5da8a0f21123b8287ad0f51ac238648888c7120fa3e1c874898905322f5c87a8d611c32328c62a8b73156a431c6a4903d132e42fc5ff8bf1192e41d408d8b53130d41d65078bb518023d146bc8c5915e62acc55b8483168231247a98c7b19d232845188d291d8e333483a81a3159a358c8628759219e3b7285fca0f176a0a6453b8bd71802358470c8ca315e62ae45598aeb15e22adc57190bf02363b8461c83a50bb6329c7608b37159a2bfc30090c5220639547108c9d163a22dc28b8beb1b2a1c646dd50bf9af2316485f8af31e8a31247a98ce91682120c14c8a7717ae300455c8ab3156e2ed45078a31199a2b3457f90c5220638846238c330e0e22dc5f58a3b205a3e9c4c68bab190a0e7c12f84df210d40f614c903ca0fb43a44c4829914ee2f5c6008ab3156a2adc57182c720fa2b1469c8d351e4a2c7a83ecc71132e41f448b898921d20b1c14c8bd721ea358470c8ca318aa2dcc5598ab7218e35245da8a0f1bda2af456689871bfe43dc84e8bf118863e3c64b4dff9af231646ff8a0f176a2bac5788ae322521fe412f8edd1e8e439456a8b371f4635426ffcec718f6328258fc65d18da0f647848e55163e37fa6f6ca771802432c4b98f0900663952863c9d51592431a83ecc711af2316463d8ca11d8e2bcc62a8f4518923d4c674898921d20b1c14c8a7721ea2bac571907d176a283c6f68be517fe2fc463c8c97131a068c74584831a522f245da87591d2e3ad46d38b0b167205544798cff1bb93a2e76e8c43213a3e9a6f6caf318aa3d146248f5319d2120c61190f71bda3e9c7a3825f085a3b947458e970b92376c7248c471efe0e04618901ea0fb275487a8d611c32328c4c48c0d16e6352c8638d489b4f34a45e48c47219e0f047274ddb979a393a873d0e718e12e5e5cb8b851bb62a727adca77012a411a874d0e918e136664618d991eb543a68748f871b4e2a0c5b98a8f197a358470c8ce5216235e47ea8a6513ae262483e8e8f19561cac4ab8c551e8a2bcc7d48d491f1639a45f78bfd1c3a3d4c6748f631fca19e454388bb1e3637246504a8783a62a1c1c58b331f9642ea734cf8b1b4e2a3c65e8d611c322dcc4c4907d19ca35e45418fd521d23ea46a48f8713ae2b147478cab0e56255c62a8e691af22a0c7ea89d7151e2bcc5788ab521ca31247e28e1d18f6074c61c8ca1184a429c78d865d06122e0c7e58e591a2e3df4529893b1eb20e2c7994e699cd23f7445d8f1b1b9232827eeca8316e62a3c65e8d611c3233948588a651f0e3f9433c88a50156245c0e989891f5235245628c5515e62ae45788ab51fba2bfc3008db515fe0e7c4618cd51aba30e44d28c251b7a3244387829720da36ca6dacf471b6a3c5461282971c5230e446291151c2230ec3718d0d034a21044738d9c9fbb2a3c65e8d611c322dcc4c48ce51f5235247c38ac518aa2bcc55c8aeb15e22ad45718fdd151e32f46b08e1915063a3c655872b12ae31547a288c314c2429c6e48ca09fbb3d1c21482b31b6a309478a8441028e38a45ac842104da38246f384cf18623f744c64e6995e63d147a98ce91af23f545db8ac509062d046238c7b1942429c78d89b51706161c734843f0d7e40ec7be8ccd18620e2c38b88c315fe1804694898d191e3d1a7b1cfd50906311c8678d2918f628ec5e28ca1214e3c6c4da8b830b0e) (ReplayFast.packedGroup 6 0x3ccc5bc8c969c0733348198f470e9a10846f4853508822d7c6578d111c0542ae1638a0f176a06e44b98149075e380c8558aa7182a35bc0f8904e9967111c16381b9151e2bcc5788a7d0cae06246318d17163a32cc22091151ac6325c5078bb5122e42945078bb513ea2f0448b8a8315e2439463d90ab1942305476e90a713b6310c8568b5b1aa22cdc57f8e94a14b0ccc8528edd1e8e310c3a68c469f0f3e1c7bd8c7b1942429c574867902b644526b6cbab1b222f6472b50af976a28241998d9f214a42bc76e904b19fe35b2868ca79196e2db457989d91e862c1c3e48f4514ce2dc45b98f3b16de3c8c5b38aeb156a2b8c5648d4717ee43448048cb5207e2bcc4ec8f43160e046c5b78b6715d62b8c5039109220a2e747f18f18a07f40fc65f4fdb98e235e45ba854919e23cdc7ed8f2d13b23d0c583811b14ce2dc45b98f3b1e462d9c65b8a2316ea15246788f231a8e29e45db8b750a9233c457989d91e862c1c48b8a4d1e8a33a47918ca116de2d9c4e889cf1412428c65f8ac50c163fe45f08bef17fa3dc464390e11e69288e65a9089197e2b146a38a6716e22dcc79d8e191446287c57989d91e862c1c1218b4f1b2235844528dcb1e9a133c2148fe51e321f2437880ab149a3d146748b6f16ce28945108aeb15c640245048d9319f2236482188d91e862bac5718a370d6e42146db8d9918863d342148b95099e423a821cccd172a410c8474dcb873e230c6e5508f81f2318c8474fdb98e23c8c4e789d116ce27647a18af3160e2adc5788ab31a8e428c65f8bf5159232dc5b98fdb0f921bc47a28a6716e23cec70c8b6f144a28845758ae314f22da455a90e7197e428c6a34b69996a3f9478c90091b2633e473988d920a6380462d8b689e6f35e465b8f371eb63cb479f8c7117ae2db45ba854919e22bcc4ec8f43160e046c5338b7116e63cec7a28f2316de2d9c5598aeb156a2adc571903d197e2ed45079089196a0b1c6f68acd199a412c7704f3f9e7e31c47918b750a9233c46a38cb71e6e299c5b88b731e7638645118a1f15e627647a18b0704862dbc6b089171af23d6c7968f2316ea15246788c0114ee37c465f8fef196a2d3c6c888b717b63f9478c8ac50f921bc40558f4516ce28945108ab315d62bc455b8ae3201228246c98cf921b62b145db8a7718022bcc4ec8f43160e229448b8a4d1e8a33a45338b7116e63cec70c8d6116de2acc55b8c13077a3b948288f4ca1b7436c8628ef91df619f458e8ac1140a2bfc66686b7210a36dc6cc8c431e9a205c7044fef958a2edc53b8c011e863d1455a84470c162d947b88f4d199a04c47f74df196ea152467889d91e862c1c7918b6713a2273c8518d469eb731c45648fdb1e6e30045798a4d13b23d0c7a28ce91496291c5598ab71eb62f5c86090c5221e3eba7adcac9196e2dcc7ed8f3716ea152467889d91e862c1c1218a6716e23cec70c8f23143e288c55a8f3f1eb62dd42a48cf11e7e27647a18b071e462d9c4e889cf2146351a7adccbf1eb62fd465a8df1169e3642574c9b517122ba26cdc60115fe2b3453c8aeb16163b0c4b984d90a2e38046cd88d915ed34465538d6e983b283c5da8edd1dca344460e4fa1a14e31ec6504b39941e2ed44fa8bc1122e046c5418af121ca2cdc63d8a371942429c4da8b4b1c822ce45078bb515d62b8c68889191abe10647d04b39982a3b744ed90ad1aa1311e2108de89ac72fc449d8d069d2b0cac6ca4a3187de407433e8de29a97283c5da89f51782245c5a18ee51896276c8568ca89f132c046018a791f1229f2868cac914f22a3c5798af1058e434453e878512e63b0c72c4dad98e236b47c38b7321ea2a3c65e8d611c3233948748989037231545598ab5156e29e46a5905914f2266c5418c7b1942429c4da8a1b15e63d146248f5319d22d042418a6503722acc55b89f5176a283c8448a31106a045c74a8d63199a1d645668aff0c02311c5668a7915e63d146248f5319d22c2c7618b3912e619f48178c4d1839311e59f8c471476359c7888fa7118a108472790cf17fe0a846f48535039232347568d211c222fa45928d549a97262453c8b7321ea2a3c65e8d611c32339487481b9181a2acc55a8ab71a92352c5678bf720fa36b47c38b4118aa3d1487a8a8f197a358470c8b731a922b3c5798c491ea633a44c48c0d19ca352c53c90e903722fdc8388ccd0d6e120c5598ab71e9e0024329896d1d5a3b0c6c1884d1cc22cfc6238f470f0a0c946838ebb1a1d3d3e35b8f4f1b2e310c68750599ec22b145fd8d390eda4164697865d19ba2a9c4268e550f022d865f38b609c9f2a0c63d8ca1214e161c5da8e4f19a22f1464b8d2916f32fc45bc4fa798923e9c7a381f11dc930760f88f46a0fb41f47b04ebb975e325a6d6cc71131243a41638b7321ea2a3c65e8d611c3233940dc8c55156a29e42238dad1d7644545418c7b1942429c5798f4518923d4c674848303720b1c60e8c470b0e28ec59f8a0f176a29e45a08a8f15662adc6638ccd159a2bfc5bb8973001a39545bd8be117ce2d846ef87690bde1d3464b8b3b214a3d1a75dceb91ec136b64c48a7921d20b1c5798c551e8a31247a98ce916e643d45478cbd1ac238646068d491a96434453e878512e63b0c59f4eb997f634ba663ca0f176a27d45418c7b1942429c4da8a1b15e63d146248f5319d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c345898fae963719246758e4516de2c345898b1a998b33144c58b6f1c8933a67718ce9122e2d047914ce994be10245e08d8b17522e6c5db8bb919d23c3c4e28e91166d3c3e3e48a4b168a3c3c5a289ff0fd236e459b4f0f966e28dc7878dab1c8226ac61c8f131c6629246664aed931228dc51c8c9f198a2bb44c54c99967e1db464c4a49931229245218af31e4628746278b3507de40441508b01180a3c5a576ca4914862c3c5768c4e966f2bc45758b369d2328dc5ce8b45136a3a4478885b51e0a38e2748c9b5146e2e745cd8b451d223a6c71d85511e0b06446dc4e439e0a390a573cac71a352cfe08d8b411e452c56707875f18e133a65a08f2295bf0a846f48c70944f289c5a08adf1985289e5a08a2719d22c3c58a8b3e944f26245138ae11f2f33bc7cb8cc29657383c5958de699d333a45768ae719852c6e58d8a4714963eba572cafd027e2b2c6ca4d099a122b945738b311f0a289c59a8f3518a1340636b8b8b1a012cc64c48ae715ca2b7c64f8b6316de33ba61bc4d11c0d40c647b8c37206142e653d8381217140ae61b88f7205535f66088b871af9355e5068c3d1aad3d9650a84e11ec935666ac893d16612f1e5e38167212942464d79090a22f282488b49f393e627da789c9f31e253c464f98f109e1b27cc7864f0593e63c12540ca8114de30aa57ccaf914ea2b4a59bcd09166e3b02661cd0919863b024c5cb370aa933be661855499b7305c66d4c69986e31a2862cc03218934ee5628d3a96cb0acc5b24b978e522e5a834ca0d20d13f7e2688fde9a83282c6a04b55982e2d52848cb8b212132265648c889e3f2b0c78f50999362426280ac9b12029341e5f88d06a0d72b1c8354ffb864a3fea7abca351ead3d665f98f58981728246055029a0521922801cac32005409e561902696b72d6c6774ccd999a262a776c719036e05c47078b251a6d386e6a28e1b1d9131264c48cef1892046c5758ae3177a33ac64f82831dd92b465ba854919e2314c5368a67140e282c65f8e5b1c2a35127a5ccef1e96325a58ec8f717ae29ec38387891e1219f47044b05960a39fc58e8c0515a13dce5eb83811ee536b67228dad16c52b864c48ae115ca3e72684cd09131329bc4c44f37977205545a149bd84be07c409890a9a1523972666ce5d13862724854cecb1c372a0c7624d138782344a7dfc6b71b6d3e4648f8cb49f57283461481cf1f55269e5dc8edc95bb247c56e502181f23822896ce5916024402849ca5521252e4e5c9912ca1672bfc6ca90b3023240824d5c9ab134e39027ddcca90e321a8c7dd4c99948a32fa79dc3151e752c6e58d8a2719323e446758ae51f7e386a628cb1b1c3538f671e8c5095eb32ac57a4f6999563da2794cf292151264e79489929f7332ac7dc4b6396362d8a662cccd1989397e7948e5e96633ca45984a9596362a5270fcb1b1c3d3a0658d8e809d8b32ac7624e279636389a58ecb1b1639396658d8e589d933ca47644e539636394a722cb1b19313b2e7948eca99d333a46624a45976a283c7705029a05204fc0368a44937326e44de8e44a11725c48454b1b963633ba5a6c4611dc9367e5038d9e9aef396c6bb50918d324242716cb851c5926765e58f069913057c5484add97f62b7267dcbf319f5263e1af8daa930715bc625509f942610647704f3b9e0e27fc716509382ce424a514c1311fd93d9e5198bc71ecd2d9e5fc8617152131565ba85491af22eb45db8c871cba328470a4d6195d62b8c7cf4e1b9932330c2aa4cc586a633145728c511c3626247608d08998b314470d8989198a3422794c95719571cac7948caa98a331446b08e1918aa2d9c5148f3b213d262e4c58983127a263c6444a29945226745a689889e4733bc5788cc299df29bc67789889f0b289c7c24cb998f634ac5ab8cb89b5b2b7c67549898bea0d944c48dad18e22dd42a48cf11e46351c6bc8b750a9233c479b8fdb1e5643447968a79196e2db457989d91e862c1c3e4811b1e8a299c5b88b731e762dbc7918b6715d62ad4571900921122b8c5338b7116e63cec4ec8f431e8a2bcc58387c916ce2dbc575900914f235e47ed8f2b16da2dd42a48cf11e462ad41638eb91af23f6c7958b750a9233c479b90d11e5a28245b68af313b23d0c583891702363d147918ca116de2d9c5258a47139a271c6068aeb15c62ed48578c8721962b34666904b1dc1432e1638a7915e62acc5788ab721963e2432b8b1d1a2e358a75cceb9197d422665a9089213536b66388dad02362dcc87a8a8f197a358470c8ce521d226240dc8ab3156a2adc53c905914f206e45598ab5156e2b3c5648bf720fa2fdc5648a7903722bcc5598af1156e3e1c761865319da44542b08b53192d3e1e829910f0f0a25b46c18d07222a2d4c64b50599a92416408d8a83216229945478cbd18aa283c7c38917023606e45418a8f1e8a2bcc57882c71966111c1638bb5122e2a0c0dc8f4515e62acc55b8b0b160233cc88a8f5316162ed44fa8bc115e62bc46618b3718f632848538d4b18861e4c6718c4b131a32a45c590ac9ea73d4c8178a0f176a046c5758ae320963b82817cccd195231ec6258ca1205e2d0c85381f1188605547a38b350e9a28c2659ccb3159a445459c8f531f4242ac72c8c1d1886380c5298af31e8a3d4c6748a0f176a2bac571904b169603340cc8d9f1e8e) (q (ReplayFast.packedGroup 6 0x2c3e5678a6d156629ac55b8aff0ebe365414b8c8d19fa3a145878a7b1c3d348e6b0910116b62bcc7918b35189e417c7538949143a32a45218c4b188629b45598a6b156e31c457f8b271ac22bcc7918b3512922874880875f15fe2d6c82f8ea71952290c6258c431a060d9465b8b7516e6352465c8d2b1c3232845be8d2314f229ec1a782611cb62f7c7b3842119f21b8c70881b7191a319c29a8d7b15423822691cd6115e63c8c59a905f16b6340c1b28cb719723b3c5b98d49129228748808aff1d4e310c5a08ab315d62adc5718d231ac22d6c5b98d492202310c5798f23166a340c1b28cb716822bac5718c8d20d632d45e38ceb193d348e29a8d2316ea34ac6818365196e32e46508b731a9235e45f08c0118fe35845798f231952290c6258bdf084242c45be8a651c321d7c57f8b4101561a146818365196e2ad46318d6115e63c8c6548a4318962f7c2108b7d1c321d7c5a082430d0a340c1b28cb71af22ad43718cf92132396c5ab8d2f0eda2c846f3860b1faa133c6188cb51706344c6c84c639c220a5c6488c631daa32d457486791a5a396c5ab8b951bce23646188f2f19f1348e742829720d632d45e38ceb193d2c9e567910f1d5a002429a8b0f1c3e1b4c593510f8ebe2bfc5368a6b14f229ec1a78c751c3e394c64684f90ca638448878b2d157a348a887c885221d31d658784210e9231d2753cd0306ca32dc5658ac713113a7e4ea8f2316821a146818365196e35e462c8b7518261b4c65c8d2b19422df47168e5b186f26c47ff4b279ac244046218af31e4632a45218c4b166a252450e8a130e0e29ec600875f15fe2d6c5598aeb156e2b8c5908e091bc63e3440b8b27186e3a7c6468ea71d523ab47078af9158e362442f8744986f27547918b4103a6340c1b28cb71af231645ba8ab9156a08740048ef517c62e3c5eb8ed71aea32e46958ca116fa432464b8e2d1cb62efc2558c3694271c1c53d8c010ebe2bfc5598ab7159a0ef47568e850a6a0a5c5908e109b4726c47918b410d0a084c6d14f679e462d043429098961b0ef4700505f940e3122880cd6115e63c8c59a8aeb15c62cdc8808b0d20bd44066b08c7115e63c8c59a8b372202340c1b28cb71ece283450b8c891ac22cdc5798f23166a2dd42a48cf116822bac55a8ae31406283450c8a131a8e346c70a8bf516b235140048e5b14f2401c50e9013189e3b0c8134f67946e3c8c5a087c915d62b8c6db89831ecd322665c8c94a2032bac5719100a00f35847918af3200e32227b3cf6719d6327a813c65d0d5a409a5accbf515d62ad45718cdd1d52409e612902716b14406675880d193d263e6b08be51e462bcc8038acf19522acc55b8abd0e922c3c76c8c7118962ac45218c4f16020fbc77e8f971d5a19f40998e08957b2fd45f68f2316ea15246788b4102362f7c6508cbf190e2d4c6a34f7598863dd46b08c4318e22b3c5798f2319522ae45598abd15862b2c59b898f0e92349476b8c4b1562290c2b78c4f166a30141f791011e022fac33e8bdd0cda37a24c7cb750a923c8c6788b41023635e45758ae317be3ee465f8bbb213e3d727bacd6118e232245ba85491e4633c45a086851af229b45358a9118261d245ef8e531f722dbc6a38f751362282c65f898f19562d724c7cfff1d262bd2684caeb15c633161418f5c9ae72fcc5fe8f4a9c8735847218917206635ca51cc4df1a2533662b490689b5b35847918b41122e2bcc8198bb516853d766758c9e9c5b3b1c54190a698ff31f45ba8e151a5631fa774c86b1dd126ce72189b31c5a3d7418a8d911b5a0d92722cac51a35405e4d8901694a326c44388dae930725a46384cc38e162bba4f1cee513c63b7283fd07f19c9296604a8a589aef089c52c4d2d9362084c6964a8b9c86245c6c050019942390c08d8cf120012a3649e8a8d151635da7cfccf11c86046c6508cbf1b3e321a895ce43122e44aa677c42d1b21390e5a08f229457302457e81190b5e2b946468efca15b283451b8db7032231c2880cabd22013e06218866d1f01371605f88c31ba129665648a909c1b383455e8e0ea20344046384eaf9d5e20c26b9c1f11ae537d66fa8a591b89444660487e11e15262665c8ece98af304462b4d619ac22622537ca6f222132e65378cb8932729bc4c94a1d943a262264fcc9f131133965378ce49a9329bc6a44f9796023c2a7bbc7f11b852cfe5048b3f1eed2b8612f8fb29b5b36b44c48ae1148e3e5a513ca27215a28ac7214a2793122b845a08a2719de327a587c7490f0a3b62586cb0d16162c3c7cf8cc31952260c59a4b6396c631c25abc429077a2f7a5b1cc0516020fbc80e8eff0cfa378c5358a6d08520ef454a4b1b8aea18dc5878cc316360d945858b0d1f3e32a46258b410f9210d451b8c3916c618dc5878575198610d461c8b0d185205342b48b5714a22c2c5878b410f92291c61c8e4519b2312c6758dad0d8a15d451c8cc51a123d9c2b78969168a28344c74b5786ca2d5a5b1cd5719362d145b18989106e28725b1ca1916ad2c6e5238b1b16c53e7e7cf898896af2c3c6618b4119d626245ab8c9f1d7e422c72d8a6f16fa339470c8d910fc2292c3a486d31ed12dbe7b48e5a949730146f184410cfa33f47858abd16cd314e5378a37197234ac7678b7d1426326c0a68e5b94ce29b472d8c52948f19245238a4b16de) (ReplayFast.packedGroup 6 0x2b725a8ca0b16e6352470a8d0306ca32dc6bc8c5915662ad455b8c7f1c5a300453d80f309a238846d18e5d18da32d448f8b509fff26c48808b751a5629945b98d491c2a3ffc6388d0306ca38647918b410d0a405467c82dd196e35e455a89c31a5a3fac7f48cb51b223974272824f17f6247c66d4fff9e462d043428d7918b23ffc716497f8b0e2f1253ec60b09ca25fc53e4bc5978a27ea645c60b09ca322c62e8b7699b7208c66d4fe99386282c6388f2316821a148858fe90cf132766b0910115e63c8c59a8d0306ca32dc5658ac7159a32746b08af31e4644045658b35158e35345668a0316b62dd42a48cf11682245c6bc8ee5222235845798f2322022b2c59a8ac71a9a2d0448b8a0316b6278c5ba854919e232a46bc8c591686312c5858c4f178a312451d8cbf1c96161c71651119a8e38547908ea6993b32e452bcca11d9e38546a28a569d4f351472d4a57998a396a5adcd6122022bcc7918b3516ea2d6c52b8acb159a3a9c6958b7d198a396a52bcd6115e63c8c59a8ca914ae2c2c6258877143a44045a08d0306ca32dc5b98aeb15c6327463d8ce52222244465a8bc719d6327a888cd6122222d6c6818365196e2bcc7918c9d19722cd46548a571616312c43b8a1d22022bf46218b750a9233c45a0830b18e20fbc5748df51ac2310c52b8af31e462cd46548b0b189621dc50e8b5b1a060d9465b8c9d19722ba45368a6b17ea30f47298653200622147ba4df5997e2ef46fa8a6d14d61d244428e53157a194c7ba4df5931e00243298c65191a3c2c4188d951756378c61c8c311be944465b98c9d18f6339470c8e152222348c63851119ac238545b98f2315e6327463d8ce51c322d6c6818365196e32e459a8ca914ae2c2c6258877143a440457e8c0318862d041218ab3156e2f7c8538749131e00243298c8d1d5a44446c88b8b14e236546c484e51b1a32d26c4cd6115e63c8c59a8d0306ca32746548a571616312c43b8a1d18862d6c65b8cb9131e36241f78c7094e31bb43af8a70931f263c5484d899ac22bcc7918b351952295c5858c4b10ee28748808afd18862d041858d7915d62b8c004865318ca32347548f0b106236545d58de318723624618874d1bea2efc72e4c3d9ac2295c5798f23166a32a45858c4b10ee28741f791010ebe2d6c6818365196e327465c874915fa310c61e8b4106162dd42a48ab517ea418c8018cf51ce600243298c3114f2337478f8f0b184a38f45d58c391766321a739cac31ce532766b08af31e462cd46548a571616312c43b8a1d22022bf46218aeb19423274638875f07de2ba45ef8749154a35845798f23166a2ef46508e151a8a32a452b8b0b189621dc50e91011682046c3a48cc51cb6366c64a8c3913f92a967679003001231946468eab1062384470480f915ed2ba636990b8998b2ef47918b4102362bac5718a11198a3b8264ecc9d18e134b67918b410d0a34b45748678993b35845ad8b751a562dcc6a48e19194238546a28af31e462cd46548a571616312c43b8a1d22022bf46218d0306ca35e455a875f07de348c63f8bdf193a29e472d8aa5192235845ad8d791e4631fc5b98d491c322bcc59a8ca914ae2c2c6258877143a440457e8c431682074c681836521f6358461c8b5b16ea34ac6bc8f2318fe2dcc6a48e1915e632a452b8b0b1896440457e8c43166a2d041858d0317923704220867d195e3c2c5f28b47155635845c5910115e63c8c59a8b410486340c1b28cb71a9a13946c68cb4955737d4618826b090e3f546bf82c11bc943ee6c891110cfa38246f18dc10a2206fc5cf8ba51afe39742d990fa9923365414b8517191a3a0c64891111e1614d46c88be51c1230945558d091d9d2aae5e48f2316820c2c6818ab9156a2aac55885111b0e35fc64b8487176532766b08e1516e62d6c6a48e191a462f7c6bc8f2318fe295c5798b3519522c2c6258877143a0fbc880875f16ea34ac57e8c0318862d041858d0306ca2ae45598ab5156e32747568e851a2e14d477e829717562f946048d951b2230e48718f231682304c7f550e39c12378c5558ab11862361c8718df4954b3c8c5a081d31a060d946bc8c13103a2a9472e8bbf1706373c618826b1c163644888867c9b1b1b5c6c64bb3976637d26e0cd6118722d6c5b98d491c322bcc7918b351952295c5858c4b10ee2874621910116820c2c0558d0306ca32dc7048de301f214446188cf91afe37d46a684e5196a09d40f08dc09a47358452b8af31e462cd46548b0b189621dc50e83ef22021d7c57e8c0318862d041858d0306ca35e45598ab714f642e47568e8511ee3bf414b8e5d175630246ca8bbf1b2230e41358df494af35845ad8d0306ca32dc52b8d231ac244045ad8a5719122d1457f8af31e462cd46278949143a32a45218c4b188629b45598a6b156e2c9a691ccb9192932266818365196e2b2c6444a579ac22bcc7918b35189e252450e8a5716b6310c8808d0306ca32dc5a08d7916ea2acc55a8ab720be3a9c6918c3917c235846918c3922022d6c5798f23166a313c82f8ea7129228746548a431896310c5878c7097c332e46958ca11d9e2df470a8c7115fe1d7c6ca8297192230945f08bfb1d0a39744db8a7914f6396c63f85b320453d9e7918b4115d62b8c5e38f5c97a72ad45338cdd191a3a846128c8b1c1a2fec48886ed17a5))) (q (ReplayFast.packedGroup 6 0x15246788b41122e282482f89a71dca278c60d8f0b17e22fbc65f8f1a9e1735846778a1d22021d7c57f8af31e462c2c627900f16e6277463d8ce51c3232745ad8b351682340c1b28ab9156a299c5e28fc9186636447858b211c12378c7088421037e39ea5f1c97f178a3f246198d912187351c8538c0114f62f6c8614f0b993a440455c8ab50a6a11046468e831c222c946ba4cef98e23584791910115e627746818365196e33bc65c902919522d0459a9013189e2c2c6258afd16e631ec6728e19193a2d6c1858b750a923c2c5488be31dfe2ea45f68d91190e23cc5e44eff98062acc55b8c090b5e3bfc7808e851d3a33844918df297932f247bb4f0b9ac22adc8808af31e462d0459a9013189e2bf45598c9d180600247568c8d0ca640a45b989dd18f6339470c8d0306ca2bac571834f02663c2c5728c09187236448458d4c99df35846778af31e462d0459a9013189e35e40f8846104be04c48548c8b1ac22bcc7918b3517722d6c5a0891719522c2c6258b43168a2dcc4ee8c7b19ca44046818365196e2acc55b8cf3058e3d9c65a4c8b9c36396a677cd6122022bcc7918b41166a404c6278afd18062dcc4ee8c7b19ca386464e8b5b16ea152467889171a060d9465b8d7915662ad455b8cef186201ac2de87f1196a36446048c710b5e338c72e8e5f1c2a322c6b08d791cba3854880811915fa27745ad8af31e462cd45ba854919e22d0448b8d0306ca32dc5fa8cb92052418c6628cbe9917396c53c8c8b1d5a32fc77e8d65205232e25facbb9142a3b92671cd61049e16bc6048af31e4632a45858c4b180627745ad91011682245c6818365196e2dd42a48ab91566338c5ec9029185a32e45d48bf11dce13bc6434aef9e462d043428d791cbe396c4d8887115de31fc8544cef98e235845798f23166a33bc5df8b41114a2d6c6549013189e2c2c6258f7f17ea35e46e18c7d1d8a3b244ee91010616245c6818365196e366c6b08f23168222945ad8af319522cd48098c4f1616312c5fa8dc3214e440457e8b7313ba31ec6728b750a9233c41858d0306ca32dc8148dd1185206441cf8dc7196a296c8318d431a1232fa6cdccb91dca3b9c50a8a5d1cb6350c61c8d9a99df35845fa8f2316822bcc59a8b5b1952404c6278b0b1896370c76490a7114a440457e8c0316e6277463d8ce51c3232746818365196e2acc55b8f2918e233bc6b08b5b22022bcc7918b351682245c5ba854915662adc5dc8ee51f86285472d876d19e533be65c90291b2e00243298ead14f20d3c72d8f0b10e230246778db29ba33584791910115e640a46548b41166a404c6278b0b18962dcc4ee8c7b19ca38645ad830b114a340c1b28cb71b6637442168a5b1b22350c61c8f67145632d26e1c30b114a23ec7db8dc7174a2e7452d8dc297eb35847918b41114a2d6c5798ca9166a404c6278b0b18963dfc64e8d7915662adc5418ec517ea31c46b08af31e462cd45df8c9d1682074c5598ab7218a2e3c6e74bf59cba2f5c8628c709eff16ac7bf87731ba1295e5088ee093bb32546b08ca11c2a351464e910115e63c8c59a8b4103a61a146bc8c5913ba295c8148bf513ba295c650910f214e27f48808aff18e127f64fe8a71001127f66b08ca1221e277452b90a70da63c8c8808af32052327459a8b410236400c5488ecf175234244fe4bf5943a2fd46b08f2315e62cd45a0811b177a34244fe4bf59d9e2fd452c8bf51e462b3c70a8d45193a2d043428d7918b22ad466e8c2518722e0c4ea8e2d20e6358466e8c9d16b644045798f23166a2d041858d7915662ad455b8a771a723ab472e8afd177e01ac7fb8c4ea0e7396c505870b14a12e0e6b08cdd156a38546a28af31e462cd45a081d31af2429c63f8e5b1a7239745df8b8320e5296600490031db6304c62b8aa31cba2f7c763806b14b227244e58e5b1ffa35740b18678a0e7018c8394a71959e32745598ab71d5a29ec638510f9e46440457989dd14ae40a45678ca1193a35e462c8ab315d62adc4e089d51d8e1d244c7800918ca32347558831221e3584791910115e640a464e89d51af2316465089c11d8e1d244c78009159e38546a28b3515662adc3768a711cb63ab46628137117e2f4c767510f98e22bfc7568e11221e0d3c8108af693bb35846508b5b15e63c8c59a8b41122e32a46bc8c5914122ee477289e3168638b462589dd16162f146274cc3998638b263fca0b1e462d04342869914a135366758c9e94af35846508af31e462cd45a0811b18e2295c6a68d612202180453c8aff16e6352464e8af31e462cd45a08d0306ca32dc6bc8c5915d62ad45718c7f1ac244045b98d49193a2bcc7918b351682340c1b28cb715d62ad45718c13191632d45e38ceb193d31fe63f89c11d8e29f465a8bc719d6327a63fcd6116ea34ac5328b731a92385464e910115e63c8c59a8d0306ca32dc6bc8c5915662ad455b8c7f1c5a300481a8e211cba31b488f89c91e462d040e9838b1fca3f8433c511f996a182c88f4d4d9a9a3b3c5038d091dc1295e6b0910118e22bfc5ba8d2b14ca2dcc6a48ca11c2a351464e8af31e462cd46818365196e396c52b8fff16a2270c6968cb509ca440457f8e15193a35e462c8ab3156e3fac6b08c9d22023c8c6bc8af30d3216cc50e8e5d201e2b7463b906a9fd731fc7168c0114f613447108e5d18da) (q (ReplayFast.packedGroup 6 0x2410e8b351a060d9465b8a6d14d6405c65c8bf9204a2a8c6b08af3166a3c8c6778ca11a060d9465b821d18262dd42a48cf11a8e405c65c902517f22dcc63d8ce51c3231c45a0824315722acc55b8c01152e2a6404a85eb1c462bbc5d58c05180e313c6c885ed170e28e47ab8cb5166e0cac08c8aff1596441a551ce1f15462a7c76d8ac32001405e6b08b351e462d0448b8af319522dd42a4912b141240cc6438ee3183603547ac8c4a99df3584638821d166a340c1b28cb715e63c8c5a08ab914da2acc5788a6b156e33bc80b8bf3153e387c7738cef1a060d9465b8f2316ae3a7c64a8cb91c2a351472d89b11682245c3428d7918b229b45358e1f1d8e23dc72e8bb722193b9e6008a97153228747118bab180a313c71385ed1f263d647ab8cb916462cb459b8c9515fe3a7c566860121e1405e6b08e151826340c1b28cb715e63c8c6548b411af231645ba8549202e321c65c8bad1dce13bc0d18c4b1d8e38b458589b5189e161c7e58e371cba2e9440e8f9314393b9e6b08e151a8a304c7918b41122e2bcc7738c152066285450e8b571cb5405e6b08e1518262cd47918b411af231645ba8af315722acc64a90171cba35cc64a8c131e462d0430181d31af231645ba8fcb1c5a2a2c6958c97176212ac5cb8e069ae7313c6018c051d3e2d5c50e8fe7214e38b454b8a8b1c4634ac6b94a9f966a2fcc55c8ab515462a7c6c34cef94da29ac6778d791c2a315c72e8b3517f22b3c6a28c711826202c1258f2316821a14681836518b22dcc55c8ab31fce429c7168a97153602547118e5b180e26c44388a811a823f7c4c38c311186032c6588ce499df28746e9c7490da6387a74fcd791c2a405c72e8d451cb63a7c54190a7138a3fa274fcd791c2a405c72e80df18b229b45358e1f1d8e3a7c6e950179c2a35146098f2316821a146bc8c5914da29ac80b8a6d14d60a640dc8e1ea02f396c5059017150620744ee90a6a02f387c76388f701e6405c50e49dd98fe28725adcc87225632e274fcf231682245c6c08e9e966b35845ba85491e462bcc6788b41122e340c1b28cb7166a2d6c4ee8cef182640a465c8bb91dca28246a38d61220228747918b41122e2bcc59a8b5b19de304c4ee8d0306ca32dc8148cb917ea38545ab8ea6a203358488089dd1a060d9465b8af31e4640a465c8b35177233bc6098b41122e2d6c7728a09168a2bfc5fa8c9d16ea15246788ab3156e404c6278c0314ba3ab453c8e5b1a8a351c70a4a5d9ac229744ee8b750a922bcc7918b5b166a340c1b28cb7205232e45dc8cef18262d0448b8ee719523b945049013189e2c2c62584ef190e306c5078cf1157229b45358ab5043a387c54f8d8717de346a52ecd6115e63c8c5a08b3513ba340c1b28cb7205232e45dc8cef1826245c5ad8ee51412404c6278b7318f6339470c830b1dce32a45858c4b14ba2f246c88c0916ea15242778c870812300c8808b4515fe32746bc8c5915722acc55b89d5152e2a647168ead1f862fbc711502998e23584791910115e640a46778c9d166a2dd42a48cf11682046c6bc8a6d14d62bfc54a8d611e464404579902919de304c5ad8b35168222946548d792026313c5858c4b1916370c6b08af31e462d0459a9013189e440457f8cef18262dcc4ee8c7b19ca386464e8d0306ca32dc6bc8c3100d616f43f88cb51b22338c77f8ecb171e3eda6e1cdc31efe374463e80ff1d8937466b08c8b15e63c8c6548b41166a404c6278b0b189633bc6098b5b1ba2370c4388ec91cb52a5650e87490da6057c442875f152a387c5ef8b6f1f720a5c78f8bbf1b2a32fc61c8a56991735845798f2319522d0459a9013189e2c2c625910115fe40a46778c1316e6277463d8ce51c3232745ad88a51a060d944ea8a97012a3bfc6c887f11ba23dfc4388c8a99df35847918af313ba32748808d0306ca32dc5598ab719de2874807897f19722b3c5908bc5131e194c6388aff069e39525e2cd61164230cc6778a1d1e462bcc5ad8b351682096c5e28c4e964335844ee8d0306ca32dc5798f23220233bc50e8b7318f6339459a8b4115d62b8c5908911196a2f1c6758c9e964335844ee8d0306ca32dc5798f2312fe32e48808cef143a403c64e8b210a6a110467e898f20162afc5384b219ac227746818365196e2bcc791897f197244046778a1d201e2dcc63d8ce51c3232745ad8ca9168229b45358b211ac2340c5b98f2315e6277463d8ce51c3233bc50e9101201e378c70483ff1afe30c41b28cb712fe32e464e8b5b166a2d041858a430bce313c6a18afd1872365414b901b0a2d2c866258b0b18ea2c847c68c4f1db200243298c8d1ca6384455f8fc9203125fe6b08af31e462cd45ba854919e22d0448b8ca912fe312c79b8d471ac233bc50e910115e63c8c59a8b41122e32a44bf8c4b1e6e2d143af900f193a290c62790b907de38545ef8d451f2a35845ad8af31e462cd45a089171af23c845fa4f959cb629e476189730cfa3e545ca497f9ac22dcc7918af313ba31ec6728e19193a2d6c8808b3516ea15246788b41122e340c1b28ab3156e2c2c627897f17c631c24bfcc8718162d144bf8bc51f922bfc61990c31b212f8e6b08af31e462c2c6278b7313ba31ec6728e19193a2d6c8808b3516ea15246788b411a060d945598ab715fe2f8c6b08af31e462cd45dc8b5b16ea) (ReplayFast.packedGroup 6 0x246818365196e3c8c5a08bcd1f923e4c7ab8c4319722cdc5658a9093c33584677865b0a6a002459a8b750a923c8c5798cf116821f2408d8a6d15d62bc45358ae3202227845fc8b6720063b5c5018abb159631c459b8987146e313c71388690f0a2ca45978e1f1bd23e0c3838c3108623bd47c68b47171e30a43c48dd91872326c69f86711a3632546758c87193e2ebc84f4d3f9e462d041218d0306ca33e469f8d1319ad27866b08b351e462bcc80889e1130e31c24f0cd6113c2275c5418b351e462bcc8088cef15e2313c7138adf1d9630c433684311a022dcc6728fcb1a913b2e6b08b3519de3c8c579901113c22bc471384210a6a37a46384adf884214d456f4fcb9af231647918c7b194238b45a089c11c2a3c6c7e58e5d1af134067918b410486340c1b28cb71af2386465a8d91112a344c5e68d01170e3b2a4c3cc0516020fbc77e49e19ac22cd47918af3202233bc5368a6b1c3e27845a28a7b0e0e3bd45a3898716023bf24c3cd6114da29ac7918e1f13c22d144c38a9f1ac2340c1b28a7b19de1c1c77a8bdb1c3236445c78b351e462bcc80885351682090c65b8afd0ebe378c6274a9f966e340c1b28a7b19de1c1c77a8bdb1c3236445798b41196e313c7e48c37197232524c3c9e116e633944c34de39bc630c42188d131969374e7918b41122e285c61b89e293c335845368a6b1e46387c59a8af320222d0448b8b7315e227845f98dd3153e2a8c7138afd166e283460d8c251ac22cd44f08bf314da29ac7918e1f1ba62a7c60d8af319522a8c625901115e2389c57e8b3706be283455a821d157229fc60c8277187e27545a089171a0635e46bf912b186e3b746d08bb7215144ae6b08d0313c22cd455a821d15722fcc5368a6b1e46387c6e98a7f183209dc6bf83651f063644579901115e22a7c5518e2715fa2cdc602825b1dfa281461f912b1682166c65b8d7918b22dd45b98cb91a9234ac6508b7d19023b1c4ef89e51cba134472d878f185e3eac2188cb51fca116454e4fab9ac22cd47918af3202233bc32d853516821f2468183651bae378c61c8faa984b38646a48993186e2edc76e4dd3966a2fcc6008af315722acc57882a117ae374c7118c051c4d27868958a6d14d6387c6818365196e35e462c8b7516e6278459a8b750a9235e462c8bff17fa30945ad90011d8d309659a8bfd16ea34ac7a549e193c229b45358f231c3e33bc3c08b351682245c5ba8549141230941f98c551ac230941f98f231682245c6c08a6d14d6387c59a8af320222bc457e8e271de6396c5098c7098ab2cdc61b8c0b13c6321c62a8bb519420a847678e151e7235143b68e5a93c332e46a48d2b194238645be8ec71f0636444f08f23192e2df45a0860303a6340c1b28cb709a22e5c5d88f4b1cb62d943058d330e2e32d25b2cab516ca31c24f0d0c913c233bc3c08b3505423ce43b68f4a93c3396c5058d7918b2328476389e11e46325c5368a6b1c3e2cd467787811682046c6818365196e13445a990c91d9e0a8479c891f1b4632d27c1cc01166a2ae45598f8295fb301412d8afc9de735845368a6b1e46387c59a8af3202233bc32d87810aee2dd42a48a671a8a397c70a82a117ae379477990010ffa066c69b4c259ac229b45358f231c3e275459a8af3202233bc32d87810aee2d0448b8d7918b22dd42a48af114ce3b1c7628e1b1942321c6059001186e2cdc0cd8c251cb6153472e82a117ae379469b8b551de61ff47134c379ac22bcc7918ca903321e4c7984c259ac22b1453b8c01166a3c8c579901119de2acc55a8ab7184a197472a8c7121722bfc6278199166d2d6e7918b750a922d0448b8d791b0239748008e14a2572cd48958ba917e62ff4893512b94da29ac70f8c01166a2bcc677878115722acc578912b05422f5c79c8e23180a389c6e98d0306ca32dc5ba854916b63c8c5a086851af231646508e151d8e3514894876d186e396a895cf231682180c0e98d7918b22dd48958ca11c2a3b1c72e8a8b1a562a6c5b98d7918b244ac6508ec71c2a39745458d491c3229b45358f231c3e300410e8b351682074c681836515e62ae45598af1156a2a7c5518e27180a388c5ed8d9114fe306413b8d7f0f1e1eec6ae4a9b992e2ec42558b971c0d449e7918b41122e35e462c8b750a923d2c8008d2b1d8e28248934dd39ac22cd47918af3202233bc29a821d1eb231c45978de8a2533c8c5a0891716ea3d2c76791291a5529fe6b08b3515e63c8c5788a9f1546389c60290110cb615dc533802b14fe1dec6aa4a9f843a15dc59a8ab9156a299c54f512b843a15dc59a8d0306ca32dc5ba854915722ad45338cb9225628246438a9f1ac229b45358f231c3e2cd457990111682245c6548af118363b8c5518c4b1c4e1e4c602825b15fa2cda54fcd751b0e09dc53f4afd95fa3bf2551cd61166a3c8c579901119de14d410e857715722ad453380dd165e31c460c8de90ef629fa677cd610a6a08742bb8b3516ea15247918af319e2340c1b28cb716822dcc55c8a6d15662bc45358ab514ce304c6388cef1942351c63d8ce51c322a8c50e9011153e2a8c50e8a6d14d6374a54fccb92256321c5f98a9f1c3e300454b8a9b11ee388c6028c07189e389c6c88f5901ba3f245978c19033229fc59b877b0ebe382a551cd6116ea15247918af319e233bc6a38ca11826)))) (q (q (ReplayFast.packedGroup 6 0x318650e8d638ad241a2561ca2919ba2cd45ba854919e22ad461c8d77197e2b0c5314d7795d62b8c20c8f5c9a4b35845798b351e4640945fc8c4119522dd42a4901d166e05348348a1d225a400c76b8d250ac2312c6bb8f9ea0d3358451b8f2316821f245798ca915d62b8c8348c4b1616313c2f68f5717963d7280ecd6115e62cd47919025159e28a46468cdd16ea15245598af1156e2b2c57f8a691b2e3ab4329896d069e04cc6c1901d1b2a396461c8d631f3d39466b08af3166a3c8c8128bf91682340c1b2865312da39446308b7b225a424450e512d98ca20c43298b3515e62bc48964bab9ac23c8c57989b118e22cd48128bf91af231645ef8ec71ee62a445658b37029a280c4f04f739ac229ec5eb8b3517f22b3c7918b4115e62ae45598f730ca543066b08c7115e62cd4791902517f22b3c5a08ab915663254860865318ca20c45d58b3515e62bc454190a718fe44b450e4bab97be2f5c53d8f72a183358450589b115e62cd4791902517f231045a087c9195235e462c8a911dae2b2c59b8a37029a27847638e2d0f0a312c63f8bcc9ee73dcc8608e571e12313c5658bab18661c1c59b8f57143944b61508de9084244b25e6cd571aef30e452449e19e462d043428c829453358459a8f2315e600245148bff13c240946bb8bcd194238546618ea693c3358459a8a2917fe278450e8cef043a3c8c5a08af315722acc5788ab7222e328470a8d451986396c70f8c0117ae29dc8948e231dea2eac6028c331eaa31c46278e270a9e3d5c7ac8b3716462cb456690f09c3f358488b8ca11c2a35146618e5b145233bc10e8af31e4632a45368af114d6387c7a58d071ac631c45568c4b1c4e29e483f8acd0c023b0c66c507fa0fe278450e8f2316821f245718aed166d3d2e5ba89e1143a445c65090a711f62bcc7918a4720fe390c6958d391e9533664b98e0095db2bb466c505b9ac23c8c5a0891715e640cc0f8905aa25334e488b8ca120fe278450e8d7918b22dd44ea8e2d1e9644a412f8d2a9a73445c6508e151a8a330c72d8c71156a28a469c865d158a1db459a8bff19de1e045368ab314d62adc53c903d1a5e34ec70f884d154e2d8472a5091a12236446038107199d330e83f89e1143a3c8c5a086851af2316443889b1198641fc4f089dca22f358483f89e1143a08745ba85491e462bcc6788b41122e340c1b28cb71af2316465c91172066405c6438ae103e2118470d8e2d1cb6300c6b08af313c22874791903320fe282410e8b351682245c6548bb51b5a3b746258c1b1eb1300e65f8c7114521db459a8bff19de08745368a6b156a29e481e8d3b1c3e2ab46834a29a0fe278450e821d1a060d9465b8d7914522f3465c89bd202d28a66b089e1143a33bc0048b351e462d043428d7915e6328470a8d451cba28a45fc90251522280c5648e5b10962942514cd791942385472e8a2916ea2dcc6018d491a5638645458bb1192e35e470a8e5d13c2287410e8b351e462d040e98d0306ca316455c8ab51f06278450e8f231fce2d027c1d0a71c5a3e0c7a48d91019630646ae4a8b9806328454589e1143a3c8c7f38b40951741fc4f08a1d043a2cd47918b4103a6340c1b28d7918b22dd45b98ab9156a429c7168f83017e2a2c6a48d2b1c3236440658b871b9a303c25587bb1afe325a5e6cd6116e63c8c5798c7b19ca386483f89e1143a33bc0048b3516821f246548d0306ca29b45358bf9204a2a4476b8acb166e15a451b906918962c2c3c28c4f1c3e2f347c18d90a24f2cd46818ab9156a306660787bb1afd28a66b0907f13c228747918b41122e2bcc8198a289aff35fc13b8c1898073584650907f13c2287459a8f231682046c5d48bf317fa3b3c8778c0320fe278450e8d7918b2429c7168a83017e449a601c9c3138227140318e930cf141fe4f08a1d166a41fc5d48bf917fe2ff464a8d6116ea15247918af319e22d0448b8d0306ca32dc6bc8cb9206626f47728a0f1a3541fe6b08b4513c2287459a8f231682245c6818365196e2bcc6548d7915722acc83f8c03161630145808e2318963b444ea838117ae3bf462190251f762cdc5ec8ca11972285c674813104be42a25eccd6113c228745798f23166a41fc6028b4516023b441c08efd1f762cdc2b4902518862acc55c8c031c462f5c4ea824b17b22a046548b0b1896202c5a088a5122e340c1b28d7918b22dcc70a8e2d1cba16ac05f8dc51efe347c6398d489da32f645598ab9166a41fc6028c031c462e3c79189e1143a00246818365196e2d047688fb716ea15246788d469f6f38548538d451f6e07c434c8e5b1e52358459a8f2315e640946bb4f29997232525eccd6115e63c8c654907f1616312c5598ab9166a30146018e23168a2c044f08a1d1682245c6818365196e3e0c2d78bd91dfa37bc62190251f76385459b8ca11972285c674813103e23ca283fcb4513c22874677880b04961e0459a8b750a9233c45368a6b20fe35845798f2316ce313a83fd07f180e3e0c70f8ccf1bde351c70a507f9ac22bcc7918c4f1a060d945b9907f192937be7918b411af231f47f38e5c999f2f646f282c1199e37bc22a8deaa0ff31ec5e6907e96cf278450e8b3516ea15247918cf11682340c1b28d7916e632546a38c7b1c2a339470c8bcd1b22041c7c18e5d214e3f9e0318fe6979b278450e85ed19de) (q (ReplayFast.packedGroup 6 0x3c8c5798c9518f6339470c8b4514f243cc6278b411e1232dc65c8d61166e30dc7e48d91180e2dd42a48cf11a8e38545148d7918b22ae45598ab71802275445b8bdb1d5a38b43078dd3173e2ea45db8f93185a39741508a1c93373c246818365196e2bcc7918c951972358459b8a17186e2d1453c90f3189e28ec5e08b750a9233c46a38b4116e6266c85389c5136a161c7258b9f17462e945e58a269ac32bcc7918b4516ea15246788f091a060d9465b8c95197228a46468cdd166a2d0408d8fbb14d2180457f8d1b1b2a30e45224fbb9ac23eea819cd61206540466b09010989f35846274ca99ac232a2879ca2915662adc8794f0996ea15246788f0915062e9c07f8bdf1a8e3c8c5418f09174e03fc5378e1914da29ac72983af17be35e41138fb902be28746098b3517f228a466e8b750a9233c45a0811b03a637bc6b18ec5166e29a465f90ef17762bd48008b85224e381a5d3ca831e12304c7918b410d0a2e9c5b78d6118ae2e9c5418f09182628a45ba85491e4633c45a0868513ae1d2428c8a1d1e3e2bbc5688cbf1fce3a4c7648a5115192dbe5b7906f141622145288a1c974f2dd42a48cf11a8e315e5418f091c2a315c5ef8def0e922872541cf0914522a0c2f580951e3e2e9c78480950bd61b4c50e8c1315de2dcc7848c1313aa17ac04a8a291e3e43246728e190da6287454b8b3517f22b3c5ba85491e4633c45a0811b03a6340c1b28ab91566272c7848c130bd602545148f1f15a21b4c50e8f2316821a1452849cb9cb6351470d8e151392272c65f90ef177640046ac8d7d170a36447038c07224e345c71250c99e462d0408d86851af231645be8c7b21923d8472d8ca121de38b47fe8a9c9e6335845798f231952122c1928f309e1335847848a6d1e462bcc59a902517f243045648a910ca629ac88a8e5314ee2adc5598acf14523ab47aa8c6510622c341598c70961b29b45358e5314ee28a45af8b0d18e238245368a6b1ca628a47518af315e2299c85c8e59102e29ca784cd6114da3c8c5798b35204a2fe48608ac91522194c53591151ca629dc55b8ab3159e28a47568f551e122f6c5eb8b8f140a2d0445281d31a060d946bc8c5916e628747ab8d6114da3c8c5798b35204a2fe48608ac91522194c53591151ca629dc55b8ab3159e28a47568aff18e13d5e59b85691ac62d1485c8c4f0bda0c947ab8fc7173e364470c8ce5132631ec7a48ca11c0e36c44f58ec6a22b35845798b351e4640945fc90c115922a4432991151d8643046b08af3166a3c8c8128bf915922a446328831159e28a45af8ab3156e31c453c82b3172a3ab45578f551c113b0e50e8d63166e3b0c57f8c709d872b245678a2915662adc7568a7918e144566b089d715062b245798b351e4640945fc8acf14522dd42a48cf11682340c1b28d7918b22dcc55c8ab315e22adc5a28d4714f2385471691151d863ab46728c4f20a628147a08aff109a38642c38c75166e28741928ffb1bde3f1c6b650539592414a860ca2916ea15247918cf11682046c6bc8c5921823c7c638906f13ae3b5c5088d7918b2360c70a8e2d1a8a39744e28fe91cb5284664a8d471a36321c70a8e2d1a8a39744e189c51cb628448858da50cf1360e5ba854920013b5e6b08a8315e62cd4791902517f22b3c55c8ab315d62bc455a85611dae194c4b682ff1b063d646c38d751cb214245828e571f2e16bc769506f98e228a478f8ba714523c7c5ba85491e4633c48378cbf21663b145b98ca118f6339470c8ad1159e2cd45a0811b1a060d9465b90011fc635845798b351e4640945148c8d1a060d9465b89b113c230a40a68213166e32d45658aff212e36527f1ce5b16de397c8778a9d170a3f8c4d98cb5116e2f6c291824f210542ce6b08a291e3e2b445798b351e4640946468b4102361a1468183651af22bac5718d451cba396c5dd90991dc233ac61c8d77193e2cdc2ed8acb216541be7918b410d0a35e462c8e151d8e351472e8e5b136241ba5d3cb750a923c8c6788b4102361a146bc8c591a8e346c70a8ec71a8a397472d8bbb136228442688ba71dbe37e44d08a9ca18335845798b351e4640945ba854919e231c48608d451c2a351c5618d611a8a38545798b351e464094565901d1b2e3dcc7b44ac3966e2b0c6928d61158628dc5798b351e4640945fc8b410f9232a45ba854914f63dcc8018ed71f3e21a46258a431aae313c6148569070240c450e4d259ed234948968c609a4b35845798b351e4640945fc8b750a92400c76b85611f3d43066b08c7115e62cd4791902516ea15246788a6d14d6396c8608d471a4a2eac6b08d2516e63c8c5798ca118f6339470c8a0b166a40945fc8b410f9232a4681836514da29ac51b814d20d228741508c9b166a31047918b410f922f3264dcc4b1586326c3388cf90f12205c58e8de71d020db25d5cb371596365c3298f731ca543066b08e5b18e22bcc59a8f23204a2fe45b990c118f6339470c8bab1506429c7288a9116f635845798f231952396c5d58b3517f240946388b73218231ec6728e191506429c7288ed70f0a312c5218c4f138a270c50d89b11882340c1b28cb7146e28646968c7f196a0d7c58d8a489433358450c8af3166a3c8c8128bf916ea15246788b4102362dcc4cd90031dae346c2b089f5190e39045d789f3213e391a5bdcacb166d) (ReplayFast.packedGroup 6 0x2d0448b8d0306ca32dc6bc8cbf1d9e385465c8d451b163c8472d4b79940e2cd45ba854919e235e462c8cbf1d9e3b1c78d8b79190d2b165148cdd166a2ad45628a629a57281c5a28f091452337459a8f2316821a146818365196e35e462c8b7516e62ad465c8d491a5632847678a6516fa270c5fe8a63137e2b1472d89b1029a320c7168fe91a5a3e447ea4e0d940e2d147848a29191a337459a8b750a923c8c5798cf116821a146818365196e35e45b98fbb14d22bfc7068cbf1d9e3d846ca86e31c2a32e46728acd1a8a386472d8cf91e424052503cb451452323459a8f231682245c5798ca91a060d945038d77166e3eec5228f3b1dc22ed45a18ee51896304c5858c4f1f9235dc59b8b3f15fe31c259fcd77166e2cfc5228ee11e462d0448b8b45140e2ed477284611cb62b344f18d7918b2416c71689bd18262bcc79d8b351f7628a46468b5f16ea15246788d95187232645ce4fc9943a31c457f8fc9178230e47778e0d1f022c9469b8b2a97832bcc7918ca91dc229145a08917168a2ed45a18c4b1616313c51d8c71140e3b745e089f502362bac5718d5f123233ac7208c9f0b6e267269bceaf1a6d2e765bb8c709dc33cec5798f23166a35dc59b8fbb168a3c245148c8d16821a146818365196e35e462c8b75197234ac7708ca116fa30e45ce8d95159a396c4d88c7f1a060d945b98f091a9238645798f2316ea34ac5be8d77166e3cec59a8fbb145232347708c391dde2e746ca8acd1cb62d043428b45213233e465b8cb50862301263fca1d18fe35047164f3b9aee2cdc79d8a1d0ebe31c279dca45168a281c7918b41122e2cfc79d8d77166e18046384f3b9cb63cec5da8b4c9e7735dc59b8b451e123c8c5a086851a060d9465b8b731a923b8470c8eef196a012c84c8cf8967f29145a28a071e123c8c5a0891716ea2df46958ae120b6386a522cd77166e2d147848f2316821a146818365196e2bcc5ba8a451dde2cfc70c8cb51e7624441ec804b143a33e481990991a562df472d4f3b9e76291461c8af31e462cd46bb8b371f762d145038f09145232346818365196e35e462c8b751b2a2b344f08b451aee2cdc5148c8d15e63c8c59a8fbb148a30e47068f3b1b2a2b346818365196e3bbc59f8cb51c32305c7558b410d0a2dd42a48aeb0862301457b8cf9165a3bb484c8d171cb63d646a290011c29278650e9033197234ac6508b7d1cb621c463f89b113c238b2602ca29191a2bcc7918b351f7638346388ca915d61b8c6258a43189e30141f78f0319823e5c73f8831096e382c6eb8d37069233ea59fcf3b148a30e45798f23166a35dc59b8fbb168a3c245148c8d1682245c6bc8c5916e633946a48a6516fa31ec5da8b3f1942270c33c8e2b1e462dcc7848d4915e640cc50e8d77166e1d7c6384e2b9b2a2b3472d8e2b222638b279dcd77166e2bfc6384b9d95fe31c2777caeb15c6176c7ae4a459e462d0408d8a451dc33c246818365196e3c8c65c8ca113862dd46958a65168a281c5a0811b15d62b8c7708eef19d62e7c5ce815b193e3cec33c49c39af231644e189c91c5935de5a28f2316821f245798ca915d62b8c6bb8c29146630a47918b4102362d146bb8d9f140e27d478487c91a060d9465b8af3195235e45ba8b7315d62b8c5e18a43146a312c4d58db7188630dc7988a55197235246958a1d19d6328464b8c9f1c2a3c1c18a90ef166a03745f98e191a060d947918b4115722acc1508b7917be30045eb8f6f180e422c6c850ef9cba43bc5dd89b90cf128ce6278b0b1896355c5198ceb193d314e61b8b42985330a47918b4102362d146bb8d9f140e305c7848b350f92340c1b28cb715e632a45ba8b731ac61adc3fd8a1d202236ac61b87b3197235246958c531942386465a8c9719f210c45b18b3517e62d5c7918af32022037440b8de7088207247418d211eb23554638893b168e29e45ef870718d12d8e6258a4316c6313a6d5ca37168a3c8c5a087c915e632a45758ae31b560d7c6258ceb1616327c6278bcb215a392a5a2cf2316821f2448b8b45192a2f045078b37146e30dc50b8e4513ea35dc5da89ab1b6e36ac76e87e90ff6297c7208ef113e60f22722cc95141e2cdc50b8c37146e39144cd8a2919ba2cd45ba85491e4633c45a087c9156a346c64a8a0f166e285c61b8a371c8a28a466e8b3516ea15247918cf116821f246818365196e2dcc55a8d4516fa38546728cbf17fa298c76a8c391f7e32d268dce5b029a36dc68d8c3914c5283e5148cdd166a2dd42a48cf114d2346c5a28aff15e63c8c59a8fbb192a39145148c8d1682046c5078c291b2a30e45224a0f992a283c4cd8b750a923c8c6788b410d0a35e46a38e151a8a396c4d88f211b5d32567848d0306ca32dc65c8c949c8b3c246818365196e39145ba854919e2351c5e08a0313362dd42a48f2319e22d0448b86851af238546a28e5b13623c845638b9b175a2ed45738b37146e053461b8b99135636a46748ee31e1a27b47744ac79af2266c70a8d451cb63c844d88bc114062dd42a48f2315e633c45a0891702361a146548ee51b1630dc6258b3716162b1c6278d1b147627d44d58e411e1a443476f8df91b5e1e6c4d080db1351391665c8c9493373c245ba85491e4633c45a0811b1a060d9465b8c951972266c5668e45166e35dc522499b93362cd4681836516e6))) (q (q (ReplayFast.packedGroup 5 0x32fc7b08e1519ca351465a89c3182236047f28bd11c5a3b1c4e28fe9151a10a45bb4fbb9b562cdc7dd8a69197e3c6c4e18a1d15c238b447d8e429e372d147918b41122e30446c08f1b1fd9270e6818365196e3aac59a832b16e6281c6bc8a2919ba29a47b08ce5196a2dd42a48cf1197e38546a289c30ebe2bfc5a28ea916be31645598aeb156e2b8c72e901117fe356c4e089c51a5a3b1c72d881d14f22b347008ead154e2abc5f38de5194a37a2755ca0714523aac6468b3516ea15247918af319e232a46bc8aeb156a31f46958a03197e38544c48b371f762bfc6059033143a2c543af8e0d1b2a312c57b8acd180a362c1508fd898172ad45038c7d14063b3c5ba85491e4633c465f8d2b168a2cd45a089171816321c5f98ee5173e2edc7714ee5956a262459b8a0716ea15247918af319e231f45018cbf1c2a35146958b451682245c6548d791dca2d0c7908c4b1cb618047064989956a31f46958c371b55280e6958ab51452337459a8a69166e30dc6d54d2b956a281c7848a2919ba2cd46818365196e32e47678a691a562cda55aca07168a3c245148cdd166a340c1b28cb7156a280c5048a63131131f65038f091452337459a8d0306ca32dc63e90f31752281c5148cdd166a31045ba85491e462bcc6788ca91af22edc6508c3720662cdc50e8a690ebe32fc7068e151896292472e4ca1a1e62edc5d48b9f140e28a466e8b3516ea15247918cf116821a146818365196e35e45b98ab51dc6328465f8c7b14d226fc5628ce5166e3d7465a891f1cbe396c7d989b1029a36bc1c290a898fb32e46958ecf14d22cda7d9cb451e462d0448b83f31f653d765758ae301da3d72808cb351e462bcc8088d791cba31f4150902a9dc72d1459a8f2316821a145798ca91af2316470a8d451cba3b8c6258b0b189e28ec7258f931866161c0338191143a38b48539011192629ec81882b31cb53b8e5a28b3518823c8c5a089171af2316406a8a491dc62b840f88e2ca1e728a466e8b3515e63c8c65490f3140e3c245148cdd166a2dd42a48f2315e633c46818365196e32a45a08a4318963d945798f231952290c6258a3b168a2d043e489171ac628746958c371ba63b9476e8c0b1b7228ec5e18b451e462d045758ae3101233ac64f8a2f1726019c7254db99b7205345bc8145158a396c5038a2919ba2cd45ba854919e2340c1b28cb716e62ad46a28b7d1c36385467288bb197e32d472f8bfd123e26fa7b2cb3714d2383465f8ecf0ebe180470a8cb9143a35147b28e5aa1e7313c5858c4b21e62d147918b41122e314c69550f3966e29a46c58acd14f243ca6c5ca071e122dd42a48f2319e2) (ReplayFast.packedGroup 2 0x30e45a087c919522bac5718a370d6e355c6258b0b19d6313c8498c9e94132d145048eab1872281c5148cdd166a2dd42a48f2315e633c45a08917148e35e462c8fbb168a3aac5038a291d4233745af8b3516ea15247918af319e22d0448b8d0306ca32dc6bc8c5916e6299c6218c3720662cdc50e8a690656)) (q (ReplayFast.packedGroup 1 0xd9465b8eab1872282465c8ecf14d22cdc5068dab168a2cd45148cdd140e3c246818365196e2bcc7918a0919723b3c5348b3716e6352475587f3196a) (ReplayFast.packedGroup 0 0x31c45038b451e1228a466e8b351a06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40040080000000000000440000020000400000000000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40040080000000000000440000020000400000000000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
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
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j7.mpr trivial)
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  exact peel_all [8,58,77,102,106,163,174,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b38,b51,b53,b81,b87,b93]) rfl
