import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 87421577420827)) (leaf 121509793849421)) (.fork (leaf 4473317) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4407695)) (leaf 106113677910169)) (.fork (leaf 136901614297269) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53025075)) (leaf 114912858317001)) (.fork (leaf 15940171481205268579) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4342099) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 15971647750865510403)) (leaf 16480616639220310139)) (.fork (leaf 99509896388629) (leaf 466194883345))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4555257)) (leaf 35737416605713)) (.fork (leaf 4432411) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 120406926254107)) (leaf 452368769771)) (.fork (leaf 448207512287) (leaf 140203907735759))) (.fork (.fork (leaf 139105067245789) (leaf 471966950177)) (.fork (leaf 40134925950981) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53221707)) (leaf 62129454227497)) (.fork (leaf 124802288099427) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4260137) (leaf 473711993635)) (leaf 58384669)) (.fork (leaf 130) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4555261)) (leaf 56892171)) (.fork (leaf 123709890896077) (leaf 55810695))) (.fork (.fork (leaf 138003407790235) (leaf 62129722466349)) (.fork (leaf 54303183) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 46734412161093)) (leaf 131407277777123)) (.fork (leaf 4522451) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 43756789853) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 112713163448397)) (leaf 56138415)) (.fork (leaf 141303956250817) (leaf 116008879808643))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 137997098901611)) (.fork (leaf 58384717) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 4358445)) (leaf 45501833335)) (.fork (leaf 822053845287203943693542834188) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 85218258296859)) (leaf 139104127393965)) (.fork (leaf 4522457) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1010224360840251973481320742936)) (leaf 53942691)) (.fork (leaf 127007083520135) (leaf 54319569))) (.fork (.fork (leaf 47832447049751) (leaf 139103053717709)) (.fork (leaf 35736342732817) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 40134926082057)) (leaf 114912724066449)) (.fork (leaf 54909465) (leaf 437737251523))) (.fork (.fork (leaf 54352341) (leaf 62128917192781)) (.fork (leaf 52883652708) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 836910939368709853920291733522)) (leaf 4424093)) (.fork (leaf 110511187435657) (leaf 58384719))) (.fork (.fork (leaf 53565813) (leaf 56711925)) (.fork (leaf 464718308107) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4424089)) (leaf 123705863954577)) (.fork (leaf 457201197817) (leaf 4440565))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489665)) (leaf 24740957888517)) (.fork (leaf 4506001) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 138005287166179)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4432411) (leaf 472235418401))) (.fork (.fork (leaf 136905372803241) (leaf 43432789794823)) (.fork (leaf 457066963705) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 72018481422339)) (leaf 822024830477183337389646970892)) (.fork (leaf 139103322218653) (leaf 55417431))) (.fork (.fork (leaf 52228882915343) (leaf 4538755)) (.fork (leaf 1104319288879598739917588643902) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1129071441495734758279226654792)) (leaf 4440493)) (.fork (leaf 11545476112387) (leaf 4538781))) (.fork (.fork (leaf 54663675) (leaf 110512261177481)) (.fork (leaf 98416693764227) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4227369)) (leaf 66526426865737)) (.fork (leaf 1178595087991454503741959667804) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 4506097) (leaf 4555255)) (leaf 136903762026697)) (.fork (leaf 473577759523) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 12644987756547)) (leaf 85214231765019)) (.fork (leaf 443643552467) (leaf 56335047))) (.fork (.fork (leaf 4571561) (leaf 117110136316053)) (.fork (leaf 4522421) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 30239724216359)) (leaf 46843117578)) (.fork (leaf 64328477483107) (leaf 139105066262651))) (.fork (.fork (leaf 119311441764505) (leaf 106115691372703)) (.fork (leaf 665) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 125909316690019)) (leaf 91819355463811)) (.fork (leaf 52212482138) (leaf 54893079))) (.fork (.fork (leaf 55614063) (leaf 99513654485043)) (.fork (leaf 4497955) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 469148033815)) (leaf 35737953542169)) (.fork (leaf 44535388905489) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4489723) (leaf 138003542139035)) (leaf 4309293)) (.fork (leaf 95111849844781) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 643)) (leaf 990414901474535384244131266576)) (.fork (leaf 22541129293829) (leaf 66528440148023))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 475322802985)) (.fork (leaf 99517413531813) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 137996964618331)) (leaf 4210999)) (.fork (leaf 55269957) (leaf 4243757))) (.fork (.fork (leaf 139104664330421) (leaf 68725718491165)) (.fork (leaf 1129071441495703231432567619656) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 141303419248833)) (leaf 671)) (.fork (leaf 1188499817268455153417153937504) (leaf 123709890863261))) (.fork (.fork (leaf 120407060602907) (leaf 4440517)) (.fork (leaf 95111849811981) (leaf 5218508))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 454113813233)) (leaf 58006419)) (.fork (leaf 62125695672361) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 129207850852451) (leaf 871577492225609516479219892256)) (leaf 792339655980340863884071403552)) (.fork (leaf 55073325) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 46173003905)) (leaf 99513654485013)) (.fork (leaf 641) (leaf 476665144109))) (.fork (.fork (leaf 4538769) (leaf 467805692693)) (.fork (leaf 35737416605737) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 34636696870927)) (leaf 4522491)) (.fork (leaf 44) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 476933612333) (leaf 55827081)) (.fork (leaf 437603017411) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 118207768879239)) (leaf 85218258313243)) (.fork (leaf 1228113899115946189564484649072) (leaf 140204578791547))) (.fork (.fork (leaf 22541129293831) (leaf 4358465)) (.fork (leaf 132505178546321) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 445120127705)) (leaf 136904298930377)) (.fork (leaf 827006209980988204657079271438) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4456849)) (leaf 121510062301261)) (.fork (leaf 4276533) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332555702301)) (leaf 139105067163771)) (.fork (leaf 464449839883) (leaf 38521659407))) (.fork (.fork (leaf 44964896879) (leaf 140202699579551)) (.fork (leaf 4506061) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4440501)) (leaf 138004616012003)) (.fork (leaf 112713566101581) (leaf 84122371432583))) (.fork (.fork (leaf 48453926946) (leaf 54431396159491)) (.fork (leaf 114912858284177) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4260113)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70926621089897) (leaf 26941189365801))) (.fork (.fork (leaf 72022507954179) (leaf 141303956119745)) (.fork (leaf 139103322218701) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4538849)) (leaf 4522397)) (.fork (leaf 42334217707533) (leaf 4571545))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 123709085573321)) (leaf 106114751766697)) (.fork (leaf 112711552868493) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 112707257475149)) (leaf 58383297)) (.fork (leaf 45636067449) (leaf 26941055115281))) (.fork (.fork (leaf 58384741) (leaf 742796666782183246296282071052)) (.fork (leaf 55401045) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 649)) (leaf 45631544647683)) (.fork (leaf 4440475) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 141304224686273) (leaf 4506089)) (.fork (leaf 85214231748619) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 29139004465157)) (leaf 599)) (.fork (leaf 58384693) (leaf 47782756376))) (.fork (.fork (leaf 48930482233353) (leaf 68725987057741)) (.fork (leaf 569) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 67627817787491)) (leaf 1084509830362490931464203714614)) (.fork (leaf 70927023349823) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 58384681) (leaf 103916265447477)) (leaf 97318390243373)) (.fork (leaf 841863304062539150880236142612) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 119311441272983)) (leaf 1109271653573455062324326301760)) (.fork (leaf 88521223381137) (leaf 440556167885))) (.fork (.fork (leaf 112706183635021) (leaf 1010224360840251973481186525208)) (.fork (leaf 53331750395977) (leaf 4407723))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 990414902064898750246649167888)) (leaf 454248047345)) (.fork (leaf 50601672770) (leaf 54548973))) (.fork (.fork (leaf 53926305) (leaf 136905641074869)) (.fork (leaf 123709622493385) (leaf 54368727)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 1228113899115955198962762645616)) (leaf 136901614280857)) (.fork (leaf 138004481728715) (leaf 134702322327605))) (.fork (.fork (leaf 16480603444543774819) (leaf 72022508003331)) (.fork (leaf 4489643) (leaf 127008828350631))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 43435608825863)) (leaf 443509318355)) (.fork (leaf 469013799703) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 56679153) (leaf 458677773053)) (leaf 125909315919971)) (.fork (leaf 4424129) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 106115557138605)) (leaf 473443525411)) (.fork (leaf 53823291506) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 49796268086) (leaf 18143888220177)) (.fork (leaf 39033266823171) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 99509359386645)) (leaf 58384685)) (.fork (leaf 1049843277800734667185862017064) (leaf 64328208916533))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 15976151900248694787)) (.fork (leaf 455456154355) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 141304224768237)) (leaf 53332287332425)) (.fork (leaf 121509793800269) (leaf 4506027))) (.fork (.fork (leaf 88521357598865) (leaf 4555199)) (.fork (leaf 129208120270947) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 673482905652448238364382052364)) (leaf 106114751766673)) (.fork (leaf 55528894341157) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 42145980485) (leaf 55531042086981)) (leaf 110510650499207)) (.fork (leaf 101716973494325) (leaf 16476112489837125755)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 57629541)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4456905) (leaf 4440499))) (.fork (.fork (leaf 136901614280873) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 97318389293101)) (leaf 469282267927)) (.fork (leaf 53008689) (leaf 4555189))) (.fork (.fork (leaf 17044108140551) (leaf 1109271653573446052925511303232)) (.fork (leaf 792339658304644129070137081888) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 87421711769627)) (leaf 455590388467)) (.fork (leaf 70927023611969) (leaf 48933972287513))) (.fork (.fork (leaf 123709085573265) (leaf 130305886822477)) (.fork (leaf 134702322458677) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 72019286745091)) (leaf 67627146567723)) (.fork (leaf 53205321) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 53332287348761)) (leaf 1129071441495734758279361364040)) (.fork (leaf 583) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 86322064891931)) (leaf 101717107974313)) (.fork (leaf 4489725) (leaf 5014111))) (.fork (.fork (leaf 95111044505613) (leaf 69825498701855)) (.fork (leaf 139103053652125) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 139104664461493)) (leaf 4588001)) (.fork (leaf 127008828317795) (leaf 4456873))) (.fork (.fork (leaf 4456857) (leaf 54335955)) (.fork (leaf 473846227747) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 132506252353737)) (leaf 911196409186092209084383756336)) (.fork (leaf 95117218521101) (leaf 137997233119339))) (.fork (.fork (leaf 42682916941) (leaf 4440451)) (.fork (leaf 4587977) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 62126769446957)) (leaf 439079592649)) (.fork (leaf 4334095) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 51809779796) (leaf 112705378295877)) (leaf 4522389)) (.fork (leaf 55530505150469) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 53762445)) (leaf 137996964552795)) (.fork (leaf 53332555767837) (leaf 139104933028021))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4235779)) (.fork (leaf 62129453998121) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1049843277800703140339202981928)) (leaf 436126442177)) (.fork (leaf 53332689936415) (leaf 4440549))) (.fork (.fork (leaf 99513654485029) (leaf 99513654550581)) (.fork (leaf 86322065793051) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 119311441666201)) (leaf 140204444672231)) (.fork (leaf 4473335) (leaf 53328528793617))) (.fork (.fork (leaf 7194383321030331514884) (leaf 100615582834823)) (.fork (leaf 44535388905541) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 625)) (leaf 4440573)) (.fork (leaf 1010214688548219814063071363096) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 4563499) (leaf 33538661785629)) (leaf 54680061)) (.fork (leaf 4424105) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 443777786579)) (leaf 52231030431771)) (.fork (leaf 128106594902153) (leaf 54628696190))) (.fork (.fork (leaf 134702591025205) (leaf 141304358969537)) (.fork (leaf 139100905971885) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 56875785)) (leaf 4358525)) (.fork (leaf 4276565) (leaf 139104127590573))) (.fork (.fork (leaf 128108608430249) (leaf 43488321625)) (.fork (leaf 68727329169461) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 110512261243017)) (leaf 132506789159081)) (.fork (leaf 57416523) (leaf 50467438656))) (.fork (.fork (leaf 123709622493337) (leaf 54729219)) (.fork (leaf 48934106603603) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 58219437)) (leaf 4325661)) (.fork (leaf 106113677861009) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 435992208065) (leaf 140204577906811)) (leaf 57269049)) (.fork (leaf 91818818592899) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4465183)) (leaf 4555235)) (.fork (leaf 4325697) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 442301211343) (leaf 138005152948451)) (.fork (leaf 123705863938193) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 121510330736797)) (leaf 1188499817268446144018875940960)) (.fork (leaf 57105189) (leaf 53328528777233))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 55024167)) (.fork (leaf 72019286728707) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 1105924)) (leaf 53582199)) (.fork (leaf 132506789388457) (leaf 62129722662957))) (.fork (.fork (leaf 51407077454) (leaf 136903762043081)) (.fork (leaf 52822711) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 46574649350)) (leaf 911196408632676376074215096368)) (.fork (leaf 453979579121) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 42817151055) (leaf 54499815)) (leaf 40133315338247)) (.fork (leaf 655) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 35736342732825)) (leaf 127005875314855)) (.fork (leaf 56187573) (leaf 57252663))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4571563)) (.fork (leaf 1119166712108040132263515553860) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136904835915945)) (leaf 120407194820635)) (.fork (leaf 4530727) (leaf 4456897))) (.fork (.fork (.fork (leaf 57285435) (leaf 4473257)) (leaf 119311441764553)) (.fork (leaf 70926889525345) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 464584073995)) (leaf 103915996749877)) (.fork (leaf 123709085556881) (leaf 4407707))) (.fork (.fork (leaf 4440533) (leaf 40133315338245)) (.fork (leaf 68725718556749) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 130306155323469)) (leaf 43432789811215)) (.fork (leaf 42686259806) (leaf 55990941))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 44535120011273)) (leaf 72018749874179)) (.fork (leaf 4555177) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 66528037642313)) (leaf 30238650343447)) (.fork (leaf 4588017) (leaf 4473271))) (.fork (.fork (leaf 109411004637315) (leaf 15935667331822084195)) (.fork (leaf 4407759) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 133606435217507)) (leaf 87421443301511)) (.fork (leaf 117111747322053) (leaf 4456929))) (.fork (.fork (leaf 94018647187587) (leaf 90713266429989)) (.fork (leaf 57449295) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 66528305913909)) (leaf 26939175854089)) (.fork (leaf 76425118900227) (leaf 452637237995))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141303956185305)) (.fork (leaf 98) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 82] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 114912724066501)) (leaf 87420906365063)) (.fork (leaf 105014032031895) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4292893) (leaf 136904835899561)) (leaf 87421577486363)) (.fork (leaf 56908557) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 26940249612297)) (leaf 134705544077493)) (.fork (leaf 66527500738601) (leaf 62127843418185))) (.fork (.fork (leaf 4571585) (leaf 53002939)) (.fork (leaf 468879565591) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 577)) (leaf 4407719)) (.fork (leaf 137997233119323) (leaf 70925010083873))) (.fork (.fork (leaf 62127843418129) (leaf 476799378221)) (.fork (leaf 100615985488007) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 58384705)) (leaf 467402990357)) (.fork (leaf 437334549187) (leaf 226))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 461630923525)) (leaf 40134925950983)) (.fork (leaf 53795217) (leaf 57826173))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 49259331630)) (leaf 41877512257)) (.fork (leaf 57729259741193) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 123705863938201)) (leaf 250)) (.fork (leaf 4374813) (leaf 22541666230281))) (.fork (.fork (leaf 18143082831881) (leaf 106115691389111)) (.fork (leaf 645) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 138005018534011)) (leaf 122608365592731)) (.fork (leaf 4456839) (leaf 24740957921293))) (.fork (.fork (leaf 4538779) (leaf 56859399)) (.fork (leaf 80814775779332) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 132507057823917)) (leaf 4473301)) (.fork (leaf 140204578824383) (leaf 467671458581))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53401953)) (.fork (leaf 55253571) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 123709085556937)) (leaf 70926620958785)) (.fork (leaf 92918464454791) (leaf 133))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 7129)) (leaf 4227357)) (.fork (leaf 99517816021045) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 62125695688749)) (leaf 55958169)) (.fork (leaf 58022805) (leaf 124801751228515))) (.fork (.fork (leaf 139105067229307) (leaf 452771472107)) (.fork (leaf 615) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 827006209981051255601953849414)) (leaf 4260161)) (.fork (leaf 48051224604) (leaf 4522489))) (.fork (.fork (leaf 16079800114231795843) (leaf 124801348558915)) (.fork (leaf 35738356211759) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 54843921)) (leaf 18144022437905)) (.fork (leaf 128108608643271) (leaf 132506252353681))) (.fork (.fork (leaf 17043571204103) (leaf 136903761928345)) (.fork (leaf 52229017165851) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141304224686305)) (leaf 140202833862815)) (.fork (leaf 58203051) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 109410601984131)) (leaf 4268551)) (.fork (leaf 4555201) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 66524279119897)) (leaf 55056939)) (.fork (leaf 132503030833297) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57056031) (leaf 4522493)) (.fork (leaf 58186665) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1247920940039705221737177874552)) (leaf 110512261111943)) (.fork (leaf 1079557465668652625655670014100) (leaf 51272843340))) (.fork (.fork (leaf 123708011454609) (leaf 38655893521)) (.fork (leaf 132507057627309) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 99517815234611)) (leaf 53331750412365)) (.fork (leaf 132505178595533) (leaf 432904823479))) (.fork (.fork (leaf 56548065) (leaf 128108608643239)) (.fork (leaf 124808194449539) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 42334217674757)) (leaf 4555181)) (.fork (leaf 4473321) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4227393) (leaf 657)) (leaf 4522465)) (.fork (leaf 4497955) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 113810124972175)) (leaf 4596271)) (.fork (leaf 31339638497305) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 55220799) (leaf 8246941245443)) (.fork (leaf 68726792233005) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4522395)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4555179) (leaf 62129856700463))) (.fork (.fork (leaf 70927023808577) (leaf 4555191)) (.fork (leaf 121509793341517) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 633)) (leaf 67627280851043)) (.fork (leaf 4407711) (leaf 124808731320451))) (.fork (.fork (leaf 67626206978075) (leaf 133606032564323)) (.fork (leaf 137997233119347) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53331750395921)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905641205941) (leaf 4587993))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 55089711)) (leaf 822053845287149898848545570828)) (.fork (leaf 138003407855771) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 99509896421429)) (leaf 4596271)) (.fork (leaf 29138736029701) (leaf 99513654517813))) (.fork (.fork (leaf 35738356211743) (leaf 53746059)) (.fork (leaf 138005018599603) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 5021876)) (leaf 4473241)) (.fork (leaf 4571549) (leaf 53188935))) (.fork (.fork (leaf 55530505183301) (leaf 990414902064898750246649135120)) (.fork (leaf 1044890913106887354177939357734) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 124801751212099)) (leaf 5218380)) (.fork (leaf 16079734143533146123) (leaf 70926084087873))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 757673105447744466510940487698)) (.fork (leaf 965653078595662189055595044870) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 447939044063)) (leaf 57088803)) (.fork (leaf 623) (leaf 56498907))) (.fork (.fork (.fork (leaf 53598585) (leaf 931005867666333557036501762104)) (leaf 4358451)) (.fork (leaf 53959077) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 88521357615247)) (leaf 70927023743073)) (.fork (leaf 113809185431687) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 122) (leaf 125907840344261)) (.fork (leaf 24740152582149) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 85221748859011)) (leaf 4407743)) (.fork (leaf 99515801968661) (leaf 4424081))) (.fork (.fork (leaf 62125695672337) (leaf 56351433)) (.fork (leaf 101716973658265) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 47380054034)) (leaf 123709890928845)) (.fork (leaf 4588027) (leaf 133606166782051))) (.fork (.fork (leaf 53017886822) (leaf 4555265)) (.fork (leaf 99509627953173) (leaf 67627415068771))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 105014032031887)) (leaf 639)) (.fork (leaf 444985893593) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 585)) (leaf 4407803)) (.fork (leaf 140204713140347) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 43433863536647)) (leaf 42336097181701)) (.fork (leaf 57613155) (leaf 29140078338053))) (.fork (.fork (leaf 4407791) (leaf 681)) (.fork (leaf 135805189939383) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 55040553)) (leaf 629)) (.fork (leaf 99516339658901) (leaf 58384657))) (.fork (.fork (leaf 25841275035655) (leaf 123705863905425)) (.fork (leaf 80823433846787) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 57432909)) (leaf 871577492225609516479488393296)) (.fork (leaf 4538777) (leaf 4972590))) (.fork (.fork (leaf 130307497500845) (leaf 1158778375661147563935220793428)) (.fork (leaf 140204578857083) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4555237)) (leaf 1143928535060736335292688089166)) (.fork (leaf 851768033450251791294590943256) (leaf 478410187567))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115288703129)) (leaf 46440415236)) (.fork (leaf 48856629288) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4366867)) (leaf 103915996995637)) (.fork (leaf 25840603750407) (leaf 125906229502117))) (.fork (.fork (leaf 4506083) (leaf 88521357615255)) (.fork (leaf 141304358772929) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4563499)) (leaf 72022507970563)) (.fork (leaf 58384725) (leaf 13745036271623))) (.fork (.fork (leaf 100616656707719) (leaf 136904835915977)) (.fork (leaf 35737953558581) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 1158785629363652716749034913876)) (leaf 70926889394241)) (.fork (leaf 68727597867061) (leaf 4243797))) (.fork (.fork (leaf 57465681) (leaf 47245819920)) (.fork (leaf 54876693) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 985462537371051437238592258062)) (leaf 53332555767885)) (.fork (leaf 4587981) (leaf 39192829977))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4407779)) (leaf 435857973953)) (.fork (leaf 593) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 22541666164741)) (leaf 841863303177095435342177665044)) (.fork (leaf 120406926319643) (leaf 51132995575837))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 117110136348821)) (leaf 141304224555201)) (.fork (leaf 53330676293663) (leaf 41743278143))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48185458718)) (.fork (leaf 54532587) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 56515293)) (leaf 25839664226311)) (.fork (leaf 85214097530891) (leaf 141304358969585))) (.fork (.fork (leaf 58384665) (leaf 66528306044981)) (.fork (leaf 53332690001951) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440571)) (leaf 56171187)) (.fork (leaf 53330676293661) (leaf 54483429))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 747768376060022817247728025614)) (leaf 16476099295160590435)) (.fork (leaf 101716972740661) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1208304440598833875863278780520)) (leaf 653)) (.fork (leaf 693292364427837485998026178580) (leaf 113810124955783))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 5021748)) (.fork (leaf 434515632827) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 123708011454617)) (leaf 448073278175)) (.fork (leaf 990414902064898750246514917392) (leaf 58384765))) (.fork (.fork (leaf 56367819) (leaf 4506063)) (.fork (leaf 1059748007188411278803332268172) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 137997098901595)) (leaf 112707257376845)) (.fork (leaf 631) (leaf 4211027))) (.fork (.fork (leaf 31339772813353) (leaf 4473289)) (.fork (leaf 1015176725534081272640691126410) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 16084304263614980227)) (leaf 4530727)) (.fork (leaf 132506789404841) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4588005) (leaf 47832447000599)) (leaf 55433817)) (.fork (leaf 4473315) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4440525)) (leaf 4456953)) (.fork (leaf 136904298930329) (leaf 123708011454621))) (.fork (.fork (leaf 70926889525313) (leaf 55777923)) (.fork (leaf 54494462076) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 58384737)) (leaf 67627683438675)) (.fork (leaf 4972718) (leaf 4440469))) (.fork (.fork (leaf 4571523) (leaf 1168690358751333830316596461656)) (.fork (leaf 56531679) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 51129505521691)) (leaf 74225826193411)) (.fork (leaf 58399683) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 42414448713)) (.fork (leaf 134705812644067) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 92919001325703)) (leaf 4587989)) (.fork (leaf 461496689413) (leaf 4407751))) (.fork (.fork (.fork (leaf 54696447) (leaf 53975463)) (leaf 4301323)) (.fork (leaf 58384761) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4268551)) (leaf 4571547)) (.fork (leaf 439213826761) (leaf 132506789404873))) (.fork (.fork (leaf 40132468775) (leaf 26941189365777)) (.fork (leaf 5014110) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1109271653573455062323789299776)) (leaf 51944013910)) (.fork (leaf 140204578660475) (leaf 463107498759))) (.fork (.fork (leaf 106115288719541) (leaf 85221614641283)) (.fork (leaf 4342093) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 437468783299)) (leaf 119309428007063)) (.fork (leaf 4227417) (leaf 128108474425541))) (.fork (.fork (leaf 107211712913411) (leaf 132505178579089)) (.fork (leaf 1247920940039705215139034103928) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53332287348821)) (leaf 136904835801289)) (.fork (leaf 575) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 841863304062557166928214392852)) (leaf 141304224751809)) (.fork (leaf 57039645) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4506057)) (leaf 4571537)) (.fork (leaf 129207986053219) (leaf 4505987))) (.fork (.fork (leaf 44535523156041) (leaf 106113677893785)) (.fork (leaf 57645927) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4505991)) (leaf 445254361817)) (.fork (leaf 35737416622125) (leaf 4334095))) (.fork (.fork (leaf 450892194535) (leaf 1247920940039705221737177612408)) (.fork (leaf 138004481663099) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 1188490447982663666200514658400)) (leaf 4456945)) (.fork (leaf 458543538941) (leaf 460154348287))) (.fork (.fork (leaf 47834058006599) (leaf 80823165411331)) (.fork (leaf 35736342749201) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ac4ba821096572c3c58484910f0622b404d84fd11be2b9a582c351160a071a592c7c1151a2c92594c7c1164b20a40e34b27961226244c38981164e261c4c08b1b049628d451c8b250aed2c9e4638a37147a092c2bb862f01352c9658a862f041a2c8e4568b2189fa237a58fc821071d2c764b381f296372c24183809b0d4a18bc27e857711be28fc1068b1496331bbc38a4b1790a615ac1274b1591022c544a289471006112403583fc962b2b743dd80d50dd601ac401894d08912bc65878b091626124445684fd0f06026c57388df041a01ac578844912f628e41254af18b76124445684fd01361e0c5784b1396122c3c3c18491013625fc4c28b11849628d42bb4b0f8b762c260e88b0d8eaa08344408b0b161a251c4a68b08961b2c3413a867b0eaa0b4c10688c700d628242244b0d81aa0ff43dd8add128a200c5018a050892231c2c982d30cf52c2e4a4894f161323f456e8803160f1bac3dd4b0588ea1bca581c3b5060e03b434889030a3a02e443380cb0f592bf61da8a4114762bf2580c29515960b2257fc7c10a7a20a43798af295fb247c019856115f715dc4bd824a95f3252c4a888fd15ba200c02887bb0dd62bde1c7844895eb050c203859908ea2bce1a88a81038d2bc62bb8ae7147e237c224820d00d52bbe107805295db21ec5744aeb8b1e2ba6346839e95cf2b9c4bd8983049628dc4634ae78aee28d451e824b12fa231a572c3af157a1a72571cae3157e27c41d74ae3939e0a52570c83d15bf242c1774add8c16145a56dc61b09652b6617984b295af1dbc2594ad5838212ca569c03909652b4646a84b2959f07ec2594acd89660dfc0c34acb896621cc0c34ac98966097c0c34ac789661b640c34ac589660f9c0c34ac389661ea40c34ac1896612e40c34abf8966062c0c34abd89660c9c0c34abb89660eec3694ab98966027c3694ab7896622c43694ab5896616f43694ab38a221602558c1e70b012abe32e8580955b0dac2c04aab80961602554c8f30b012a9e369860309652a9636982e509652a8e369875b09652a86369847909652a7e3f286d2953b17ac3694a9b85961b4a54cc74b0da52a5e23086d2952b1b7c3694a9387de1b4a548c6450da52a3e369886307c52a36369824d07c52a2e36986c707c52a2636983d507c52a1e36988c907c52a1636985db07c52a0e36982bf07c52a06369873d07c529fe25981a1018129f6259833b018129ee2598017018129e62598929018129de36986db064129d636983eb064129ce36980c7064129c636987ab064129be44a858094db0aac2c04a6b8e5a1602534c4350b01299e087858094cb1fd42c04a638a0a1602530c34f0b01297e2c0803704b129762c0812704b1296e2c0852504b1296623980c094af05040604a55904e0302529c2130181294603880c0949f221c0604a4d8b2e0302525c63f018129263c780c0948f0f3c0604a45818223043d14a4381820adc3d14a418182110c3d14a3f818220043d14a3d8182144c3d14a3b818207a43d14a3981820db43d14a37818201343d14a35818223d43d14a3381821b841904a3181820fc41904a2f818203241904a2d81821ec41904a2b8c5a1602514c3050b01289e3c08580944b0c840b180c094470c8442380c094430c842af80c0943f034c1904a1d8f720c8250dc4c9064128660d18320942f0cf41904a1580320c82509c92b0641284631e8320941f1e341904a0d86421ff40004a0b8642077c0004a0986420d9c0004a078642011c0004a05864217fc0004a0386420b8c0004a01830e24f425949ff830e192425949fd830e12b425949fb830e21a425949f9830e094c25949f7830e1b3425949f5830e0f6c25949f3830e233c25949f1830e178425949ef830e1d1425949ed830e1d5c1f149eb830e11bc1f149e9830e20941f149e7873609624f2c07d04b1278e2d0825893c31bf412c49df87c610340c349dd87c603940c349db87c61f1c0c349d987c6136c0c349d784920f8a4eac3e302321b4a4e9c3e30a2a1b4a4e8c3e311f61b4a4e7c3e30c121b4a4e6c3e30a961b4a4e5c3e304421b4a4e4c3e30d161b4a4e3c1870fee1e8a4e2c18703b61e8a4e1c3e30af200024e0c91d04b126fe0a38258937b20b412c49bb8a8209624dcc21904b126de3428258936b0e6412c49b3911609624d8c59f04b126be13f8258935b1be412c49ab84b201742c049a984b221d42c049a78b0a09624d2c25907d216024d1c259031a16024d0c259065216024cfc259017616024cec3b704b1266e24e87a2933305c43d1499790b21e8a4cac3cb0f45264e05787a2932323bc3d1498f8c021e8a4c6c7a300f603024c5c7a3111a03024c4c7a301c603024c3c7a309b203024c2c7a3068a03024c1c7a3004603024c0c7a3122203024bfc7a305ee03024bec7a30ee603024bdc7a3091203024bcc7a3088a00024bbc259059a16024bac13304b125ce40d825892e314c412c496f840a09624b6c67304b125ae1c3825892d30e54000496780ea00024b2c8890001258e2cd800092c31864000495f85e200024aec76d0001256e00087d90641256600084ef0641255e00080350641255600085e50641254e00087490641254600084570641253e000880d0641253600085230641252e00081f906412526000837d0641251e00080590641251600088710641) (ReplayFast.packedGroup 6 0x1e6436e86c514aa2ee43ca4c8594522acc5e289df13aa030c2788933096a26b45308b93062d31fe4ef89db18fd320e5148ab307f20b0c3914c8193be276c4d48c7f921e24ca63ec23903f931ee5148bf9117200ec21882c3049e31e6628872298ef277c4ed84f712ce243a63ac31b128531ce27d826f15d131ae6358c4298e307f42118c6f84da1aaa636cbc513e2276c4ec8715137e036460487c50fba31ae5e4809298d32f5c4ee89db0e861d9c38a81fd137e108c35589951069319e5c58bc517e220ec11481530076018438a88b30e5e20ac632c1a90f7e22f4331847c98c7308c2d7848b01ce1f2c3bd83b113ba276c05e81f500c207f4630c8150471317e1c687e904de2ba262ec64718b70d041d14c5993ba276462bc00b12e61a02616c4771859315642b832a98a729d45388ab308a2313c3914c51915e1c3c49c4c4f846e2c5c626c49b097d312e00584fb04de2ba2624c72b0bad311e53a8a710cd62acc0e94c45935e26f4373871515d22aac3f485df0e45310e5e28c090df61f7455587149883277c4ec89771456289c4d387e90bae26c461fc6e715d130f615a8c3b8e1e070a61cca7714e22f140968b8f00d2179c0d484f30636036a61bcbf106f207f41368bfb93ba276c5f785b10d5530ce5348a27178a27744ed803b04e211dc619847d0c1a2fc405e81f517f601840fe8815109530d635581fc9867198c40288bd10ae1efc19581a9174215d2618c1e3049e30be2e78c298636003a5bac6c502ea2f145fb8c250dba2dd45ee80d7099600ec2eb8477144e29a45e9810d0fe6018418b80bd176e30b41274b7597ee2f141478b6516f22dd45e98657021a024c18b85d700c210fc29f8b9314c602846144c2d8aea30ae198842f001130a612a8575184f250c18d8930984b1ef45b8828e9637283450588c712a6260c585844916360e3c57388210c5e307c2f94c23983a0e144e88c21807a19c41aa8265140e282c58a8179041a2cac20a86911206147405c886701961eb2591c97b12fa15dc463862f1645307e45684fc983b2c3c1d0860f03e2232c2be84c10f59306e5848491082a05e260cc8df04192c3e0bc87d302ca2c3a580cb0118321b4c0f283e2983330642598441030d30661f185a3030d2c065808c1907c60a040c34c1989661cd40c34b018da6143c1f14b05960a2c0457183bf03ae2c1460a8c0d182d2c064e789fd1601305e0e480950ef61f2c34488f70e6e21744e489d113e227f41648ac3075e154c20c8921116a0d8c57f84a10ba20dbc2a3840f0c461a8407f8265150e2a341a881c71052037260ac9f713fa1a7456482c895c718cc20c89cf13ee2cd4145834d15c60a542a98ac51821304e1d7829515be0a2c1a64c11981a1a72582c1c9012a1dec3e5868911ee230c25089c913a22bd418983d106de151c20786230d4203fc1328a87151a2c12607c4190aa60eba606c90b0c2d2b7e56f815895c32b840464c0b8f062c3a584c09b16112c363f68b0c95d3088c5744c0981122262603c5a7050930163808410980703a43e74c0189d206e25ffc349005d2ff648d862897f70c0c3bf4bf9891e05825fbc8450ab92fd61d9809897e722a42da4bf185321c725f7c42702052fb646d85ee97d70b3c3a74be988ce04d25f3c81d0a652f96103867697c70e2c0334be1819e1eda5efc4c5033d2f7619b801497b7249c31b4bd9861a1e225ebc8530ad52f5611f86b897a70f140544aed89262bb25e8c16915d92f3e4268aec979b15945764bcb84762bb25e4c6ad15d92f1e3058382978b2bb41ce858097872bb4043858094df29bc5764bc189ca2bb25dfc1b515d92ef61a38aec977700ac5764bb9922e2bb25dbc62515d92ed61808aec97671df45764bb1891a2bb25d7c15f15d92eb61358aec95d72bb43728aea97572bb41fa8aea97532bb40668aea974f2bb43da8aea974b2bb42618aea97472bb40ce8aea97432bb419a8aea973f2bb40098aea973b2bb44928aea97372bb431a8aea97332bb41858aea972f2bb424b8aea972b2bb434b858097272bb41d485809723182c0324b8f90ee2bb25c6c58915d92e2e1338aec9713182c21d8320970f19545754b8586ba2baa5c1c8e315d52e062fb8aea96ff0b5c5754b7d95d600c412c49c193822baa5bdcaeb0c5609625bcc8ab15d52dde2db8aea96eb0a6c5754b738e3e2baa5b8c42915d52dbe0828aea96db1fac5754b6b839e2baa5b4c35715d52d9e576863915d52d96576830f15d52d8e3c58aea96c32bac24c8aec96bf2bac0b68aec96bb2bac42a8aec96b72bac2b68aec96b32bac1208aec96af2bac35d8aec96ab2bb41e38aea96a72bac0558aec96a32bac45d8aec969f2bac2e48aec969b2bac4758aec96972bac2b1825896932bac11a8258968f2bac3538258933b26745754b4595d6091c5764b4387a62baa5a0c0b515d52cfe4628aea967b174c5754b3b85762baa59cc73915d52cde2d7848b09c21a2410f87cb025a1dec3fd83b100c12c0e5818106966b2b7c485822b0c2e05644f889f715c92cce0078b31863611ea58fc6fb15d627044de8aee96370c1c5068a0b140e2c6c35288c709fa254c58585f3163e1122597c81d15da2bac4e089df13b229bc299817710be18944d48a69062e175c4ce896d134d2cb648d848f053218a44ee89d90c1a1d840b0871d0542)) (q (ReplayFast.packedGroup 6 0x104c6488a2917a61e6262cc24b147211244b98593152214dc49b82b10c8e134418a80f918b22bc406a87bb15ba25cc2488b0904962d1c22a89df13b22f5c56889a9134e2dec4b486dd171616fc63b8c8295a32f5c57880d50f762b744b98b470f4211545e289df13b22b444d8893295a3269c5bd86dd12d22ee42df857515a22b4c6364c598bae31643628c9501421b745bd89a7135e24ca5acc4fb04de2ba25a5ca6917ce2f144ed89d916962f9c5a38bc513be27644e08971134e321c4d98b589697092c5138b3d18ae15d4604814516962c6438a831717fe0364105825517e20c8c628824e98af2edc5dc8317116e1b1259ecbe7178a26cc4d68b59862e1c545db81450ae931c608580a115f531a65148a69140a280c0cc817318d62f4c3cc4c6b821602845234c67864631440be4c398dba2dec57880d50f762b745a3845513be27644d3897309f609bc5744c479376269a5bacc750fdd31f65ca8bd30552170c18b806114c62edc013858704aa018c326870f0cd92956195811d100931fe57486e713622f5c1f0866713ba27640e6883b12de084445c824b146a15dc08086ed106932065c582a518ed31ee5de879e98c7308c2d7848b01ce2fc40fa8c63114e07f2585cb4b062d2bde4a98af716152b9e18385f306b213f445686a50c5e2b9a5a5c9db13b230240a2853f16321c540488092990b177c0be4c95944e308c34487cb0ef60ec464a8bd3014a22dc030831708a2299458b4c958fd209bc5744c59944e2f145c582a518ee06a45fc806918b204b2641c26f18bf1fa45744c6d88ee051401d883b18d931de5e28a2b071a06a24b4caf101aa1eec56e8491115a2c34624cc490d8931ce5038a0b1629325e29787ad0dc612ac1eb811f00aa15341448307076a041c22a85210d121f2c3bd809513a22cac20a86911072240c28e844f0172219c0658671103213d41328a07141628345388a75162a2c6c1ac88df027a13f421688ad0d4a18bc64b8b2318e625a463b89b1126531de4ba89c112fe25f422a89df13b2269c5a381ed0e8e31dc49949698bae25a45ea8c5f138225d46498c91178a277c4ec89d5156628a4641803b191e1b1464a87990c8e24e415888bd0f4a13c464289a71696322a62fc7e904de2ba24b4c45518e6148436883e10e8e175c4ba897f12fa29d45388a0b17a625a45e989751382277c4ec8b47167e25844d389a918be25d44e0898b178a27744ec8ab3145231ec0f0847117ba2fc41278939066222f412188af00121c8c56983f90076083c03686dd0d8a2ee42ba4c5f8fd209bc574496983da259c4b48c5f156628a46408c7b18fe295463e803a98bf1fa41378ae8992f1e8436883e111a611543338bc5184616bc24584e1043e1a2407387cb05fe1dec1d889f1049628d42bb8c971716317c5ba8a2b188e2acc5158b8b130a260c53a8a71178a27744ed89d9187228ac5c5898513062f144ef89d917ae25bc6338c6b156629d453889dd13b61014378824310ae0ee4450872318d200ec63682eb18e131ae0d48bdd0b7e1b745bd89bb134e20d45a381cb03d930e62eb82a50352101412183b90e462fc416184510c2200ec03081fd04da212c5fd81ff03da117c4b984a708e210dc09681491871311e27d8c4715d20ee43738243080a16ac0d48bdd0b7e0a9445986dd0bae00ec5bd89bb0fa214641ba8b7318d52dd63f4826f15d1325e4c289830da20f84469845503ee27744ec86c5192e1b1453b8a71178a2dd45a28b5916aa2cf4096806917a2116c27983c901b602741468c5716ba2d646204c57835229d453889f117ba315c05083bd0dba00ec6218c4500a5315e32b85d696eb1b140ba8b7518ae30945e980110cae1fcc03085d7062e289c5328c3314ee29cc5388a4914960ef401d80df186e04b40f18c3d0bcd30ce61c8c3314e629c45e9810d00c202f46184c3381be00ea62bc6dd18ae028432b85d698af315c5398a7117ae289c5348c33021a018461b8bd31861315e32b85d6992f07b464b8bf900d20e340968c570cd5325e1f08455192e29dc5388bf5171e2f4422d84f30792036c4d28b7b0dba312c513872b0bad312e5e281a901421cac2eb49a597ea2e3c53b8a7117a2116c27983c9013a036c5a38bc513be276462081a9188e25cc4d38a7514e226940508c450db9269639585d6992f04b464b83e1178a27744ec89a516f61b746258a270e56175a625cc49014229a46258bd3116e029418b8061176e313c62986810a7610dc5f8803b185a2c5a627c66b188e11446274c97992e25cc27d826f15d1325e5a38c4113be27644d38c97135229d45398a7117a622dc4b080a5062e018464c8ab308a2314c39180a1115e1b7445e89bd056a1c5426e8658993326a45e289dd13b21fa433586810a762ba421b8bf10dce00ec4d783bd0dba2c5c5db8c2c992f1cac2eb4c958ea60c5c64389329927277c4ec89a914ca269c4ce83169923075421886c5191e00ea628c8570331320e51482c3190631444324c8f967225d44e0898b117201b40f04c8d862a190c15888bd0f4a13c4645c4b514c132264ee89d90d020fb41084c8793be27644ce89ad134d31f621882c3190631441274a55945227044c58bc5184616bc245868901ce27744ed8c85117a24e43218a5503c22ce436281d50f322c5c44d8bf118f929565ee820f00da) (q (ReplayFast.packedGroup 6 0x4b43bd8cb10762070c03088bd1016332a65dc4a10ba20dbc2a3840f0c4629dc5398a71012a32d4118877b038601843e588bd0d120ad447b81e30e6e202c65d4ccf84fa3336571814299970ad40f14cb5812a1dec65a87ca9993188c3504cc7876a0c1c1448cab9956153265ec0950ef61f2c34488f711860c4c32083d100760dbc2a38833081e04b43118cbc998b188c661c36f1983151c2074cbf8ef612843e585d10d120dbc47b854710661cdc207812d0f22188c01d8cbd84620d940304b29965232ee3c8803a997308c40304ae1869a2b840494cb790ae1c9265ac5471066103c0968623196208c413180609967126c3024cb191ae2bac2f34caf8d921cfa656c8ad0922105441c8cab80aa1eb408f8ca98dc612ac1eb4ca787ae047c02a4b4b9696089a519ca3314ee29f455c818e994b037442e4ca392f629042bb87ad1816032c20a8ca190ce327e34880b90a3a240a64ec6f309412b8e0eb8ae3077d326e4bd8a410aee31143d64b5d80c623c45ae866c99330d8c57186b0985b30c426087ac98a70d8c4144c4f9806100a625c7e909f627044c587ff0cd226960f08885134d30c62be8c37919607c4619c60f07422c3a612c8fd1005311660584150d22240c28e80b910ce032c33881c909ea14bc1f986e3063212ac36483d70e7e047c1bb805502a2153444e8289006618bc1da88ad020e13f4573882115ee231c46f820d18e62c54132894b11f9310e533826f0e2a2ba44f184fa9883126c0c44b5d8e1e0ad258cc9af126531b62178108990b28a46424ad39726060a63ec7ad032a1b8c3cd4af195a2251440183fd15e2105434889030a3a02e443380cb0f592abe4ff8380942312c4508825492ef270459f88b903c12b4656e87bb01aa2bc420a86911206147405c886701961eb263fcc19118d31de514897313ba27645f885390586114401d8061094e11c421b88b9025a092c5c781a8990322b42488415192b1a443d689030196147443380b898d72dec5ee82a50a322dc43624c69928e25143d680cb10ce02e428e89030d2210545788b2b07fa14dc40185931917280c2244c3989fa1a941254b3d961e0e8430788070172219c06587ac9617089c5a5c9030a3a02e44338b1381961eb2614cc2912852d6661185af09161384041804f11ee1a243e5877b012a307458783a10c1e273c5808295166a27dc4f889d115c60efc0eb8b05116a1ac449084190b520eac2a983af157a1a743d6876b16b22a34132817909ea325c33882030196219c05c851d100e240c348841516262bc406a83fd0f762b744a28803140611242c98537169605e43d686890f961dec04a89d1151a099427a86710196219c05c851d12061a4420a8af107fa03543dd8add128a200c5a38491115a2c345848c0b161e089c3d086d10e8e11545e28c230b5e122c07382ff0762277c4ed89d917ce2c2c59e8c391566170c2eb8c8b17260f0418b4c8b945229a45028a031916215c0cc81730de231a463584130aee291c4bd8c9519021b12645cbc513be275412d841b191530e63f4826f15d12cf60308b3d17ae25ac4d889a718ae27044b4824b027628d42df8577020230e41258b8b17b6190c49888bd07921efc23d8c770b4a1fa4335872f18fe00ea61ccc3913b627646048477028a00ec38a861501b130e60bb8be50c392cf65028a0313be27744ed85d714d231c429a8b3d062a24c400482b10792090c3618943066230e44d68ad117aa104c143861d0aee291c0fe899b144e1aac5f8824e95a30024121833114d22b444bb879895a329a449880090792090c4a1833118721e646438a271382092a59eca6917ce2f1459e4b0b8f5a1a243e5877b012a2744546826509ea19c4065886701722c3c1d0860f100e24ca5a5c6dd169626bc4994b4b88aa2bc406a87bb15ba1b745bd8b4713be27644d3897309f609bc5744c4796f62d1c4ef89d912d6311a59ecb3d1696315c5c98b0b0ae931665fa82630ff62e340954c39862e2e4c5db815d04a92d663d084550f5a308c2d7848b09c2020c02788f70d121f2c3bd83b1012a307458783a10c1e27440bc8c9716b22a1c13284f50ce2080c06588670172147440389030d22089c20a8b1315e203541fe87bb15ba25144018a030892164c29b8c3915e203543dd8add168e11544ef89d912d631645688af101aa1eec56e8bcf155e272463e4ad18fd209bc5744c598dba2dec6234c398bae30e449981790f5a1dec04a89d1150e099427a86710196219c05c851d12061a4420a8c0b09222c246388a6915e20ff406a87bb15ba25144018a03115a2c345878227155e2e545a58643117a13c418a82b10f4a2f144ef89d504de12d45748a6114521fa261cc6dd187226bc4994b59992e2d643d686890f961dec04a89d1041a31cc13284f50ce2032c43380b90a3a240c348841515e203543dd8add168e12444568b0d16122c4c58782270742183c4038c1d04060f8422a8c230b5e122c270821f1602277c4ec89d518b21eb44e8820d18e6099427a86710196219c05c851d12061a4420a8c0b12f615dc4ba89c112fe083422a87ad161e0e843078b0113be27644ea89d1147e2c542248a0711fa164c5488265168e14dc49b84f5134e0ac433889a90c8e032c43380b90a3a201c4818691082a12444568b0d04de2ba43f48ad1136224ca568c5210bae) (ReplayFast.packedGroup 6 0x2c0454d829511ce2b94290845503c2311c6828bf9135226c44df86e715d213ec3f489770d6e305c4d886e715d21fa44df89a915c602543bd87cb0d1223dc4618cbd0942190457f803b19321c545828cc51a22343a60bc2c915862b2465183af0d3a30342a98c170832206449086dd116a028c1b1871515fe1e4465f803b0e863442572c9cf16020a5439b885d13922a6c47382a706121f5c4fb89f115ca106449088b506c62bfc25088c31a0e0b22592cb93164934fe18d879c9a1f26c44dd86dd103234244994d11909e2f9c53788e91a1e344269ec3d7089d34ee63680089a73105460585769a6f147c12e4d3584de2ba2669c3d719a60c5a699ca550ec134c61a0809698972e343fd85a493230d34115828a996b1fec65a4ca992c225c44e08b4704de2ba427d8ca9112626440428cfd93b227746828cfd08e132a61378ae919aa25c459f8b4702f232a449989b113be312a697cb85127d34ae5018a0b1a5534b65028a0d1a5734345784d038832340c1b14ced8fe21cbc4484c4b8fd213ec5eb89c11316312c44f88f9106a06942678cec9a531a240734d27839220641018af109ea281c1324d2595fe128261fc4fb187d335666a84fb04de2ba2691ca6f17ce14043ca4d2194e229cc32c4d1f955a1c5268ecbf506492d762c38b5c9a372fd449f4d198936064a68bc4650db9345660286949a27151c37f81fc9a2323a4427847c9a1f29542ba4ccb8f5a1b8c2554cbb81260ebc56f85a896bb2f2c3108b5c984319d45d64d0188321a7457ac76b075533560d987cd12c225c459f89c11316335435b81e1087a08b402189d913ba11c267bcbf519ed30c62608c30986f05fc61b4c33900e30ca667cccf00392c3e1138b0e95c72b8c57a4ccd999a16624d2cae308e92c165718b04964b06c416c8b7504a933564c08cd519360b241378ae90fd206cc271872b0b86257c4ae8b47164a27244e789df13e227dc5808c1d134a0a541c28ae50832248445a836315fe1284461817911ee3402616c1c90a5e331c4a58949161a10b4640867109ea09945068c7f18e52c964c08cd519360b241378ae90fd227044c581b309c61cac15485c312be25745e98b471392273c4ec89df13e227dc5808c23134a269c14a85af0a52122c11684e1087a020c0f089770c0e2fe415c8ae50832248445a836315fe2c9425087911266230c01d871911ee087c0968c2d02f12b962428ae499f733ec3eb4c2d985a0e14610898119360b244a58cbb199532b645a892105292d2e0e4852f07e60c64364873f06ee11fc5a58cad051219c427e84f504ca31cc60c8b1a9997332c686c2651a1713d43384ca9839214bc4a58d090ce213d41328c73041a2cac20a8ca90d212f465e28ab317a21f7462c828d063613ca519c42f0005332e25088c311ee1a243e5877b185a2bc46408b4b070a2c3418b8c210d8a16bc1d88bbd171a122c03080e71016098c0fe80fb1996078c5f98733117e0ac412180c50eba28cc46c8080964b30cc4a588070172219c0cd83851842342433884f504ca05e45928cba9a1330cc40380b910ce032c3d64c219296308266ac9c1131606cc271895f12ba2d1c66a86b703c210f411685291a0933565718cd5012a1dec3e5868911ee1cdc42e826f15d21fa44e0898b130206cc27185c312be25745a389c9139e27644ef89f116022bd454d89a5134e0a544738529054e08b4184843d0fae25dc65e82c91a0f2b0c60a8cf9075d33564e0898b0366138c4af895d168e335435b81e1087a08b42948d0593b2277c4d34cd584de2ba43f489c1131626040d984e30b86257c4ae8bd3168e27244e789d913be27c44fb8b01134a269c14a84850a5208b421e81e112ee3352681c921116932a6481844f19521eb267fc77b076126964e0898b134934060e4852f198e252c4a48d0109ea0d543388b3719fd34061328a07141a31cc57888c7041a19c446f803d085a2cdc3624cff99022c343624cfd9022225c1af4cbf997e02524d2c52108aa269267dc69d19f31dac34c4cf793d227ac0024cf5816233ce08e8322999716bc24584e10106181c15c84a10f22230c01d88f70d12087c3e580e7025a1dec0fe8cb10762332a526c5a5149a0202678cbf314652d2e5a58b0e99df0c6c2e74a9b83561a0c10a80dd15e5332e0e18061117a24146654ced934e0784294867f087933565fc8cd515fe0d8c67688b499ab02543bd87cb0d1223dc39b885d035612843c885d1118600ec1b782c90a8e20cc53e8ac31592103c0968cd5196a0ebc34e862303861dac11888bd0d32018415a87d704c6202c18488f1054e2a6c6744ced924233ae20c8ae58756154c3b58ae499d3239c10a81c696bb2e545ae4ce78d621c52672c0d90e29338e141871700521562670c2890c5d337e38786629973188c65c4b0b961e32045868b0b0d89337612188be99ab02543bd87cb0d1223dc39b84a10f22174401d836f0a8e20cc65a840f025a070c31188bd04620ad4030826319a9326e5218a45193605e2589cb1310cd33166678743024600ec030801d04620f446624cdb978a1f72585cc7b16160c5a63dcb9318f53366144811f19af01542a64cd59016078a669c11f00aa20e2668c8c311ed32ee53b8a7314e2283450585af0916138404186071302128465d8c9b05920ae4461879111ee00ec344821f0f96)))) (q (q (ReplayFast.packedGroup 6 0xc5c4d689329a3f347c5348d470db9347e68f8bf10bbe18442288c6f0e2a07f40308999189e00944254d1f82f21eb437184ab07ae047c02a854d051231cc1068b1b11be13f4456862f146a15dc6638a0b020e2b9c4108af7165610543488903089e351c51581790f5a1b8c25583d7023e01542a6828918e6083458d88df09fa22b43178a350aee0c1c3528cc7085a282c0838ae710422bdc595841510721a44481844f0a3a02e43cd86dd18e2347c5db8d210012090c1988bd3162d347e5158985178628d418b8d1f12ce26745b28bbb1772024c36280911885259e690800904860cc45e98b169a3f277c4ed871500f2347c42f8d2117ca16cc0ca89331092007a683c9330bae261436887470cce277c4ed89b10202341c08089dd13b62fc44b386ed132a00ec3b38c3492cf2fc408089b1130a277c4ed883512d607b44b38503035a01844cd848117f607f2683cd07175e1f4436e8a63062e243c0b382a903d92ebe4d889df13b61872683cd070bae04044d889850e8e199c4ef89db12de187448789930fa21c0c41a86dd032a259c491815310762ebc0f680610e2a00ec62486e90e5e3442683c4fb04de2ba2597c7e904de2ba26a5c4550a42308c25089fd0592230c47b86890f961dec04a85af09161384041860705721e44639820d1636237c27e83070d4a2834125897f1646352c12582570da20f8422a8521184612844fe82c9118623dc34487cb0ef60ec42d782ff0916039c270821f0106181c15c8791165e1e8436883e108aa148461184a113fa0b2446188f70d121f2c2d782ff09161384041860705721e446838a7515ca0c5c5968bfd191e22e43628bbd0ff62e3446e8a4d17262fb45fa8a7714e22c044ea8831029a1d7415888bd048624dc0e18751000622fc6588aff0a720822596c03b08562cb426387e904de2ba2596c03b165a00ec1b28c91017a337a596c5d7165a1fc432b86c4965b2fd45388a7706ca32c40e188bd0cc6276c4ec8cdf165a2fc44668c090e2a26fc6724a7589f609bc5744d0798461f2c3bd83b10b5e122c0738a0700c2341c53a89750a06175c648893318c629944ba8be11726323c45c86c519121d4c5de8b8d1452318458b8647001e0ac41e4845308f6250c10e879f0e9a3502631c03b0856318c6a28bf9098e32226a2ccdf03ba04343624a7589f609bc5744b2f825a2cbc12589f1075e095c1f08521166a273c5808295116a24842d48c230f961dec1d885af05fe122c0738a7517ee35145af824b1682270422a852103ee259401d82ad1a9a25d45728c8f03c20c5c3628bdd041e19f45de88dd0dba175c534875f1a4611446a14d4d89f609bc5744b5f8fd209bc5744d4580c2341c6a28b5f09f609bc5744b2f965e2d044e08d4d0d6e13ec1378ae89a9b35346838c17168227c41d78a751a66263c59282c318c200ec37384d515d22d7c27d4b2593e20ebc53a8b2509f609bc5744d33938207844ba84fb04de2ba260bc5d712da07845ee867d0b2a0e4401d86c50dba10ac5de8397182e29545964d4d938201846a689c112da07845ee867d0b2a0e4401d86c50dba10ac4058bb9072e34cc60b4d4d8bae11445148d4d13822f744c78c93197a17c418b8ae5190e30fa6a6c1e112ea13ec1378ae8965f1fa41378ae89a9707b46a5897113822d1c6828a0b04de2ba427d8ae5062e2e4c65485d7145232445974d4b8fd209bc5744d4997c21d4c1528c2e98bb2f9c5bd8c5c9a8f2dec4c289df13b609bc4998ae90fa213ec30e8c8d052e07b2621cb1d116e07b268fc079155a2f5c5058a07062a0024158824312020cc4084886511ca2f54360883695bf28ac5e18adf172626a45f38c71176e348418a8643056222f43d284f1126612d44d98d1f14c12b7e36e89af126531be4ee89db0586184401d8c6f03f931ae05086dd135e1f446354c5d8f7a2dc428c4c2f97261e7c6148b16991b2d1c4b98d04965f26a44ef89d5126626cc4d787150dba2ab403c8a6f0ebe32345974b2594ca2f8459a89cf16020a5445a89210b5227744ec886116be11c437a84090d261b1404987150ea62ef437b8aad164932f665e8c2f162d2d7e5a089c1139e2c0414a89df13ba276435b897510c20784238893f17ba2fc41148693074a06fc5af85d70e2a00ec0fe8c5d15be0a2c1a689a9116a1ac44908c430832269c2a9845509093176514842b0d82226c0778c5d10c9351633586b712ea32224b2cbf710161cbc21c86c501262de44b28bdd110616545e987f30dba175c18b8a69176e34846a1ca2918a30cac6288b1692cb2f6c4b2828e99bf2fd453b8a71196223fc66f81c29a832f7c1bd4c5f8dce317a630c9dd13b62fc430881fd114e3182683c433062d2b964e08975190e24ca579c9c915e52a6e65480950ef61f2c34488f712e227044c08b471536224c5728cbf88aa3412687c8190db9331611585a8953f05743b4886c9a4329bc2ba81170f292bfe57f886d1a42012454f8a9095ff05745488cbd94e229cc0f14ae3856224dc5484c1794de0e5c3af8176953705e465480950ef61f2c34488f70e5625c44e08981168e2a6c3628ae508aa34144d88b0d115a124420a869112062c1429787ad0dc612ac1eb844f126525de0a8889c953705e465480950ef61f2c34488f70e6e21742e18971167e27044c58981168e27244e789f113ee) (q (ReplayFast.packedGroup 6 0x14da640c89f0cd2269a695cd2b104130764e48351183a071a622c73711ed349e34487ca994726740f94ae195c20a52593c5d106de151c20786230d422b244a8895904ca03fc0bc852f15e219c427a80950ef61f2c34488f711860b245938ca30f59325e5f08c96962325fc4c28b1101da1a44481851d0172219c06587ac9a570d64463494581aa0ff43dd8803128a2b72696c4f504052c16481869099471b8c1448d038956329e653854c94272fb44788a130a192c4618388ad0d4a18bc5884c2394de2f9c3ca4b21940e2bc40bc4b2394de2f9c085885e95cf29145218a4114760c1c5738b231042092c57b86a51642231a650c0cb194130764d286f3139e27444fb89fd166a2c0460e8c23052a16bc24584e10106181c3d68d0311ee013c344821f0f961dec04a83b119462c14543826502f213d46968d2b1a4e2d2c3388c4501962bc46408ad1167a219c61b8b0d168e31a405c851d12061a4459784151932328c58281790f5a340c47b86890f961dec04a89d1150e099427a86710196219c05c851d12061a445978ad118d22d1c59e8d2b1a5a31145a58c1d1a4e308c2d7848b09c2020c30389fd13ee269437989c1193625c41648b590572121460687910a42115434e8d0513522c640bc89d1150e099427a867119522b4258cc5d716322b944d68c3e96332c644bd857718e22f9c6408b0d15e20c5c5db8d210012090c1988c911a692c6658c86dc9933092c51d82c916b20ae42428c0d10ba1e4422a88d307c20c7c34e80dd10520d8c64c88b5124216a46238a350aee31dc4ae8be714d231c4683495d968e1b745bd8b1912ba3412623c5d712d6311c36e8d4715be24c41e4847b1286314c6828b5b16a225a45ed8b8b0b7e2ee460a85c300c204ec10e85a5143617b446c872f0b962c2c0ca845f0076024c35487c50122241a60acd470e2a0aa45ca8c15062d314e5ca89b7137e0c5c38a8bb7182b0bf45084ca39a0623dc34487cb0ef602543d689d1151a09940bc84f50ce2032c43380b90a3a240c3488b2f194605e43d689d1151a099468188f70d121f2c3bd809509ea19c40658867017214744818691082a2cbc5688c6919022c3459e8af11a5634b46228b4b183a349c61183b10b5e122c270821f0106181c4fb89a50de61214606852108aa234c1f08c150d3a0ae442e879101ba20a464c8c5313a22a3413284f50ce205e45688c69168e320458687ad167a2bc46958d2d188a2d2c60e8d27138225c46828ae902f22744546826509ea19c46548ad095d3175c57489af12652ba65a38971138234144d4897b0aee1b74638826f12662ba462b8c2b1921314e1258c53146a15dc63b8c8d146a15dc68f8a271342268c137893315d231ac64389b3135e1fa418b87150dba2f4c5db87690bbe30ba68fcd1f0dba31c46834c538bae311c36e8d4715be24c41e4894312d22ee4154831717261da440f879e99472d6451d8ca304952d666818c230b5e122c27080830c0e27f44d286f305920ae442e879101ba2d646294d079a0e1b7263bc643001222f412187bf066231da637c42f06612c163d68c230b5e122c27080830c0e2c0460e89fd13ee27544e889a50de62c141328d0311ee1a2410f87cb0ef602541d884f50ce2080c06588670172147461989030d222c3c5978c6f146a28dc51c8a3b05920ae442e879101ba20a41b18b59090a303422a88d307c21a740bc8a91188a10546408ad1126e15dc5868c690562191c268831518ee175c62386dd1a8e2b7a637c9d1160a09943d68c230b5e122c27080830c0e27f44d286f30942092c4bd8c9b0592230c15c88f710ba1e4434480dd0f9620a43bd8363012a2d6427a84850ce2148422a80cb10ce02e428e89030d2231bc4b3897113822d1c68289d104ca13d43388d09188625c44e08b471a0a26a44e8826509ea19c458089d502f22a445788c2d126e0ac43238c9104de2ba2621c17918d2175c4d8893292cf15dc605841502f131be3388ad102f12b7e2eb8455188e25a42df8d0698ef32345138bd7178609bc4998ae918d613ec3f48bd318ee093a646c9a91919351e53182a9062d323653486dd04de2dec5748c8d09f5347e5a38b7b12ba3412683cd21176e2ee418b88b70d89340e4e78b01052a27f44f889a50de6128439b88c310ba0b2460a80dd1586303441483af0aa6340a597cb09092210540bc4c57935226bc36e8c571a4132462098bd709f61fa46488bd314521e626a5cc290f3d325e3a98c7a998f13ec69a4aef93822f9c4d78b7308162bba58dc3df174621aa64dc9cf16020a544fb89f115862b241d7869d181a154c20c8921116a0d8c41480dd10ba1cdc47b86890f961dec04a8c9a960b2c1429787ad0dc612ac1eb811f00aa15345068c7302f2083414483071636237c27e86a5198e28ec5208b230495331e0bc8b050a5e1eb437184ab07ae047c02a854d051231cc1068b1b11be13f4456862f060e1a94663842d1416041c573882115ee04f4595841510721a44481844f0a3a02e43cd8a0715e2206461185af091613840418607139e2c0414a8b3513fa27dc4ee89db13b2269437984a10592230c15c88f7009e21743c8868901ba1f2c07388290ef60d8c64c83b1116a2d644908485181a16a409284550e8e1b443d08c970d3a352c51a8577165e341c68f8d471416277c4ea8ade9a8f) (ReplayFast.packedGroup 6 0x264414a4dcf852a0c241534a0d86a200ec3798790999b0d441648ccd141934b61a8803b199a190264ecc9d06a13296652835098e30b2422f8c711186013a667c2c90076333c1e84d298592101c5064cd199a20b2269acd3505720b22572cae5043e04b256ec1fd1a522b72618c2650dba34b46184cc984ca332407f4d0b806615da64ccd0b193137361d780930aa61c2a67dccfb075d2bd6049869d15ea1c2a662ccc50125372e3358915012933fe0308cff1641372641481c6934b26940e34dc78076101c3204d0580761f043c84d179a0a345a6e2c67f0e812d8e28f833916c52a4608e84bd1521308608e8c2094c3047420d8a609b8704742e34dc1823a25026dfc11d121136f608e85d49b7704742ad4db9885e065c5484db7885e03dc5304959885e21fc4ac4b89885e1afc5c44db5885e15126d9c31b065e2a426d8c31b015a2e226d7c31b05d936b618d821a98d302dc1598c68955f225c22e8aae9b57225c2ec4da989761c345304a478976127c5234da7897605bc5c44acf8682149c5674c6186820b6c6304da58682069a6d1c341018936861a0861e9b3f0d042234d9d868224026cdc5ad0d9d36662d684689b2f14ac3ff8c689b2b14ac36b4d938d8a08cc14f4d918d8a0ed42164d8f8d8a22b45864ad1918e175c1ac813c9917231c2eb8ad119153636387880f159d362e387800d15212eb638788791759362638784f114c1361e3878245148d361638785cd1711360e38787509b031c3c2f44d7f8c9e2aba6bec2c516c5269e22a89a69af7044c6344d798e6231a26bbc50b18d135d62908c689ae704a45674d71858e2b3a6b7c459159d35b63d78a909ad70e245d64d698fb629826b3c173148d359642d8a469ac709cc4ac4d618ae22e226afc7871169357647386829ab706ac42e4d598ef602526abc3f3063135563d984aa9aa703b41834d51876a041a6a7c6c905812c3e4818b0e992711b46494cbd9042324e1c78b06964b2f5c39985cf05620f24361800f095210c41de8a4699372ff464d4ced97b633b2681cb831a052d765f689d315622d72625cbdb189534be5fa8d2e931f2fd40024d3397ee1af2601cc0311c9305e60183609a872ff41744bef97de105a691cbef0e0d35365eb84a892cb2f5c4324b5f97ae15ea6a2cbd70f3135065fb821698c326343ac4be397c61f9a644cbe309f1318e5fa845a99cb2f0c0d44cdf97ea04aa57fcbfd0ec129de5ed8080949b2ff447f4c8f97da0da2596cbed11e129d65f681e29a232fb40244c4997b616924acc95907f52ebe5f1813697f7301c2bf499b980e02fa61acbf70add30b65fe891898872f6c1474d0997fa06da4b3cbfd09cd321e603861298d72d9c3c249a3980603624d0cc030999347e60487f8991b2ff43134c5797fa00b2574cc030ddd30564e9879692d32f5c41a4b51972a018a5adcbed0cb1314e601804495bf2f5c0be4cd996f633626a3ca2317aa1d8a5acca6f16b12d2e5f38b4a964729a45914c69938231a2651cbe1194534865f38d2098f72f8463d4b1f97ce2c7a658cbf519612c6e6038b1a96fb2f6c59e4b91945a2e42557cb7d155d2d865fa87a716c212da64bca65192d2be657c83729a0f29bc5dc8b5892bb300c16c4c77825a20cc3e54c47885e153a681cbf510c2102449f4cd997ce014c112851895cf2f8c38d4afd94da177c5148b1698332f8c2124ca1994219c43d681c909ea14bc60c8afd0dc6083408384ab15ce0f5c66c817895fb1eb457e86e31a061c12648c31b0d4531763e889af18b92bce22f87cb0cbe1a224a2c64712720d0438787a509e22984512899f096930965f780ee929b289425a4c8b8b2609d41fe8c8b129a251c6124c8b991625124bbc6c90e7e0ddc4bb4c3198621eb2506c31307a132863d68ca118352cae16e80731656134c506839315e5342e685808b02f134d63038c7181062b962708add891616bc5904d0b8eca19942ee8251127609a44adcd050261283619f8b2b8ae60454303808309c2122c2d78b2182f22c841c2819b10ce02e428e89030d221054595820d18321eb4618835507092c8601e867106aa2c82578caf10ce213d4506895b04c92bc60bc8a0515e12c865908179129623f45784b219642099260ccc7304ca252c47e8c191629282e5058d0b15b9282e5058c1904c92b760bc8a0315e12c1e5838adc963334ac08383b5060e0a240bc4d2b9a56256e4a5895112aa0dca60cc94b12a20142588cce3162213f2671cce31832256c4a38afa99c7254c57c88c695f723f458a4d059a0a2bec18980b303d6053c6714b35966a0a2c1a68b01139e0a52682ca8d13a2099257ccaf91a0a030441783209a0b34143d1877701813416000884106412be657c8d05000215541904d058f460bec0604af98182052c1904d2b92aa255c6958af895ef31cc1068a0d141617cc46f882115ee231a606cbff111d2d665f3857499371bb441d802c951b2a345438c1c95f7101c66689a515e5352e5f08b9317ae352c3cc4c0b8b160c62584cb0904952c2e5ed821c96972dec07589af03dd281e50388fd1296099427a867117b605e45a58b0b103e0c5a597cb2f02f210542488c0b115a15dc586897b0d8a16fc1254c1b82f2290451d84151836302c57d4c99837a15da61bc0cb186d32de65b819898d3262c0f04b3d8d0e2e844484ad191be))) (q (ReplayFast.packedGroup 6 0x28d45898b2b1a5634325fecbfd0e5e2e2c6324e779a1639dc6534ebd8e263aee4f28b489d7336dc6fec99f1bf93ade5cc8ae69d6b1d4c5e34e3793ca38da759ccb3189531465348d0705a23142758ca6b176e137469d8b589d5f048c26e895c9d0326047404d3b9a76257274fce9f1a0d3ab6151895c9b571d4c6a54cb795fa32dc4ae4d799b5635e2557c56912ea2d5c5aa8aaf1af13aae35b8b411b2d3aa66148dda9d4f1d4c6a44a0993220bd426b8a089d4b26d45b78cd89d472e8460a4e739322167429f8e729d432cc47124ce599ca107a74fcc551be13a7638c89689d37342c6a84e8992ea3a2274ccc2b1bc93a5674a89909d2f278407e8c4e9d2b0e5c23b8e729cfb39f46244e93976e2d62747ce910aa23a3a748c487068639b2747cc2d191a16342e28e6c9d1b01e40a282e119893a2e4d78b711bdd3a265a086b71ae93a1e21b8d1a9cef28ec4c38e7696732ce47384e85978e3a0e67a8b5a9d03290473bccd11996349c2978d59039125b646989bb12da39dc6f74e7f835e39b273ecaeb133539ee24383430f8a38626bfc65b13452e161e18b851afd39e64f38d7e9cef2d546ba4e739ce6304a73acce112f63922662ccbb198a39ce4f78c109ce325d445c8d749cdf26bc3e88dec9cdb30446074e6b93c6196c6274c3d987a29d2700cad11292253c4a98e009cd3375c6658ca69ccf269464e4e65936204044b44da99b52267c55384bb0b062532731cc1512723512730ca3f147a361272fca39146e2e22702cd911c0a2c3272ec34b1bd531e64fe89c9134a2a046664a9594822b3a53fcdd51a72363c51a8883161131ce5de820b14ca0b0c5148acd159631cc6178b170ed2285c49c800f1b1631d453f8a95178d29fe5eb8a7f14f22ac451482c318f21e6272dc20b103e36446454e5999fe349c2e88cd106de328472bccc11971350668d898f1a820f7416f8d9b1385350668d898f07ba350272acb0b1ca72cc45394e5199c22c22727c4c71016098c53a8cb10e2233c259bcdd51a7228d45844b21966e2c82714cdd71c5133ee67d8dce9c9b349c56e80fb19fd38c65c28e30990327644ef8c809c9728ac60a4d55983e35546538e49146a3382724cdd71871391e4f189a69c83375c7204e45977e2842721cd391baa25ec5844e41961a38ec6c74e3f9aa2247c685897b165538f64a4894f11fa2e4271dc97b19c134d66228d351a4e35646504e398fc62d22557c569155d38de5c38b489c6b320c0208cc69c6726946e34e31931e34bc1ee89c29c5f354c716cb13193d357e5b48dff0696046c6cc8bae99d733ac4fd89f913e6357c6568abf158a33ea715ca351a1538a66c78b0d146a3382713c9871a72260451a8dd5161138965c58c4895ef2bdc6c54e23932228265048c129c4326045848e17130e342c61c8af7199233842978caa9c3f385c4c38d0b1b1e36446708af71c2b329c6648e149c3b28b45178b0a9c3727e44f98e19998a32ec504cabd182126264c48ce09917322c50485d70be604f2504ca0514122c5270bc95b12ed38562978cca9c27320c5418ab11289384620984631c1f3514706cb33161535265c58a65145631ec6a4864d1c1714e460a4a87990628ac5e18a39198e2a0c5438ab1128a351458b8a170a722e2455b4e09976e376a4c4cdd7146a30e2675c9f913e612146754e079c0e26244c389811bae338451f8a3d146a2bec61c8c7e9c0f26244c08c1f1612381651c8a3718fe2bea701ca290c222c5a632c98b17863192649c0510892200c46385d704661c843288c92985f29945f08c2e997b01442248803118e0d6465e4e0180a2112440185d7007e324a6a4ca65177a35226ffcb7b17ce0d2c28c4dfd954e10bc36a894c9bf72d3444b85070bf533964c584bb04f6339266dcaa706821e944a649ff93fe1c3c20e8cda98d72ad4387863118d537e655d870f0d6a029a6fbcaa70e1e030c4a64c1593161c3c3df8ce496932d240c28c149beb27fc0478cda9be72a9c1f2894c9be3262c3788ce494e7262c06d8ce4956f262c2028ce4967b07545ed867908c62cf2633ca6517c22efc5148b9317ae17c422887c918ce095254fcb9317c211ac54f4bd193fe16445e84d15956e3452602cab7180a05525f5cbeb14e61a6a58ec99d17c22c726f7cb7b17ce014a6f6cb7b17ce0dd26f5cb7b17ce07ba6f4cb7b17ce1462600cc011546006a6f3cbe714de12926f2cbe714de217a6f1cbe506e137865f286609bbf2f9c53781769bbb2f5451188369bb72e4c5f0879e95a72f845694a1197c22e4c5084bc797c22e4c12a497997c22e4c2584c8594da2f5c6424bf397f229e409c49c393862fcc4bc88d09723014422488030be632f25a2cb450e1e19bc5c84a71968a14b45c84be997d229c45e34b0791fa200c4408b0696a3274c08e881716a1335e4e9831b04022d42587c9d30e1e19b45a84c0b93a604bc5a84c378f5a30dc0ca495b8f5a256c6054d3d92660c5c69e8b0e9a9f24cc6a78cd6960b24cc69e8b04986724cc05c8c32995f0c5c657837708fd376618b8b0f01721472670c17919c215da69ccd3902f125de4bb81789baf05e414483069bab05e420a84909ba7092c362856108592c3612586c50d4a2c32595c24b0ac2041a67cc295075e024c34e8cf9165603d424a4b2b8e522caa6e8c2950e2a2cac18485c09323) (q (ReplayFast.packedGroup 6 0x349c6ac8a0b15e22c4c64f8dd5183e38f457d8b4712e63c044d68b7b197d3c6e1528b8b14d23c5c78c4f0397663c0a78ccbb91a413c5e51580090c8631bc60a8f158a722c5a780cf01157a12144f88c0e93ab27f463f8cd11a4e35640e4852f1996329c58c8d0d162627546194f1393fa31fc6688d271ab232a2788cbf70b96346c5c18cc493ab331c4fe8c7f19a2349c6ac81c90a5e332c6538b191a1a2c4c77d8ef513aa0d8a787c2a50cf22e2c55b8c1518de05346a68f0d942a2c2a785c87d1d413c265158b8b178637e46f880411b5235c475c8eda9be32e2c6f88c1519e63c1e0a68a0714362c2a73bca2b171614e44118ab71bfa39da6fcca2b17860e346fc8dfd156d3c165dc8679175e31c4323800f1b3e2cc46f18f038bda2c2a77ec3ff1cc927565058af1193e375460f8e3d15f625cc5a38b151a1a2c444ec89d513be27dc4e78b011dfa3a6c6088bc5156626447818a351d8e27044d389a9136226cc4d68c8b19ce3764514867903aa2bf45c989449e07277c4ec8a0b15e2375460f8e3d15f625cc5a38b151a1a2c445ed8edd16122e2c515838d1d62322c33c82a5182a24e40a68afd19ce26cc4d38b7b18622ee45348b0b142a398a758cdd51dba2c245158d3913b6277c4ec8a0b15e2307c71e8afb12e62d1c6868747136204044d3890f16f62f7c6188bd305522cbc7678c1514c619347044efb86c627dc6808efc9deb3bd44fe8c7f19a2349c6ac81c90a5e332c6538b191a1a2c4c6194ef593fa31fc6688d271ab207242978ef51996329c58c8d0d1626327c6ea8efb1b1d3bd677a8e9b1dfa0d8a77dcf01198e27f463f8cd11a4e35645058af1039214bc6658ca7163234345898c9f1baa307c71e8afb12e62d1c5888ac5157a0d8c4ec89df13e2273c6078c13090a02943958e591916114477d8a351d8e22dc4e08dd9134e26bc4d98c3119ce042c55680791d613bee6938d5914162bc46ea8c1f1c7a2c546868b1115f61cac64585351452234c76e8d39161231746188a69014231c4323819918de336c62a8efb1a4238d45d08ab69e033bf41b14eff976e284277dcd271ab2282c5788dd5183e38f458a8d0d16222bec3958c8b0a6a28a44698edd1a722c2462e8bc3186229a40508c71127236245c988b71d9d3bf64e78b0119593bd64fe8c7f19a2349c6ac81c90a5e332c6538b191a1a2c4c64f8dd51b1e27f463f8cd11a4e35640e4852f1996329c58c8d0d1626327c6ea8c1f1622331c5058af11c7a2bec77a872b191628a477e8973168e2c545598abf178a2b041b189d913be27dc4e78d011822234c05289911cb2339c29a84511df629b451a841315be3b1c4a289c11726269c4d68dd89dfb3bd44fe8c7f19a2349c6ac8a0b15e207242978ccb194e2c646868b13193e375460f8e3d15f62c445598bc5158226cc3958c8b1452331c4f189fd18fe33446938d5914162bc40e4852f1996329c58c8d0d1626327c6ea8c1f1c7a2bec4b98b47162a277c4fb8d01134e2dec4e08c31161229a405088b71d9e2e4c105894518e2029472c4efb94162bc46ea8c1f1c7a2c5429a8a2915662f145608edd1a722c2462e838d186229a40508c71127225145d48c149deb2afc1b189cf19592dae5b58ef49df30a940ea8e209cef2f0c5c58a2b1ced3bde63f8a0d18893bd64248ca29de7083c13b8e509c570ffc1c88e509ab7256c4bb4cfb95962b2456189c913e227dc67d8d5a98ff2b2c5648ac306c6273c6568e9b93e227dc7364e219c42385c71f8d2a9397272c6824ec586963b146ff4ca5931e2d9c5c38ca51562161c0138c0a9ddf28ac3748ea197163a845394e0792b617441b78cc11c0e33445208a43148a2bec71e8eef12f63bc42978cc91a5625dc74d4eef94762cac7778d2b199214ba71ece3d12a631fa703c981130e385c7038ca7199614bc6648d2b1aa238ac5954ef1983e3bc44c0897b199633446538a4119c13bc67778cd1130e332c65389889ddf28ec6558e4899d328e451b8e3d1629356e6ad8d5d19d22a0465249899312307a776cebf19a2325460d4ea9945211442f88ea915bd313e3d08c4e9dd32edc7744ee382163b8a5b1c9131422310460549e993d227b45b14ee99dd23822775cddb1dd30a744bc4ea3962e30bc75189389dcf11445db85f1185d393e1b28e4e9dcb2acc5568d1e9dc72edc6a54b8f94562e3c43e8c149b2b08f46ca8d449dc328a41618567162d2ebe514823d18e236566378bb90012308a638c451162d357e6af819118e12d46558858716a12d3e26f8a1d1a21357e1a589af1bd2357c2258b4f1b2a346a6ccc809024236646ca8baf169e346a76fcd931a56343476aced51b1d3b764bd81c90a5e332c6538b191a1a3b426fcca2b071a2acc73bca611be138be0e4852f1aae35445958e2f1a1a2c644bb8e76969b2d346fc4edb956a2aec6b54eaf955a3aba5feca2b11661ba44058bfc9c5b38b47634ed9992a3b1a76bcc1f1dab38b46ea4ed3903e31ea768cc951a713b3e5898dd89d9b2a9c5508d889d9723f465e4a0d939234126e4cb691bfd3416682853d1b922a045064ec993d227b46be4ec79baa2c226d5cbbd1b553b163298dea9c7b38f463f4ec383aa19e459e8b331a893a0651a8b2b1d022c0c6538b191a193b066958d0d1622322c60f8b13193e3752645ce3d19153afe64a8e2698cb) (ReplayFast.packedGroup 6 0x36ec5d18c5915ca37145fc8b7b1a6a25cc5a38a0d09d633f26e2cb8b156e305466e814d176630dc69a8dc5086e28325eccd4d1272003c60a8b8f166233bc5fc86e905aa2b947818c37069637145ec4d81998e3c7476a894b1a1a3afc5058af11c5e38f458a8ca119a23cd47168f3b1d9e257c4b08b8b054a289c5e186791e7a30c45b78d8108a2320a6c0cf2f0c8e24e40078c6f1b02360c60a8b3119de2fe47818c37169a0d2c6cc8bf3173e3b346e2872f150e03441388a1d159e29d45428be89c1739646df8a6507823b3a731c9e30aa2268a6dfc94b1a1a38b41528a270cf2331c6df8b8b054a289c33c8e63054a382c6418b9f1ced398e7318539190536fe7978c831e6738b45c58939182a2f0c02083c11d9e2e4c7994dbd97160a9433c8bb91b7a2ee45c582a5144e19e47058e630a72320a6decf2f001e2cc463a8b0b1436325c1e08ece9c172e2c1528a270cf228545858c831c1605326ddca1714322854641845117160a945138bc30cf22c2c787875d029a0b9c16a887d071a33746dd8dbd1b7e2d6c53a8de1087e23b46028c89169a2eb455a8ef4980b2a646024dc59b8a34e45898c9e9b8b34d46e2827714193716424834b16de26b45f68cd11bd20af46e28ca317fe2d3c5be8bf711da357c5904bf397f22fb45c58bc31c4a312c590872f17e62f6456a8be9172a35aa6cccb8b127230545fc800f19de2cc45e1804105aa21f45728bd9173e3cca5ecc849135a2e2c5858e2517b228745fb8b5b17fe36645b54f3d97160a9433c8bb91e7a11446414f3d9e5e191c00781991b3e2cc462a8f031bc6308a79dc2a5144e2f0c33c8b9314ca2ef46418e771e1e31c479cc0411e6f3ccc49c4e5397162a1c3748e529e6b252c76a8a0b15e238bc71e8b151a1a3afc2e8836f198233242978d5712ee247c76f80a51cb238b445b8ecf1dce30c44d78b7b198e25cc5a38c991902112a799cecd12893cc65458b289e572a245944ee7944e02847734f2f962e28a46414eeb82ae2ec47754f2d99062edc5c98a691c1230bc63a88231be635a264ccc5d192a34e2773ca690a6a2edc6418ee718e2055c32381991b3e31546f18c229dab3b544bd8c991e5a3b544bf897b0ba20dbc660894b1a7233242978f2f1ab2349c7788ccb19163cac2978ccb1de2329c4bf8c8b13161cac7204f2f9dba3b52796cedd1ab2381c6934f2b85522a6c5de8cd29d673acc20f4a8782761cbc5be4ed593fa3b546ac8d2719a231144e78cfa9ab7356c48f4f07977a04ec625814d171e320a784c80b0e5e213c5264f1f87ee20fc6844cb59ab231dc6608cb519713b565058af11c5e38f457d894b1a1a3c8c5058af11c5e38f457d8ed5128e322c6418a0b15e238bc71e8afb129634347168ebf1a6a2c5478e8cc71e3e16fc5dc8a2b17162f0c6508a0b15e238f457d8b1505523b3c5c9881f14c63c246fc8ecd19e23c1a78fcc3105523b3c5de881f0b86396478f8b7b136225cc5a38c8111f13c7e7778f1f150e25cc7328d391626327a794c0271ad93c9e41d89689e4b28cc54f8a11004e36e2672c009126228cc54f8a11004e36ca62cca2b171621f46728c589e472c4c6194f0b94563c2a543c3ff1a722c4c64f4f1f90762832777c8b31ddd292e54f8b289ddf1cbc7774eb193621f446f8c3ff1bd13c2e5728b211e1538be0e4852f1aae25dc76b891f1a1a38bc6954ed5928e252c6868ed51e261cac6454cf18c9a31d45198ecd1db635ca66fccdf18c6150c6784f139296343476b49d58c9a31d45198ecd1db636345598d891be7267c6f94f1d9e3a320a77acd8d150631aa78ec9fd18fe33446938d59039214bc6658ca7163234345898c331e3a3bd44fe8c7f19a2349c6ac81c90a5e27546658ca7163234345898c9f1baa307c5888af11c7a3c4c64581d514162c54209867914522b145638df1198e3c744fe8c7f19a2349c6ac81c90a5e27546658ca7163234345898c9f1baa307c5788e3d1e02282c57d8a351d8e27044b98b47135a32fa6f8cdd917262ef45328dab1c2235143b48ba51a93191c7098ae29e2727f463f8cd11a4e356464f8a351d8e282c7898afa9e3b27f463f8cd11a4e35645058af1039214bc4ea8ccb194e2c646868b13193e375460f8e3d162a2c445628ac71dea331c76e8b0917862e2c5158f1d1d9e2e4c5de881f1a9227f463f8cd11a4e35640e4852f1996329c58c8d0d162630cc4fe8c7f19a2349c6ac81c90a5e27546658ca71632343478e8ecf1626327c7808cc714162bc46ea8c1f1c7a2bec4b98b47136237c45318c3116f632fa6f8c9b1198e3bd44fe8c7f19a2349c6ac8a0b15e2072429789d51996329c58c8d0d1626327c6ea8c1f1c7a2c5478e8ecf103e2ef45c98edd161228ac5c58bc31a723c044698df113fa31fc6688d271ab2072429789d51996329c58c8d0d1626327c6ea8edd16123bd45c58f01198e2f6c5258eb09be337c40208eb90eba00245858f190bda30c478f8c369a93322c1528a651a9237c43b48a87008236a46b64f2181e2108c4b44f1f87fe372278ec9fd18fe33446938d59039214bc4ea8ccb194e2c646868b13193e375476e8b091dea331c5058af1183e38f458a8b111e3a2c4c64f89fd18fe33446938d5914162bc46ea8c1f1c7a0aa457d4f1d991619e478d8c331a4e35640e4852f1996329c58c8d0d1862))))) (q (q (q (ReplayFast.packedGroup 6 0x322c5228c830ba20dbc660894b199214bc5fa8ef1128e322c6ab8eed1a1a290c6228cc712e6260412b88d30cce3c7409d89c51c42334453c8a7b14fa2b2c5668c1b1996329c1548cd3177a3acc6ab8bf50ba20dbc6608981128e252c664852f1de2290c6458c83138a38846688c1b1996331c7768d0d14f229f41548cd3177a329c09d8bed1ab231144b986671e3a2f7474e8d1301f612044b0895f15362c246708e651076069465a8bed17b6095c4698cf713f6387a65acc77196a1fec1318c3c9d673acc0058b4315362c246708e2b17da320c5ed883b034a33dc7848e1e9c57399471586ed1e12343a522c5c319713c1e5848cab19c13c265de8c8314c63c9428d8f0914193ace5f68d5918ee3acc65a4e1f9a1e3ac45ab8b731a8127ee4278a0c938b04ec4a58eed1a1a356462285d106de3304664852f04ae331c51d8bc3171628ac66889c7138a27cc4fc89fb1c4e332c6088e1f0552334c5c98bbd1e0e31dc0058b43148a263c5b0875d029a32cc5b38b831d4233746528bad0a720b541c68d5d1576284c6e787c91b99387e2e8836f1982252c664852f147633446658e27171604ec4d88eed1a1a35646228cc712e6095c46986671e3a2f744598e1f1d3a2ecc2f68d1301f60aa4669815712c22d8453b875d1466256454f8bd51e152d864e289c717ee1fec5b08c76948b28ec7128cd117ee271c4e28b609c3f2f74776852f147616fc6688d0f1c4e372463e8c9e9aaf252c5fa8eed1a1a35644a385d106de3304664852f1de2290c4c0825711a6331c6ab8e1f17ea355c4a585d106de3304664852f1476332c6538e410ba20dbc660894b17ea3bb46868cc71302029465c8947199214bc7788a431996306c5668acb12e62d1c45b8cd3128a343c5bd89af197d387e66889c7138a389c7108e1f1996291464f8a27014a32e46418ee71906289c5e18c9f0a5e332c4698bdd149202846878b71135e37fc63e88b719a62e4c5328eeb17622752773c8b719a629947738c711a1e24e40078b71135e2e3c63a8c771dd6002c63e8b61038a37fa4a2cb9319061144514853514de29a47058adf1432285c704831d188231d41e68df31ad22ac42fa8ae3193305745ad4d7f93c626cc6bf4d57929617441b78cc1199214bc77889471916355c4a585d106de330451d8cd10e56387a6abcccb194e1cac7204bf59296349c6ac8d0d1e462fd46938d591dba252c6868ebf14162bc47898e3d162a38b42e8836f198233242978d5712ee247c4c08cc719323b7c4a28dbd186236fc5bd8b4716de257c76449459a4e35642e8836f1982252c664852f1aae25dc48f8c991dbe34345fa8b13193e34e476e8ebf1a6a282c5788f131c7a2c547168cc712e6251c4c086671e3a322c4a285c3186239641ff8e4d1cca22cc41d89ca97eb349c6ac894b1a1a3c8c5fa8d271ab217441b78cc1129633242978d5712ee247c67d8edf14162bc476e8f131c7a2c546868e2d1d7e260478e8cc71b7a30c46df8ed1190626bc75f8e2d1a6a234c5b783c11cb237a46f58c090ca62ff45064dbf9d9e299479d8dbf1cb13b463e88ed09b7b29a46de8f3d1cb12fd66938d59129634347918d271ab23b7478989471916252c6868e2d0ba20dbc6608cc90a5e355c4bb891f19f63b7c75f8d3514162bc471e8b15198e260478e894518622fd46fc897317ba234c4d88dc9186e17b45d988b3171604ec641896112be33c45f68d351a4e3564650825711a6199c7588e651cde2d5c5b9883b034a30247958f311a822b945908bd114ee2cc46b94cf19a722c4c64f4df98b8639625face4d0b863962726cb8b11a6199c09d8c8305523b3c5de8eef1c9a0ffc69c8b13193d39365de813b17da26c44b98dc91d3a30dc72685ed1e06055c3ae8a3312b22a7c5ea8f0b92d220ec5944e9d936203c474e49459c5a3afc6418945145616fc5dc8b8b1786349c6ac8ca115e22fb409d8f0b17ea0aa47678b9314c637e46788c7b178e3bac50d87c9004e2c2c0a682e7169a31ac61049458b86396267dcd271ab2252c6868f231933349c6ac8f13129634344c089470e56322c4698c991dba252c6868ebf014a39645058af11e2638f458a8e2d1dce22dc7674c99993230c276acedd1296343471680a1193230c24c0c981139e3b524c0cd5b1c0e349c6ac8edd14162bc47178f059c7a2bea796ca6914de3cb276aced51e0a26046688cfb1a693c1676a8d271ab23b72614cc2915a52d762e58b5d16fa35b450e85571a21293633c872f149a146c2268c6f1966353450a8a869e5b320c5148f2c9587320c5148a69177229bc5668acb158619e47828baf08a231c46288ba91732191c0cc8c4d1c2625146988d9f1b8635b45568de300ae347c2f6870917c53b5676a8d5913fa349c6228cd1139e33ea796cf2d1c16285c6a24a45841622dc6694a438ba20dbc6608ce91c4233445218a4517b338f458a4d8195be3ca60078c4d18ea2b4c0ae8f289c172edc5378b930c8e003c7098c7515c61da46ed4f3596b630d276ac94b1daa34347914ed59daa282c5788e2f1c7a2c5479a894b1a1a3afc7058f35129634347168b8b1daa0a945138a0b15e238bc71e8b150cf2328475f8cd11e3a331c79d8ecf12c2257c6c08a5b14d2320c618845116de2f647168f3b1d9e320c22889ad054a289c33c8ebf19a228541438e5315ba) (q (ReplayFast.packedGroup 6 0x3c6c6188ebf14162bc471e8b151e3a0f045b78e59054a114476889af16f6289c75f8d3512e62d1c72989af16f62e2c75f8d3512e62d1c49c800f182a2cc43748f03186e3b14640844a9ca7353450a8e53128a32042254ecf9d9e2e4c5328f3b1cee2c5c7998cfe928b37a46f5865314193b164d78ec514193a8e6638e2f17a629046938d591dba252c6868e2d1e26251c6728c8b144e2f0c5058af11c7a2c5475f8ac5158e22dc0528ecf1cb22e4c53284511a92285c7518d271ab2282c5788f131c7a2c544a58945186226bc5bd8973168e3b54640844a9d4731c479c8ea29a9311445328b931b022b7c3b48d4899cb29046938d591c5e252c6868ebf198e356c78e85c30e56396476f8c831a4e35644a58d0d05523b3c5e98d271ab23b744a58d0d1c5a282c5788f131c7a2c546728c311c0e3c8c6938d591296343476e8e2d14162bc47898e3d162a33946188bbd1dde26ec75f8d3512e63bc45bd8973168e320447c4ef19de2399469c8b13193d381e1ff8d391626327a778c83b141933965de8ac5158e16fc5318ce51e3129065208ef11ab2349c7038e17123d3bc67788a3d147e290457d8e3d12b625dc48f8e811a56343476b4a419de229045fa8d591a4e27f46684ee39a9a2ccc59e4aeb95d62c2a705cbcf161d290e3a1895c97eb252c6868f231de2252c6868b1317ea28fc51e8f131c7a2c546638a43135e26b46188dd91c163b8a521cbf5190628a4778894b1a1a290c5898c9f1baa28fc51e8f131c7a2c542098eed1a4e3c746638edb17ea3bc44a58d0d14862c4c64f8dd5147e28f47898e3d162a3bb46938ebf198e3c747758bf51de2252c6868a3f147a3c4c71e8b151d7e0f0472c810b14d2320c5148b13193e3754209853508a231c400781991662370c45b8ee51b1d3bae61888b71b1e3bac0ea8463190628a459f84131a6a2fb429a84511a9a003c5988b3d150e2fdc590800b0d6e34dc12b8e891a36083c5c38d049a6f1adc0058535190628a4228841303aa35340078b31167a172c5fb8463150e2dbc59f89c11a6a25cc5a38d37157e29145368a0d041e35ec6cb89e908963a9458f8aef15ea374269bcb6f138234d4506820f1af6365c69b89e9089634bc7528aef160233e2775c3c119fd3b6e6ec8b9314ca082c76d8a3f147a3c4c71e8b15041629946418a29129634345898c9f167e104c75f8d3512e626342288adf0c8e24e40078da318762cc463a8cef1dd630dc7058c3116d20d2c68f8e4f15ca1adc6bc8a7f08c62ef46764edb99fe3b8c6188edb086235140078c751b5a36cc6d58bbd1d86384475a8769055e2e9479b8e1315713b6e1058a65190628a45898c9f1baa2cfc2098ebf1a6a25cc76d81d51b562ef47088b8d02ae1da45728c370d6e2ca45b4834b041e35e276dc0a51b1d2ae65568c0c9b6702946c74ee3841629945c98c831452104c51a8a6f02162edc7718ec11a8a1da45508e35156217d45568939001e06646378db318762cc463a8dad18aa2ae476d8a1116b230342f18b3d19622d126bccd791bd1347e68f8a7f041e2ef45254d1f9bd2112c6cb88b91419382e2098a650416320c514845115be06646e18c55001e33bc63a8b31127230ec3238da31726355c6378c67146a29bc0858bb71dd23b047668b5914362ab47058d1f1db62a1c7278a70948b14d46418a2908a2104c0ea8d4d1836355e6418bc515663cda60dc1d5173e2ea47084ee588c62ee47618c51150e38442e58ba91dca3b02521cef11296343451a8ec71626327a760cc83145229bc0858f371a892fd67788bf512b625dc48f8e8119523b025facef11296343451a8ec71626327a64acc951ba93bc67788e2f9ab6381c6938d5914162bc476e8afb1c5e38f2625c823027e36226e4c9af1b912ebe5348bae98b32e3c0a6813b18b22e8c6254ef19de22fd42e8836f1982252c664852f1486306c6658b04948733447138ccb160936062288d809de317441b78cc1129633242978bf51de2251c5218a051c7a355c5228f071df2320c6638e211836327c5668acb14fa29e433c8eed0a5e26044698c731e5a343c4d78ef7177a29945c98157192e193418e8c4118ea28cc6988d9f079a18ec3ae8df29def31f45b48ec51ded38865de8a65172619e42e8836f198233447108bc3144e2e2c6418ed31cee286c7068f2e9da7320c5c989d51da53be666385d106de33044a58bf51dda26046ab8a451e0e2f742b38ef9199208f468789470a5e3bc45218b9314ca2ef46688a7914fa2b2c56688d3135e372460d8c9f18fa055c64b864d18ea0c746988d9f18820f3431d8a330eba37cc6414de19226210c6c54df3801e30ec2f68679145237cc6f08ae719122e6c5cb8b991b1229dc4118ab10bea2b7c6c58c6314322a6438483a71e693c1e5fa85d106de33044a58cc90a5e3bb46868f07198e3c744c085d106de33044a58cc917ea355c5228c45128e14bc7788a431dda25cc5a38c831452114453d8a3b13fa334253dce2119a229e453d8c1b149a332c5618cd31a1e26b45bd8cbe9e0f32e47838e2119a2306c66583c119a53c1e2978a3b19a2389c66583c119a531167768c450a5e234c2e8836f19822f7411e8567054a3be46878cd11836332c66989c51e0e2cfc7388a0c938b26b45b787d11bd129164a58bf51dda34344a385d106de3304664852f1de2) (ReplayFast.packedGroup 6 0x339a559cab30b0e382a4e1c6cb08623cba543c463150d2eb64f78e429a4f2ac45e58d26946328b45188bac98172ac45768c0a9b4f2a346d34b5f87222a3a74cca3f1c022c526d3ca39146e369a52cca8d147e28f46d34ccd967e083c7384f2d8826320c7968c8493fb27f46664e23939e27dc4f88e2296572cac5868c390fe622dc6718eca9e0b1fcc45b8eca99d733ac5c84e3b9baa307c6c7872b19153796393875f1bc937ee2b3872f05a202f45348c511a0e37ec51086431262361c5988a2f16f9342e6eb8d911b1e342c7828e3a94af2c346c88ce895ff25f44c18a8e9bf729a46fd8aff14ae296474c8b5e9bf7146c3318c6f14b9296e5468d1694bb2a3473085350826353452e8f2e9cdb10c41de8e429c6738cc5204951951a322c6648955129625444ab8c929ceb39d464549f9947a28dc655ccab1ce9313e4ed8c4f157d2a3e4c48ce9161233844f7ca3f147a2f624fac9f513de2b045478c129ca323f44c48f0519d23942656cc1f191534066c88c8a9df71d4c65b4abf939e27244f889f7157e3bea782ca3f147a3c1255fcabd157e34046564b758d3e11ac3b48a671d5e2dd456949f39dba27cc4fc8e6c99bf1f7c1308cde98f3272463c4b418d6e2d0468d4c7994822a0463c8c9c960f322c71e82a903b22c1a708c1d50cf23842774c76914c63ba2709cb951c25306e33c8a5b1835324e57c88fd19253af65c0817b1d793ad65de8a651d693b2e57c8eca9bef267c6fb49ed93da37ea5a6ca311699271e4e389eb13853b065348ec0996f177c65b4b8d972a2e32754ca651d513c864b78f209e1f289c7874ec388263b0a6caca691b2931c65148c7098a308f46284cd194d23342757ca671d5d279e4f38aae92db0e444b64e5d935e3972749ca631d25342e6858e049c13298c7044d0b9a16253a74dce9b1e0133a66718ce89a8319f46ba4eb79d6e29da73ace75183d392e5c5838d1c9533366948d411999399e5208a831512399a542cc791a513bee52084851df6303c29e8cad150a32724a9c36f18ed29065468a4096972dcc0ad8b4a986b16e461a8b7c9ba7374c6c84d0b9b2225f44c18dd39ba628d46854cdb933e336a63fc8dd1c7127960a989a0996f29b45568cb6969327945a44edd98fe3b725c8cc7f1db931e663f8c78999f31fc4fe8cce999b31fc6664ce799ce2e42675cceb1721364e4a98d929927254c6494a4798fe291a6b2cc7f1ac9342e4bb8d0a92b7256c6574d6f98fe35ba6b8cc7f1ae12b3e63f8ace9b1b31fc6c64d6798fe359a595c9531655361e63f8d869a5331fc6944dd392a6374a6a7c95b1a9d32b66568b90964b31fc5924e73972232b47468ce71ce62b8271bc9351c6d349e2c38b0e96c72efc5e58b6294872ab45214b4997020a4c1968b4896d726b45b54afb9c022bea5c6caed171933460b58b589c732ef45e34e879686002c7434d25814a32e2743cb830f863a1a63fcc7f1a49283e2f88bc692cb25945078b1693c327845c08e389aff1f546bf4ac9977617e45ac4c8b99c6322a716cc1f1a2e327c6ea4edd98f234a2545cdc71516269271fc9771c7e3b746958d0d1c592c660e48a0b15e214bc58a8b191c7a343476b4b9186c634924a9c91f12ef256c4bb494f929e252447e895317212c6658c8ccb194d3c064e78b011a4a32b41b14d2593922a346928a409c2b282c5788f049dd30a442358ee902ba3a0a6dbcb95156236da4aac95512fe261470a89889a2f345c5898ccb1a1e329c58c8cc8991f323c4098d109df73c0477d4a559a5a371c6a0ca8113492e365c68bac98af2e945854b8593ce2e12753c2a51d4d39fe5138bc318e224e460a80411b11293e2288a2918e2293c56f4cd9937a336473f8dee9cbb2da472e499991c23622748c9bf1d2225a44cc8c5699ef33dc6a04d4394aa350a593ca2908a23532520ca41164e2b244fe8cd09a9329946418d4918e2285c7944b2794822c9c6938d590392282c578852f1c5e26345888d271ab2252c6868ebf1e452c4657d8e3d1622343458c8ccb194d2c4647e8b111aaa25f45818cbc9d7f29046938d591296343475f8d3514162bc47898e3d162a256c4bb891f198e25cc5a389471c5e2b1455e8ac71e3a356c645841317a625844af8baf186231946938d59129638bc5208f131a1a282c5788e3d162a251c6ad8c8b08263afc5628ac7116e02946728e591b02320a632cc9508c607546a58ce516de0f0472c8c65190628a42288d4d001e31345988cef167a2a1c5ae8b211e5a3aac744820f14193aae24286b716f634d4506820f1d5635dc6348d7b0896366c02d89e9163e2bbc7188dcd1ba1319651a8ec718ca327a796cc83155a29b46418a2903aa306c79b8b9d174a38425d7cbd314823afc5628ac7198e1d7c5d7810b1e592ebe67283c1116e396464a8baf1905352e33c81d508262b145638b9314ca2ef46418a291a963514708876912722e947098af69b03299429a8a2908a236046a48adf0ed22e9c49c819915ee009c5a84d5b9a4e35644ad8977123e38bc51a8ca91d8e319464f4ce59626376264acc951b1d38be6418e2f1a4e35644a58d0d1e462f4c7178d271ab23b744a58d0d1c5a3c4c4a38ce51916289c5058af11c7a2c546ad8cc71d463b7c1528ecf1c5e29046938d59129634346638bd31e26251c6728c8b1dba38b46ad8ea31dbe))) (q (ReplayFast.packedGroup 6 0x3b7c645894b1a1a2f644d388b719c93a8e6188c5d1a722c4c64f49a7960229a46418a291726082c5db89a70ed2285c6a286471272384c7668ae29dbf38c458c894b1a1a3b7c6728b9319063a8c5158bc317b22e2c7628c6916322f644a58d0d1dbe339440f8ea31716262c66381531e062ef440f8b8b1726298c6e68c791d9d3c0e6188b13193e2cdc5b48c3702ae3c0c3ae8a33140e299c6e64ec59da230c45318e531bee305471a8d889ca72ef440f8ece9da328bc51a8c9b1632252c6868cc712e63bf469c8b13193d3b3e0a6864d1616286c7044edf97ae2c647898af892bb29ac556895d1a320a8a751cb19129634346548ec71626327a718cbd71632252c6868e30962f2c0433c82c3172629945de8b17185e191c49c87691b122ac45714c9b9632252c6868f229c8f290449c49bd957e2dec4de8e4695d72e8c5754c57973a315a6cac6791b2927ae3e889ea9e3f31a46f48b731bc52c6647e8b1893e707242978ccb194e375c76b8d511a5634326f1c9f113ee38625afcd9b1a5e346c5c18e189a832afc4b588b9167e3502748cbd313d23a446a98d511a563c8c6868d5916a2375460f8c8b13162cdc2df8bb91716317c5158c3f16be2c2c4528de30c862e3c7258c1513e62fe4374836f15e6290463b86ed10763c7a6f1c9e917723a445af8b8b0b7e2c2c4528d531aa23afc7818d2b1e4634346ac8b511baa307c645898b166e317c5158a35187e2d646118c091bc61cec7258c1513e62fe43748af314820fdc64d4e9193d228bc6cd8b011aa635446958f231a1a35645a88dd5183e322c61f8ebf11fa25cc4c58b370b7e2ee45c58c5f145605341738b8f1c96305462a89f317f21ba45ac836f148231dc7488e87139d2d4675f85bf17722e2c62f8a2b146a30fc33c8f1b14d2285678b8c231b3e3cbc5578e558a72285472a4d9f8c8e003c6cf8b311e06378a63ccbc3190637dc5568c7895ef2af460849c1957e2d1c4e08971197d37365808e2319cd3b664e08ed89ba328e451b8d8498331c2460c4e319dae32543958c8a95df0c7c55f4b1f8f422afa4f4c86f157d366e12b8abe9af70f8455f4c6991a62afa6bbc747157d28360928abe9d5707dc55f4a2f8cce2afa516ca2d145e29da590cd9115f129467498a511bcd291e6ea8ebf195a307c4b28c8a9a3328145018d191772341c4a38501148d288e5dd853f16b12de65bc807701ae310a4f2ca1914e92da64dd8b689d1b3a346834afd854a2bf25d6cdd5183e2eb45458bb916be2df42318e429d3f2ee474f49bf937e278c4f24b5f8b7e389257ccaf9191529ce4598a2b14e539e65b989bb1cf2264c5af4b89971228b46244b8998de2e24510ca2114463512702c7f11c092d7663e8d1707223722739ccc90a5e332c64f8b6b19a62c4c1998e72981f2b045638c11181d31364ec8c4e9b032afc469899115c22d2c6084c13999214ba562cd8f183e33a478785df19052af655e8ac5182539ae55f87a11cd5350e55685df12b92bf657e8c829ce732e46864f0196f626f465f49f393e63c02748cf010dda185474849cf939e39ca66cccd91e013c467888f009413273c5044cc5998a3c0273dce7b1e013a564e78e949d1f3a3c7804e8d9d1a3c02609c9cf182532ee65d8f00981f303c7804991939e264270cce191e012b864e78ae0967301b459c4e7996e626ec6f74b7f8ad22dfa614c5f109ba30a45274b7f96fe39e26f2cde508561c9c6a14c799456362270dcf011c3631e44d28d289aab23f46ea8c1f1aaa363a72ccb9314c635a24a9c53514d231c267bcccf19ee254a632c451185d29065208e33151236325d7c13b1e052c5e58b82c319053c9e4b78f2697b3282c5788f1317b1356e641892d198d3c7662083cd16592c3e02f8b0e928f16fc5ac4993932637ba6f5cbc10222266a4c9c9931bd534d65688b149607379c5288b58997b23f45088a651aab1cac6454caf814232ba75fcdd5183e2eb66748bac9d3f08f46574af9960e07641548af89be311446284c8592de1bb479349a7998e320c5c98a6914de3824617864d18ea208c6fb8d689e1b19e45c58a2714d22d64004893118de2cc47868aae935726ac55689a7137a339a79bcbc314522ab479b8c8498bb2afc4698c5c976b2ed40798bfa944b28945108d889acb280c5028d6499d733ac4fe8ebd18f226947808e1b1a512bee47e8a3f147a2bea656cdd51cda32b25b5cccb157e049464f8cd316d631f26e4cabf11a637225b4cb69037637c2597ca35165e3a7a588c0a11c8538be6778d109817017c6054967827e257266bccd70fdd26565358c7f18820a8c7578c82991b32344ca8966995f29a45ac49779cda289c58b4e058ace22cc73a4aaf854a35124ffc2fd14ce25725e7cbb714ce2aac17e8bcf142219344ff8b0f05aa320a794ca291905340e5a18d0295172f6c2808b2e94832a2c5204a8d951a3ca24aaca8d12a938fe5468e3e96332a3458c4a5594aa29026a4ca8d1a9138b65468e2c9a2f2a3468b4de1951a3782789ca8d1e253c965468f249cc32a347304e5f951a397a696cd2d148136c65468db09b8f371c5204cc9951a33226b6ca8d1ad92b8e5468ae29b172a346c54db9951a36e2548ca8d152135865468d60993b32745204b89951a2e226c2ca8d1b0934365468d0c98632a3461849eb9626327c59b4e0b85fa) (q (ReplayFast.packedGroup 6 0x26345028a031c4e104c29a8a2908622c9c59286471272003c6d18c3b1662393c59e8a7f1d1228345c8836e96fb322c54d872b1782363a542c971191632b42098a29150a32e40528d8f17a6118c6a6800f16622df45fb81dd1c361adc5068ceb06dd386e2538e1b141a27dc5af4e1b86de386c75e89fc950b28a475f8413146a3b1c4c68a051406389c29a8b27164a191c49c800f1b4630ec5988e4f150e29fc7448a0d150a0dba4b8cc831d7e23f469a8a351d8e2cfc4b88a3d072233546ba81a512d12f3e6ea8c1f1d7e23f440582c3197228fe2e18c8a936f37546c78ebf11fa298468788b719c9298675f88fd146a3b1c4d789c09a6b354c6a88dd5183e34d46458a3d1a5633245304a3d937626dc51e4a619d7e23f46ea8c1f191625ac5a38a6116f632fa530cd0f15f233925cacb951562298269acd35147e390c75f8bcf173e2f044f28cc7147e2f3c75f8e43173e2bf44de8e2293cb32e44f28e1506dd27961528c8315fa331c33c8a2713ca320c2288afd198e0a9433c8a27171637dc60a8e7f08020b544d48dcd1cd6344c07d82871e1e191c0078c5b1b4a33bc5f78d2316b62a5c56b8c0093cb24e46388f0f1352344c6e68e6b8faa39ac6bf82f91bc53c3e30882871a9926f64ef89bc95fb19e457e4bcf998e34d451f8e43179e331c6418a3f1c860a9475f867917163c3c75f88fd198e25cc69a8b470782376468b8b7b135e32fa787ccb908a2172c7878c4905aa27925e7cbcf197234bc675836e9a5f2f6c75f88fd1baa34bc6818ac49a5f331c6418ebf11fa340c6978f0f058618446e68d131afe03f473d8a549a5f331c6418bdb1d7e23f46ea8d031e1e2b145f886111b9a34bc6894afd95fa29b463c89389a5f26cc7354d03998e320c5fc887d141a340c6f14bcf998e320c1528ebf171623f42288c591e1e2fe41c682d5179e2fdc70a836f141a2d0c0058d2f1a362e0c65d4cf78faa39aa5e7c4510cf231244f2c75d18de33744f28b269a6b354c6a88d2b199234d24decebf11fa25cc5a389bd078228f668b8dd89a6b3afc47e8c3f12e614bc6658b471e4634f46878b7b136a32fa51fcd531aa234e46ea8d2b199214bc6658d8f147e376468b8c5d1a7928fe75f88fd1baa22dc6c74b0999c22c226e9cdd3147e28f469a4dd39cea28e451b8d349e2b28a478a4a479baa307c6458a29148d34be5a18d2e931314bc6658ca69a5f0f0c6974e299c5222dc395895b131138a67148dd3160e256a567cd2114462b3a75dc32d1d75305e53582fd15523bfc3268a331882366c00482a31bce305c6638ad9179e36326cdc14500f236324dfc6ed1cc93b665bd8d0f1db13aae11789789c2b27244fe49899312322a692cd251c292de67558b7896d331a45b44b1f963e26fa73ccc691cf132364f48c8c9daf3b5c6cd8cf69a07366c6814f019e022afa4c9cc69132528be5178efc9e4f28bc79349ab93562afa546cb39157d39766348e5c95e72bcc76b4b419b362d025a5cc69169533366668abe970b2e1455f4e879b363a1a75dcebb157d2d265a48abe9c6f38dc55f4ebd9d7a2afa4f0c9e1157d398e58f8e6296032c0454649cf9602273a6a4cb011a9137865808de09aff2c7c6bf4f119b363c4265fccbf157d3c965808f249d6331a47584f21945e3c824e2cc6913893a565808e949d2f2c7c74b4e6f98d239ba732ca2f1cc939c67388abe92db25b455f4e899d122afa54acb0115293a2e6348e8a933f267c553811d04b625326bacd75157d283663b8ed69b97372c70a4d6f960235ba6b8cb011ae12b3e5808ace9b1b2c046c64d6d960235b2571cb0115c5362e5808d8a9b732c046dc4a9196022a42689cd131dad32e665c8e1493232c044c84d7d9afa2afa570cb0115c1328e5068ca29a5f366c6974b1d941a2c726f7cc691bdd37b66348dec9bd331a46f44d7b9af611c268dcd9b1a3534766cd8d1c985b27a46164c439d56310a684c9e91a11321e5778c8693472c7c4d149a1963e2682574cb1f15d135de6bb890e96ff35dc0d64969945e25a255ec9c913f9388e5808e2319cd36065808abf180e360455e802116fd38fe5808aa11552362a4cccc831bee266272bcabf1c2a333c52a8de306de3af472b4aab96022a845558a94986311445964b199b362d5c5aa8d1a97b3188469349f39602155c3108a90990b28bc6424ed79ab2385670a8d0d1dae27cc6458bd9163230c471f85bf1c6138fe70a8b191862343476b89f319162f6471f85011c612c6658c8e151a1a3b5c4f98c8b19523c4c6348a0b15e238546868b191dae38f458a8bd917ba326c6e48c3713e6322c4d88ca913d637a45b78ce502ae38c45c98cc71da2054c6e68a6718f219345034f139d8e2c4c64f49f39c2a2f644f98e151a1a3c4a4f9cc310142042c71f4e15929627cc70a4f13957e2dec64d89af1dae38545a38cc712e632fa5eccabf1936331c58c894b168e25cc5ec8c3116f626bc65f4a099602282437d8ce697b32c645ec8f131dbe322c64a8679190628a46638a691772306c71f8b8b1e36285260dcb0114d219e46418a290826306c6ca8d451d821d7c3238d5715422a5264acb191e263b7c645894b1a1a2f6464a8ec5193626bc58c894b1a1a32547518abf198e25cc76c8b47197d3b166188a6f134e22dc6724ea39632252c6868c9b146a3a8c5e18b191e26) (ReplayFast.packedGroup 6 0x3a9e6e38d4b1a72390c7538c8b14321bb46198d1713762da464285c31e4231f45ea89971972344c2f681571bda03ec5048d6314ce31e25bacd351baa307c75f88fd16ea320c6178ebf11fa315c75f88fd1baa307c58b8d351d7e11ac5ba8c8310162f5c7368a65148e31943b489a498cb28a45328c65173a2c0258bc72b1915315e0528cb8985f363c5de881f1dc2322c6178eef15363b1a617cebf11fa375460f8ee11916170c65c4ee19d7e207c5de8b931cda0b0c5328a291dc230bc3238939001e286c66d8b3118ae3b3458b4d4994ca11ac5c98ecd1a912dd65ba8c8294333afc47e89731a8220ec4df8b3696eb2dd46638d351a9634e475f88fd12e6375460f8b47143234d46a58e4314562f0c6a98d511a7234ac664852f1baa3afc47e8ea71b1e2cec0528cb91d522ec45df8de316f2128c63e8c3718663c8c6874a1999161bb441d8e651866345c5bd89bb197d3aa62288a6504162e4c7548a19142e376c326831d188237dc76683cd1b122ac42fa8c9915c53aa62288a6504162e4c56f8ea91272066470987691d9a2a42753ca65041628ac5de8b8b1d4e0a9450d8a171c1d352e5c98d531d7e23f44a48dd5183e28d47638b3f1a822a347388c8b1b1e396c5ee8a65082628a46a58bbd1a8a384432389391aae2e947668a9496eb331c69a8b751a2e2dc46148f371972320c6198e4314563afc23588fd1baa307c645896b1a72333c1b78d5512c22ef45c58b5f14ce37340a9895f1cca2f7462c8a0d1c6a19345198c151c961d745fc8e2517ee172c7884e35953e38ca5afcb8b177a23f44b58b9316be2f0c63c8df71b9a36240a98e351cca2f7460a4b5f8c9a2a7c7194f119e2228045af4f379baa307c6148c8b1d7e170c47e4c299c863afc6ea8c291b1e289c5328ebf0416333c1b788fd1906029465c84511e6e286450b82871a262b4c6198cc719062f0c5c98dd5183e3afc63c8df71b9a36244d98cf70bea39ac5ff8bbf1d0632f2569c64d15a605747194f37990611446638a2714ca2f0c5c98f3718ce2b7c6e68de31c2634446964b01972624e47668b009a230cb44f04b719726375460f8ebf16e2082c53284131a223afc532820b172623f46418a29014a32e45278d571c8e2b1c58087691c6534466c78d4b03aa34425b8cdd5183e3afc47e8c8b1c763afc47e8a351d8e2ef454d4f019d7e23f451a8ec7177a2a6a5bacd3516ea34d46ea8c1f1d7e3c0469a8cc717ee333c1b78dd5183e3afc47e8b711cae28340058b7d150a322c4db8ec716822e1c52a4b7197ee2dec1b78d531aa234ac664852f1d7e23f45a389491baa307c6c78b3b16e2029465c89610e56322c53f8c431a3a37546c78ebf0f2624bc69c8c7d14c2104c0ab8bb11d52317a68ecaf30bfa150c6f18a0d17063a2468e8d7d166e271c25189ed03013c067808ec31a6a2ef46ea8c1f1d7e23f451a8ec71e522a6c6454ec39c863b0c6148c8a96eb2dd46ea8c1f1d7e23f47178b751726375460f8ebf041629942098b331a9607546884b339e4630ca717cc8b1c763afc47e8a351d8e2ef454d4d11990628a46a28d571c8d2dd66ea8c1f1d7e34e47218b751a223afc47e8dd51c5e2a1475f88fd16fa2ccc61f4e2f8e56363a688cc8b18523c8c6194b759c8634e46ea8c1f1d7e3c046148c8b150a23f44b58c83198e30cc2e18a2f1cde32e40a98c091b9a2dd47194c29936e331a761cebf16f623f45a3896b137632fa794ca651e523b0a780cb931baa307c75f88fd168e363c7918c3f18be1cac4b980a519163c0465c85f114ca373422884dd1852114479b8c7914320ad46884c299c86293c614800f143e38ba791cdd51b1e298462e8d38966726bc3e885c316663c7a542c39107fe2cda5becebf11fa333c1b78e57141a25cc5bd8b471baa307c7448ec7136e322c4dd8cbe936f320c75387691c6529fe6ea8d8f0f7a29fa69acd35136e354c6a88ebf1a6a2df45428d2b199223f46ea83c1116e32e46c78cc70b963afc47e8f231692378a791ca351d8e3afc47e8f231a1e333452a4f23946a3b1c75f88fd1e4626b44e049b79bb2345c6a98d511a5633242978ccb14c234f272bc7fb0222395a5d9c5511cf6278c4d04b338b9632e25becebf11fa375460f8b7d19722ccc5be8cb91aa6354475f88fd1a5633242978ccb1766320c5148d531aa23afc69a841316fa32e454288fd146a3b1c6958cc9198e0f044db8bd31bb2075459e8ec31e5a345c3ae89a9199a31bc6678d4d1e1e0dbc6e68bf11a26295432d8e9697670f0469e4b338b86322a5becd531aa2375475f8d3519062df45998d8f11fa34ac664852f199626dc45b8d3c966714d420981d5167a2ccc5934b7d9aa635446958cc91baa307c6458b7d1a6a28d47638dd5183e2ecc6454b7d96fa30fc4b88d0f15f233925becd531aa2375460f8c8b1a6a28d47638d2b199214bc5ae8af91bb12ece75f88fd1baa1cac54d8bb31b1d2a166638d531aa23afc47e8d2b199237545428d0f19ca2df46a98d511d7e23f469a8d2b19922a146878ce5078232e46418bcf1baa307c3f88a870eba05346378a5d15f12df645b8d8e950b34d451a8ec719062f3c75f88fd167e375460f8a85146a3b1c5e78dd5183e3afc47e8b7d1baa307c75f88fd014a170c6c78bd3191632b4157841314523b8a5beccb916fa10e475f8a351d8e)))) (q (q (ReplayFast.packedGroup 6 0x2bfc4bf810d1d953bee6e98c831c0a3bea6c7cdd714ae36446c7897b13de33824bfc97f130a39426b3cf05164137965378c83198e37f46db813f06b6379254ecbc7153a376a501ca03140a359a782ca3512fe25f47824c139296304c6eb49d193a233242978ccb194e375a51acd51146a332c29789fd199614bc4e68cc919822af41b749fd93fa0dbc66089d1199128d66538dd69827304c6534ebf9956322a53bca2d1ac2359c50e8b8b14ed38ee41185f51e392b863e484dd15c2339a67ac8dd18fe33d46474f1d9e3a2f1a5c8cecd1b71327e64f8b7596ea2e4471d8a6b1b9938ee5ba8e3b17723afc47e8a351baa307c60d8c8b15363b1c5c58b371516389c5e98bad16162fdc46c8cc7107628641fb8e1515e5304e6098cca94332dd471d8bb91d7e23f451a8dd5183e306c6458a9b1d8e28645158b8b166e1bb45ed8c2d1a1230245fc8b2e9c4f2dd471d8bb91d7e23f451a8dd5183e306c6458a9b1d8e28645158b8b15162e44713814d05ce31544a389cf171e305476e8bf906de28345a18b830f86258468d4a199baa307c60d8c8b146a317c70a8a1906de33046e54c1b96ea38ec5458ebf18363c6475f8e3b0cf22dd45348a8b17722e2c5138aaf1906331c72a89649837306c7214f199d7e38ec33c8b7514d22a2c5dc819918aa3c646118d531c862e2c6cf4d5396ea38ec5458c1b1d7d28d671d8b9116ea28d46e68d5303322aac62a8e9e9aa728d45c88dcd1d7e38ec5ba8a6915163b046414a35946a38541b74a35998e33046ea8c1f19163afc47e8a351aa6320a51ac5c31971354e71d8d531aa23afc09d8d2b198233242978dd5183e322c51a8e4317162dd45458bb9172223f45028c591dde2834667800b1b9a2c1c5358e531d7e23f45a18e3b02762dd45dc8eef14562e2c5458e4b182a2fe47198bc11e222eb2729c14d0c86394c5d68baf128e3a346ec8bf711da31f46048b8316da2bca788cbf71e2138ce5ba8b911b9a29ac71d8bb905ce31544a38e331b3528d675f88fd16ea38ec5dc8a3515363b1a71dcebf11fa38ec5c88dcd1e5e37546c78c871d8e2a346634f2f97a63cba760ca290bbe2592797cebf190e390c2098b75021629a46ea8d8f1e5e191c0cc8c5515562c8c5ac875f1d813cbe47e8f2f13860f646678cc31a492aae49c8b7511d2366c719ca891c653b065cf8aab1d81321e6ea8d8f183e321c75f88fd1baa1cac6c74c879916321c5c88b751b9a01e40a28e9a990f3afc47e80a5190e2cfc1ec8cb9198238541b74b3f944e2dd40508a691d7e259449c819918aa32bc5cf8c78990f2e446e64e9591d23a546734b6d96da1aa46434b9197220dbc6608ebf11fa375460f8b3f19163c6c2e18cb916222dd46418cc712c21cac5e98d8f17723bbc69e8a191b8e29046638dd5183e2cfc6458ebf11fa25ac78d8c8312c21cac6c78b8b02a6278c5158b11182a2fe44ee8d7a948305345e08a411502269269ecf1b1aa635446ea8c1f167e322c75f88fd19061cac6c78b8b16ea2ee45028b0714562e441b78cc10b8632e45888d2b199214bc6658a6f1a7a2e4c5318e531d9a3a4479280091e313c6e6ea8c1f167e322c75f88fd16ea3b1c3958d8f17722a6a588cdd5183e2cfc6458ebf11fa2dd4545872b1b1d2cfe5ba8b3f02162c4259fcb7514d22e441b78cc11d7e23f46ea8c83198e2cfc59b8ec7131a3c6c6a98d51167e3b1c59b8c8314523afc5ba8a6f134e331c5348dd51a562e441b78cc1199214bc66588fd0a6a254c49c800f0332384c5c78b3118aa28340058ba91a723a1c73d8bbb1782288c6908d8f116e035c55f89e9167233946698d0d166e356474780df18ed39ee21b85511cf62e146468cbb01be392c6c74f1b997202946c78bb90cf23c6c5a88f0d1716302478b8d7f1846344c6cf8e029a732b245204ba98332315449c8a2914d229bc3748c1517422ea46578ecd1891290669689e11bc52b265dd8ac9144634845204b3f990628a46638b7514d22e441b78cc114de3afc47e8dd512f62cfc69c84131836363c0528a8d197214d459384510c8e24e400781991c26368c61d8cef18aa2e1c6638c8311fa393c1318d2d1c660cb414889e116b6155c6f14b87941a002c74486b7038a346c5c38b831a5a2b246f14c4988ee0e5c6c64b919c4e2e425bacb7519822af41b74a738dd229ca738cb3f1ce12f065c58bc10b9631225c0cb811d752dd67138b751a520dbc69a8dd5183e3afc47e8a051406320c6638ea71b1e029465c846b1676371c4058cad1d7e23f46ea8ea71b1e029465c8c8316ea2cec6e3880b1a6a307c5158b2517863afc2358e6d14ca25dc6a48938964b1cac6454cad9c861cac6458cad14ca28a42098a4f164a191c49c800f1b4630ec6a48c751c9e2e745088a0d17fe009c71b8c9c967734d46a98d511d7e331c47e8dd51d4e363c0528cb908d62cec6418e2716ea34a46958cc90a5e307c6a58d391c86035c5e18a2b1d523afc39588fc9d53322c2288ea917422e8c5b28bb118860dbc5fb890d01be2bcc506871104c621f453a8cdd19bd310e62184a3186e31f46878c5d18653a9e6638c831c4e2dd4694836f1a6a2e4c6a98d511a5633242978dd5183e3afc47e881f1d4e34d475f8c831baa307c47e8ee1191632146ea8c1f1a6a320c7708c8b1d7e207c5de8eef1e02390a642c5c31971) (q (ReplayFast.packedGroup 6 0x2a74326831d188231d44cc8d9d079a003c5ad8ddd15bd280e51a8de314ee280c2ce853f1d35280e5dd8a6314de28d46958dc10a5e28c46558a0317fe2d746458949184e32e45b58d8e940728d450187c9036232e471d8dcc940728d46958dc10a5e2eec5318a311956280c6608a351a5633242978bbb14c628c46558c8314de33d46c78c6717b2322a501ccb91406322c6138d8f014a04347654b6b9a5637042978ccb194e2bfa5aeca3514c6320c5ec8a031b1e33d465c49498f92319a613ceb5184e3a7a57fc0a515fd3bee4a48efa9827330460949d1998227426e9c9491ba5327e64f8cc116b92dd65b58b7492a333044a84a5b993e330452d4e2d998238b268bccc11a2e327a72dc9491cb5385670a8a0c99c7338c4a48c9295a325245684dc199823322669ccd316e9344e70a8d129973330465c4ecb99c625247654c7d98fa327a582cb0516e938ee6608d2b199214bc6658b75198e1a4c58289b31899280e4a48ce30a06170c7654bd9946a3902633cb93190617c4514845118ce2f1c326831d188226645ec8ecd1b3a0f345ad8d8b1bbb1f846ee4e419292338c3958e4094ef33045ba8d2b199214bc6658cd29c83195c7654cc595822b1c6624b9180122e443214d8f998234ac664852f1c82363a67ac7c917262eec5378c7f0b9623743268a3319e633d43ae8a77144a2ac45018ab1154223745de8d8b02ba38ec6634a038c9a31fc0ae8c1c9c83332c6534de39bc639044fb8a0319822dd46f18e41190627dc5f08a351a5633242978dc114d228a40858ec100122c8c58185490ebe2e7c5dd8cc51996355c58289531ce537066f18e4113ee27c466088fd198e320c5ff8dc1078225844eb84211972330447e88b71776304c5e98b4114d62eec0048643126233746488daf1a7e28444cd8b1b191e2a245638b9b0e22287450f8d150a922b9a535cb0314d6388a6e0ccc11776331c64188fd1cce0f0465c8dc1198223f46098bbb17b22f245ec85cb087235046964dc1856a12bc6e08cc11826172c21c8d4114a937064cd8bcb183a0a445e98c8e940727c46608a031b82359466e8a351a5633242978e69195623f46638c8317fe28145378bbb19a20f044b089d7197222dc5a0899b17562c1c6188a69145217d475c4c3197a630c457c4cd199822eec5018c551aca37f451a8d2b199214bc7348cab198e320c47e8a6f15f229a45148ec11d3e33446db8bdd1a5a39c45954ec19982320c5348c6f12a63b0465c83ad1b9925966608b751a56332429789649823264456389f518212d0670a8bf70b9614245a08b0c9793362c508864b13362c6c5e484ed1b1928465ec8d8b052233745e98c8e9a8322dc5868d911a82322a6f5cbcd1bd527de4f8859d0a7e3a6a720ccc116ea28d46958cc90a5e390470a8cc11bc62ffc5378c83198e27dc5c98a63176e28443268a331882259c1e68c09139e26cc4f18d7f1a2626645278cb90d26276c4d14e4199962c12527c46b01f612045ad4999998e320c2fa89989bc733045ba8a351a5633242978de3149e39046658b04949f33045ba8a351a56332429789651982378c51a8d2b199214bc5278de3135a331c4c68c09139e278c4ed8ae8931b33046638c83146a34ac664852f131a332c6534a4f99562be2720ccc1190623f451a8d2b199214bc1e08cb91c82330447e8cc7135a0f0465c8535190629a40858a4f1272066462a8d671812273c5768ac913e1359e5ba8be1164615245b54e419aca31bc4a9823d1996329c45b8e4092cb332c582498d99822dd44c688fd17c228d46958cc90a5e375c1e0896519722dac2a48d670a9226b44f88e1512622cc464888fd140a0d4c6448e671d7638dc45b8bd316ae28345838ca30a1236445ef8eb6991324c4648864300122f646448db89acf377c2808dd711fa2f845028d671c513226384805719112d065a08a0c92cb2ee461c4de394de320c6f18a2914d225945c98bb7134e082c0858d65146637f475c8a9d1b6e253a6f1cb75198223f46638a351a56332429789f71bc630244e78ccb163e329c5828c8b136627047244de3998228d46958cc90a5e332c6f18b751c2a2c146538bb711fa331c4b989b319ee344c5848a6314a200243218a331dfe37845288009188e28cc321868f176e298c5c98cc7190629bc5518aa51d9a04fc5e98bef143e376a6f0cde113e12c265018e7518aa054c7498bdd1cca2a6c584494f954236e24b2cb75198228d46958cc90a5e332c669496780123594528cbb714c629426f1cbb714c629bc6f18b93198e320c6e68aad036228443268c411bee3624151896696c72e4c6638c831562244c5b18a111c33266432649f799822dd451a8d2b199214bc6658cd293e327c44fb8e18982f2edc60b494999822522671cce31983330470ace1506dd384e5e18a690142384c4b24c399ace2caa5acc6af16b12cae5958c39129d3a2e62e89571d152a361ff8391151d260e6eb8d511306374c6c7896f107626fc3958a8c92fb29bc5148cd11d720022756ca290bbe36a47564a319cc2190c5814d879ba228945188d8692af220c5474d0b89ee25a2546ca8d1a152c4e5898c9e929325242978957199125264c18ccb194d260e4c1894912fa3942671c95519c52bb64f1855113412a365468e50961f2bb45874aa995522bb402f8cd714852bfe6eb8d5111fa) (ReplayFast.packedGroup 6 0x2e4c5378f251ade30245318c17004e161c77f8c41079a37345278d909adf35bc6e68d7f1a26120460e8ee9153e17d470c4d779aee32e24b3cbb714c62e4c51a8d2b1b8214bc6658ca711fa304c5378b89180e259c5198c6d1b6a3bfc6418e5b14c6399c6f14e5b9972029472d85c311f9396e72d8a9d1c12055c50d8a171bfa2a0c5518aa1181a3a6475c4dfd997237f46418a6f11fa2e246038db915622a4c6db8a2906b628fc73a8d190a02341c31d8df51ae2190c49883150ebe37945a68b3118c22e3461a4a31962629dc6878cc71462312464e89b117b229bc5db8a630be226940ae8a9d0c9a398456f4bd999722f646e6814500f23a6a4d8ca31191626c46e6814500f23a6a624ca351a5637042978ccb194e28c45378bb714c6312449c814d0c9a366c5078cb915fe363c11e87531442320c4cf8a291729366e51a8c8b1b36009c51a8d2b1b8214bc6658ca71462298c6458afb19062ac44d88e951342371c4c1883b137e31fc547864d0cfa3a245874d9b978e32e2507c027141d31265418c091892366c6e689b314aa276c7314b0f961e38524d8c9b11812278c0a989db134528c651a8a3119722f1c6458c6f16d6363a637cbb714c63a7c11e8753001224c462a8c6f166228825e3c5030b863b2a5eccb89189b26cc34988a3189928c65db8a6314622f642f88dcd09ba2f1c62082a31a86320a5ecca31146a322c6e684dd17b226546c74a31946a34ac6e0852f1996329c5318bb7146229bc5408c9d1c8239944d28c9c9c832edc5318a351c8225a46c78bdd11ba3a4c0048a33153a2692732c15d15bd25a64d98a3519162bec0a989691cca13dc5478a9b1d952a065378bb714c62e4c5c48c07004e320c5588587150225f42288df1145217c47428f1d1d7236a43ba8311181634ca540cc830b0e2ac40138a831502298c5db8a3114de2e4c51a8e411b1e237463f864d063a28cc6208df7156628946ce8da118b61d7400483cd1b1236346c28d471bce09e409f8a2d15b62b645ad88ed184a2faa720ca351c82322a4d0ca8113493a162c3802708a217c47424d77981235dc4f189b30d26228c4d04d6f828a01e46b74e99827e300a76cc12312b935de6e6814500f23a6a6f1cbb71e4a259a5c4ca3516ba28d46958dc11712378c5898d0f136a35dc6638a351a5637045c48de31626343c76c89b5133a25cc65f4d779d96059c4b189df13b635da6b2cc6d1ac92e2651a8d2b1b82378c76c8b891d3229dc66389bb13e234ac6e0852f1996329c5898d0f16ba2efc5328c09135e3a2c6c7875316a631d471c807f1822388a4ddccc7146a34ac6e08de31d322c4c6878b891812322c6958dc10a5e332c6538b5d13762a346f78b651cde342c547896d034a320a5a9c9af17ba37bc7378b53151e25d465f4c75946631d4679875d001e288274cccc71bc6345c47e8973168e28d46958dc11db214bc6658b05135e32fa608c9e317fe1f244d0869319712e2651a8b8914ee304466389f1166a3a624abc7bd12ad28865108e1d1ac13a6674c88431226307274cce991d5a329c51a8d2b1b8214bc6654ead94ca2e4c51a8d2b1b82378c5898d0f1db214bc7568bbf146a327c6c787531d6a19345198e610eba192c7798e7d19553ab66e48ead135e3afc69f8ac1158e280c6078c6913ce39bc5474c6998d2336269fcc83145234ac6e0852f1b9231f44d78bbf14ca2e4c69f864d063a28cc63a8df71cc234c43258bcb1b161c242418bfb16362e9c5cd8bcd17ee25246b48c191c2a32e45f288611bd22d4c58c89df00de26aa69fcbbf14ca2f4c5e34ead98fa339c6418d43155a1fbc7568d3f174e2f145da8e9a9d3328d45ae4cab9392295273ec2af0ace39f264fcc5d12ad304660889f096d3329c51a8b691762327a75fc0eb0ee237b2608cb89146a29dc75f8c10991728d46958dc10a5e322c65589f91d31304651a8b5c9d7f2efc51a8d2b1b82378c5898d0f0a5e331c75f87c91972361c6658ca69d7f2efc51a8d2b1b822c4c687852f1d7e30446658ca71ba6327c6c38d0b1972054c5338c831a4e13fc7578dcc94cf388c5338c831d5e0a8c27f8c411b16120c4bc4ebf946a34ac6e08bbf0a5e332c5b44afb946a34ac6e0852f12e625bc57d8ebe96d328d46958dc11626343c6538dd31b0e32e46418d0b02a6339c5338eaf0546310463f8bd91b1d342e4b789af145e2a3c54d83911a163b2a6c3cdd30452140c4b78a2f1d962a6c5474bcb9cc22f2c5588bb51b0e2f146c64c9f9a5637045898d0f0a5e374c63e8c9f16d22a3a501c77114052e266f18cc7146a34ac6e0852f171223f44b98b47146a34ac6e08ed914b626bc65f4b8999962c126c8cd7f1a2528fe0528d91147d280e0d78c0e9bc7378c4f84df1945237c26f1cde30b3a14fc74d4de3946a378c5018b89146a280c5958a351bc6280c5f087f3116e3b2a5f0cd8f0b9628d45ae8be117fe34ac6e0852f177632ac57c4b2b965632e25c4ca691bba2cac6c78b8919712eee5dd8a591cc21404003814d0c86266c6ef8bd314a62baa5f0cbbb146a37746c78be11a5637042978b75184e32ac57c4c279cc214042a486431bbd2d766958dc10a5e332c5824b2b878210cc7654f059e0a2caa5c4cbbb1d3e08f416885cb001224c45988b889bbb1fcc45b8eca9407280c4f84adf990628a45c985f108a2))) (q (ReplayFast.packedGroup 6 0x26bc65f498b931628d26c9cd931b1d28d651a8d2b1b8226245474d879a2e28d46958d871b8226224a8ca3712a22b442978e691aa129ce4e48b8b14e52dee5bd8d179392345c72f8dd11c5a24e46638b210b7e2e2c6418a2b156e369c5348bd31e29369e6d389d11aa1369e51c8a371a2e2c546d38e011d960aa46d34ecb83b23b2a5aecb5d1a9e3542590c9c91a2e374449c8e2d1b4e320c5908d9314ae02845348c7094af369c52b8b2119c6364a6a7cd4f1bad2c8652b8d171b4e3b2c3f98d8e98e32f4c4288c711971338e35987f319c5295e4c58d171b4e252c6e0852f1cd222dc52b4d179b4e345c47e8b211392320c71185bf18b238545dc813b1dde331c47e8a551392320c5158cc70b962f04750875d05ce14e416a8cdd165a2ffc4f98e371ccd295652a8b491c6e2ffc2108dcd13ee3b6252aca551d0e27c2590c3c11971388e47e8e231392320c5158cc711fa2c840508a6908a2254c29a8e130c8e24e40cc8ba919b62e3c62a8e15195e27246638c83173e2e8473f4caf995e002c74d8cd31a71388e1e08cb8995f27240508caf12a53a6e74d8e22995f30ac6574cd39d0e27da590c94b1b8214bc73488b71641369e4e48a371472369c47e894b1b8214bc6698d611a2e331c5318bb7156232e45e18769172623f40528d0115121a4c4f189b313e2228c6274b939c4627245c98c790c9a3aaa5e1cbc3156232e45db8a63198e3af45b18c1c9ac3332c5824cd391fa252c6e0852f1996334a6d3cdd11b4e35846d8864d12b638b45db8a631906267c5ca8bd3153938b64e48e2d19d1256e4ad8a771bae3542544ca89176e298c4218eff063a28cc0048ace9a0327244a58dc10a5e39a405085bf0b863402558c9c917862edc5318b93190628ac6638ab1153e19346fb89991b12208c7744ab1978627245588bb714c62e4c6418a2b198e23f44d28b91193a0cb466289e114de3a545ac8dc6998b298c66289f11b161f243268efe9d7b26944f88ebd1cce327460b8c4d1c452e564e48bc31456298c5ca8e59154235b2558c9c91786320c5158b9314c62ac40138eff0c9a37dc6c44cc597862e4c6628ecd0f921934722498b9316272251bca3713912f0e5e189c8947328e44e4ca3516ba27245bb89b5146a2d2c765816712c6331c65387d113be276c5bf4ca7946a34ac6e0852f1996329c64589c916ee26d45bd899d151e25d465f4b4b93922ddc4da8b7b133a331c4b98cbe99172ddc4e488fd198e2dec4ce89b512e632fa5bbc9c9146a2ddc7658c8b146a2ddc7658b4b14da34ac6e08b131a1e3c145c44c8b886632e25bbc9c916ee28d46958dc1169629b45898d0f171227246458c0915f6314474f4b77878232e25c4ca35171227245bb8b1d169629b451a8d2b1b822c4c6878cc7191630245c489c9180e2d2465b8e2313720f045d988b7197229546fd8d8e963b3b2c65b8b1d1372388a536cd17169629b447e8b4b191630244e48b89180e28d46638b49182639244d683c1196e388c65c8ddd176629546fd89c11619392651a8d2b1b8214bc6658b049697345c5a588fd139239246458af917ce317c4e488fd18122bec091895d182630e2724c3c119712be647e89c9146a34ac6e0852f1c46332c4dc8ca715f227047244c8b939228d46958dc1191634ec6458a6d15d134ee5898d0f1a763b2c52f8a351a763b2c7828ce694bf10cc65c4f05939228d43f98e9b15f631446c74d3b939234ec7828ce69a770f0465c4e9f916e363a782c9c9146a3a6c57d8c1318a23c146c74c5187b229a46288e9f14be34ea673ca3516ba331c59a8ce6996f27245c480911c4529b647e89c914da0f0465c8d170a6a2bec74d8c83196e350c0858d6495d328d46958dc10a5e2ba46638b3519cd2ba66658b0499cf27245c489ad19ce02444f189db15d1322e6458a3517ce2592645ce5d19152d2e6458e5d939228d40ec82a91d952f9e5f388fc95f71a7c3bc8c1c97cf28d46958dc10a5e27244d68ccb194e27047248af8939327245f38a351a5637042978ccb19a52f9e5f38a3516b92f9e6418be714ca2bec6638e5d18122e245a58021181e038457b8ce7081632ac5568a351a5637042978ccb194e31f46418be714ca2bec6638e5d18122e245a58021181e038457b8ce7081632ac5568a3517622f5c6c7895718ba2a3c7448e15155230742418eaa98fb31f46e48c9f1b1e2ef45eb4aa985fa2aa25ebca6517ae1d4c77d8a9d178d39765328b89135e2dcc51a8d2b1b8214bc72e89931bde31f45ee8ccb1762329c7458a8f1b1e36043a98c751c722a745ff89d913b630745748e0a978f0bf460e4afb935e2dec47e8b47198e25cc65f4be7946a2f9c65c8afb178e322a57dc9af16f623f45a38cc715f632fa556c743155a193462082a313fe290c6018a971b152f9e5c48b4b17ce28d46958dc10a5e39e44d78b7b11fa2d1c6638973197d39e66458e79181203840108af719ce13746638ccb16d139e65c48a351a5637042978e791996329a4e4c9c9146129be6418ebd1972298c5378b9311fa2e047438bff1c2a3bfc131864d188237dc15189d318963ba24e9c9d31c46362c71f81231546314a74ace9519552bde57b8990946328c451a8b5c9d37051403c8e9a946328d46958dc11462345c6638b89146a34ac6e0852f1996334c4b38d771cce320c6048bb714c6) (q (ReplayFast.packedGroup 3 0x28e46418a73195526764ce898a9b2726746c94a73946e29ca68bcd1716de26d44c949c99392271468b4c5d98ba345a51cc6531a2d28de4ce8a37147236c24cec99d16f626d447e8cc712e632fa4dac9c9136a345a5b7c9c916de345a4cec99d1393345c4e4894b1ba224e45ae895b1cbe320c5158cc7131631746c98b8b177a299415287531e2a2ada5dec9c9146e28e468b894b1b62320c5ae898b18ba364c539895b177a1f444c389af1cbe192c58a8cc712a2361c4b783ff1d6204045178cb91bda3c9c78f8b5716aa2dcc0a98d5b034a2b846048deb1dad252e5bd8d1711fa252c6e0852f198e25cc5a38ccb160a) (ReplayFast.packedGroup 0 0xb5d133a345c62e89c91b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40040040000000000000840000000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40040040000000000000840000000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact eq.mpr (j7.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [9,34,58,102,107,162,174,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b51,b53,b81,b87,b93]) rfl
