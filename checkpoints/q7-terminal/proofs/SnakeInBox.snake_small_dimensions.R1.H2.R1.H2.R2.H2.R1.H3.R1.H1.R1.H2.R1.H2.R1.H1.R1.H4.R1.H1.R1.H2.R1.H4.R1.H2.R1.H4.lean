import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (.fork (leaf 101716973625397) (leaf 39729766433)) (.fork (leaf 4243765) (leaf 466329117457))) (.fork (.fork (leaf 4407807) (leaf 747768376060085868192602603558)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136902151184565)) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 42548682827) (leaf 713101823203087120943374598160)) (.fork (leaf 130306960629837) (leaf 68727329300533))))) :=
  ⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 4210995) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))) (.fork (.fork (leaf 4391253) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 125908377247941))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 114912724033677) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 689)) (.fork (leaf 70926621122665) (leaf 475457037097))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588029) (.fork (leaf 96211495673895) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 138005018599635)) (.fork (leaf 68725987057693) (leaf 38118957065))) (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 123709085524113)) (.fork (leaf 137997098901563) (leaf 836910939368709852820780105746)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4440491)) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 57731273482311) (leaf 130307766132963))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 67627146567755)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 4506029) (leaf 96211495673899))) (.fork (.fork (leaf 69827243663423) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 42817151055))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 107213323526147) (leaf 4292893)))) (.fork (.fork (.fork (leaf 4243787) (leaf 102815008776219)) (.fork (leaf 28039358603267) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 97318390046765) (leaf 4374829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 4325659)) (.fork (leaf 4309357) (leaf 56367819))))) :=
  ⟨⟨⟨(endC h 19 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 476933612333) (leaf 140204578889951))) (.fork (.fork (leaf 70927023808577) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 67624059232283)))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 123708011454609))) (.fork (.fork (leaf 52228882915343) (leaf 4440523)) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (.fork (leaf 137996964618299) (leaf 4342099)) (.fork (leaf 58384741) (leaf 841863304062557166928214507540)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 1153833264669805403740172337234) (leaf 4292987))) (.fork (.fork (leaf 4571585) (leaf 4391269)) (.fork (leaf 49796268086) (leaf 4506083))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 44964896879)) (.fork (leaf 846815668756404478286534066198) (leaf 4440533))) (.fork (.fork (leaf 66527500754985) (leaf 118208171532423)) (.fork (leaf 55614063) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 130307497500845) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 623) (leaf 53330676293661))) (.fork (.fork (leaf 121510062301325) (leaf 105014032031895)) (.fork (leaf 1064685864255900868649226977326) (leaf 851768033450251791294590943256))))) :=
  ⟨⟨⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 123709622509781) (leaf 4227457))) (.fork (.fork (leaf 4210971) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 575) (leaf 34636696870935))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 70926889607261) (leaf 117111747322053))) (.fork (.fork (leaf 50601672770) (leaf 4972718)) (.fork (leaf 65424633258023) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (.fork (leaf 85218258542619) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4489725)) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 53823291506)) (.fork (leaf 641) (leaf 123709890896077))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 57613155) (leaf 22541129293829))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 53332555767837) (leaf 4432411))) (.fork (.fork (leaf 4374813) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 58384693) (leaf 4588027)) (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 56630687948871)) (.fork (leaf 631) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)))) (.fork (.fork (.fork (leaf 4227417) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 18143888236565))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 105015642808479))))) :=
  ⟨⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387)))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766)) (.fork (leaf 70927023611969) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 56628540153895))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 4538827) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4555201))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 57729259741193))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 35738356211759) (leaf 141302345244833))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (leaf 100615985488007))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 4243763) (leaf 123709622493385)) (.fork (leaf 69826572574767) (leaf 132507057627309))))) :=
  ⟨⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56531679) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 55401045) (leaf 615)) (.fork (leaf 114912724033613) (leaf 4309361))) (.fork (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438)) (.fork (leaf 141304358772929) (leaf 35737416605737))))) :=
  ⟨⟨⟨(monoC true 21 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 58186665)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325759)) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4587977)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 95111849811981)) (.fork (leaf 4440531) (leaf 70926889607285)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025179351) (.fork (leaf 70926620958785) (leaf 67627146567723))) (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673))) (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 4325661) (leaf 136904835801289)))) (.fork (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 4276521))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 121510330736837) (leaf 51944013910)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 141304224555201))) (.fork (.fork (leaf 123709622509769) (leaf 4342043)) (.fork (leaf 16228362279233740827) (leaf 138004616012003))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 4210959))) (.fork (.fork (leaf 53332287299617) (leaf 653)) (.fork (leaf 67624193450011) (leaf 111610833232003))))) :=
  ⟨⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171)))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4391251)) (.fork (leaf 4456953) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4325755) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 599) (leaf 123709890928845))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (leaf 4210991))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 67627280851043))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 53331750412365)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 34637770743823) (leaf 4473301)) (.fork (leaf 69827243728959) (leaf 57731273269289))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 4358451)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 4227357)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))))) :=
  ⟨⟨⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4211047) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 41877512257)) (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 121510062301261) (leaf 4391281)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)) (.fork (leaf 119311441764553) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 106115691372703) (leaf 5218911))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 70927023808625))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 69826975162423) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 99513654550581) (leaf 132507191861423)) (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 58384727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 452771472107)) (.fork (leaf 14844413698051) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 4473223)) (.fork (leaf 53002939) (leaf 121510062301381))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 1064700371882245078263190896686) (leaf 141304358969537))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 460288582399) (leaf 681)) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 57731139051561))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 53746059))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 138005152948451)) (.fork (leaf 68725987057741) (leaf 99513654485043))) (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 66528306044981))) (.fork (.fork (leaf 4243789) (leaf 141303956119745)) (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)))) (.fork (.fork (.fork (leaf 80823165411331) (leaf 18143888236557)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54483429) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 44025258081)) (.fork (leaf 35738221977645) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 466194883345) (leaf 4456897))))) :=
  ⟨⟨⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 7 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 58384765)))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012)) (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 4276531) (leaf 136904298930389))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 4456929))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 41743278143) (leaf 53188935))) (.fork (.fork (leaf 53328528777233) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596502112) (leaf 901291679798411096616602468428)) (.fork (leaf 16512123694669062235) (leaf 4456937))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 113810124955783)))) (.fork (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 4538829) (leaf 827006209981051255601953849358)) (.fork (leaf 139104933028021) (leaf 472235418401)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 112705109844037) (leaf 59930430972003)) (.fork (leaf 47782756376) (leaf 133606166782051))))) :=
  ⟨⟨⟨⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 4211027) (leaf 58384719)) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 4473299)) (.fork (leaf 70926889607277) (leaf 124808731320451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 4407687) (leaf 53328528793617))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 70926084087873) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 96216999387271) (leaf 4571565))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 4374817)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 123708011454623) (leaf 132504104607917)) (.fork (leaf 4342045) (leaf 16476112489837125755))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56695539) (leaf 4292929)) (.fork (leaf 127008962797667) (leaf 4309289))) (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 67627683438643) (leaf 53332555735117))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 136904298930391) (leaf 4391297))))) :=
  ⟨⟨⟨⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374811) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 140200686117023) (leaf 124801482776643)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (.fork (leaf 70927023743041) (leaf 85214097530899)) (.fork (leaf 119311441666247) (leaf 132506789388489))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55974555) (leaf 67623924949019)) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 4374837)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112)) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889)) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 66524279136309) (leaf 438945358537)) (.fork (leaf 4489713) (leaf 67626072694811))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 4243741) (leaf 127008827564131))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 4227369) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 67627817787491))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 141304224686305)) (.fork (leaf 62126769446957) (leaf 461630923525))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 70927023808609) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 141303956119769) (leaf 4563499))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183602251) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 4505991))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 112707257475149)) (.fork (leaf 88521357615247) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 4473303) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4211031))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 54429248413699) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 99509896421429)) (.fork (leaf 18144022454287) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 135805726941411)) (.fork (leaf 633) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 70926889590881) (leaf 85218258296859))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 657)) (.fork (leaf 33538661785629) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 55531042086981) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 95115071037483)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (.fork (leaf 101716973625397) (leaf 39729766433)) (.fork (leaf 4243765) (leaf 466329117457))) (.fork (.fork (leaf 4407807) (leaf 747768376060085868192602603558)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136902151184565)) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 42548682827) (leaf 713101823203087120943374598160)) (.fork (leaf 130306960629837) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 4210995) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))) (.fork (.fork (leaf 4391253) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 125908377247941))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 114912724033677) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 689)) (.fork (leaf 70926621122665) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588029) (.fork (leaf 96211495673895) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 138005018599635)) (.fork (leaf 68725987057693) (leaf 38118957065))) (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 123709085524113)) (.fork (leaf 137997098901563) (leaf 836910939368709852820780105746)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4440491)) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 57731273482311) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 67627146567755)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 4506029) (leaf 96211495673899))) (.fork (.fork (leaf 69827243663423) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 42817151055))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 107213323526147) (leaf 4292893)))) (.fork (.fork (.fork (leaf 4243787) (leaf 102815008776219)) (.fork (leaf 28039358603267) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 132505178579145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 97318390046765) (leaf 4374829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 4325659)) (.fork (leaf 4309357) (leaf 56367819))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 476933612333) (leaf 140204578889951))) (.fork (.fork (leaf 70927023808577) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 67624059232283)))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 123708011454609))) (.fork (.fork (leaf 52228882915343) (leaf 4440523)) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)))))) (.fork (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (.fork (leaf 137996964618299) (leaf 4342099)) (.fork (leaf 58384741) (leaf 841863304062557166928214507540)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 1153833264669805403740172337234) (leaf 4292987))) (.fork (.fork (leaf 4571585) (leaf 4391269)) (.fork (leaf 49796268086) (leaf 4506083))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 44964896879)) (.fork (leaf 846815668756404478286534066198) (leaf 4440533))) (.fork (.fork (leaf 66527500754985) (leaf 118208171532423)) (.fork (leaf 55614063) (leaf 1084509830362486425114991837238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 130307497500845) (leaf 56548065)) (.fork (leaf 792339658304644129070137147440) (leaf 4489697))))) (.fork (.fork (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 623) (leaf 53330676293661))) (.fork (.fork (leaf 121510062301325) (leaf 105014032031895)) (.fork (leaf 1064685864255900868649226977326) (leaf 851768033450251791294590943256)))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 123709622509781) (leaf 4227457))) (.fork (.fork (leaf 4210971) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 575) (leaf 34636696870935))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 70926889607261) (leaf 117111747322053))) (.fork (.fork (leaf 50601672770) (leaf 4972718)) (.fork (leaf 65424633258023) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 35737416622125))) (.fork (.fork (leaf 85218258542619) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4489725)) (.fork (leaf 4211071) (leaf 127007083520135)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 53823291506)) (.fork (leaf 641) (leaf 123709890896077))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 57613155) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 53332555767837) (leaf 4432411))) (.fork (.fork (leaf 4374813) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 58384693) (leaf 4588027)) (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015))))) (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 56630687948871)) (.fork (leaf 631) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)))) (.fork (.fork (.fork (leaf 4227417) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 18143888236565))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 105015642808479))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387)))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766)) (.fork (leaf 70927023611969) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 56628540153895))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 4538827) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 57729259741193))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 35738356211759) (leaf 141302345244833))))) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 52883652708) (leaf 100615985488007))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 4243763) (leaf 123709622493385)) (.fork (leaf 69826572574767) (leaf 132507057627309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56531679) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 55401045) (leaf 615)) (.fork (leaf 114912724033613) (leaf 4309361))) (.fork (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438)) (.fork (leaf 141304358772929) (leaf 35737416605737))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 58186665)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325759)) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 29140078370853) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4587977)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 95111849811981)) (.fork (leaf 4440531) (leaf 70926889607285)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 55253571)) (.fork (leaf 40669405231) (leaf 139103322218701))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025179351) (.fork (leaf 70926620958785) (leaf 67627146567723))) (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573))) (.fork (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673))) (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 4325661) (leaf 136904835801289)))) (.fork (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4588001)) (.fork (leaf 448073278175) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 121510330736837) (leaf 51944013910)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 141304224555201))) (.fork (.fork (leaf 123709622509769) (leaf 4342043)) (.fork (leaf 16228362279233740827) (leaf 138004616012003))))) (.fork (.fork (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 4210959))) (.fork (.fork (leaf 53332287299617) (leaf 653)) (.fork (leaf 67624193450011) (leaf 111610833232003)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171)))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4391251)) (.fork (leaf 4456953) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4325755) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 599) (leaf 123709890928845))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 67627280851043))) (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 53331750412365)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 34637770743823) (leaf 4473301)) (.fork (leaf 69827243728959) (leaf 57731273269289))))) (.fork (.fork (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 4358451)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 4227357)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4211047) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 41877512257)) (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207))))) (.fork (.fork (.fork (.fork (leaf 121510062301261) (leaf 4391281)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)) (.fork (leaf 119311441764553) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 106115691372703) (leaf 5218911))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 69826975162423) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 99513654550581) (leaf 132507191861423)) (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 1247920940039705221737177612408) (leaf 58384727))))) (.fork (.fork (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 452771472107)) (.fork (leaf 14844413698051) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 4473223)) (.fork (leaf 53002939) (leaf 121510062301381))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 1064700371882245078263190896686) (leaf 141304358969537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 460288582399) (leaf 681)) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 57731139051561))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 53746059))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 138005152948451)) (.fork (leaf 68725987057741) (leaf 99513654485043))) (.fork (.fork (leaf 4473289) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 42414448713) (leaf 66528306044981))) (.fork (.fork (leaf 4243789) (leaf 141303956119745)) (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)))) (.fork (.fork (.fork (leaf 80823165411331) (leaf 18143888236557)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (leaf 54483429) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 70926889590897)) (.fork (leaf 85216110813211) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 44025258081)) (.fork (leaf 35738221977645) (leaf 57826173))) (.fork (.fork (leaf 134702322573365) (leaf 134702322065461)) (.fork (leaf 466194883345) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 58384765)))) (.fork (.fork (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012)) (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 4276531) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 4456929))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 41743278143) (leaf 53188935))) (.fork (.fork (leaf 53328528777233) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (.fork (leaf 950815326183454880137596502112) (leaf 901291679798411096616602468428)) (.fork (leaf 16512123694669062235) (leaf 4456937))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 113810124955783)))) (.fork (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 4538829) (leaf 827006209981051255601953849358)) (.fork (leaf 139104933028021) (leaf 472235418401)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 112705109844037) (leaf 59930430972003)) (.fork (leaf 47782756376) (leaf 133606166782051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (.fork (leaf 4211027) (leaf 58384719)) (.fork (leaf 4506027) (leaf 4243797)))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 4473299)) (.fork (leaf 70926889607277) (leaf 124808731320451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 4407687) (leaf 53328528793617))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 70926084087873) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 96216999387271) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 4374817)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 123708011454623) (leaf 132504104607917)) (.fork (leaf 4342045) (leaf 16476112489837125755))))) (.fork (.fork (.fork (.fork (leaf 56695539) (leaf 4292929)) (.fork (leaf 127008962797667) (leaf 4309289))) (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 67627683438643) (leaf 53332555735117))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 136904298930391) (leaf 4391297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374811) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (.fork (leaf 140200686117023) (leaf 124801482776643)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (.fork (leaf 70927023743041) (leaf 85214097530899)) (.fork (leaf 119311441666247) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (leaf 55974555) (leaf 67623924949019)) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 4374837)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112)) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889)) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 66524279136309) (leaf 438945358537)) (.fork (leaf 4489713) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 4243741) (leaf 127008827564131))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 4227369) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 4555237) (leaf 454113813233))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 141304224686305)) (.fork (leaf 62126769446957) (leaf 461630923525))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 70927023808609) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 141303956119769) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 112706183602251) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 4505991))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 112707257475149)) (.fork (leaf 88521357615247) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 4473303) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 54429248413699) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 99509896421429)) (.fork (leaf 18144022454287) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (leaf 54843921) (leaf 737863646672391243276268879882)) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 135805726941411)) (.fork (leaf 633) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 70926889590881) (leaf 85218258296859))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 657)) (.fork (leaf 33538661785629) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 55531042086981) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 95115071037483)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451737702101558333454,984185451792022408108281874,212692057483930019773614647058216423446,3961659608259595000986059673643,127596536630518583346,116292382422731106390067,8451416384296620163979120694,8451416384296690532723298360,559878120757257931113495510918467672,212692057335377215059296949878408515675,8212023098997335974059544686,3347527697054273456135469600880,36775956593,38386765938,38923702387,40534511732,43219193973,44830003318,45366939767,49125494904,51273240697,51810177146,53420986491,53957922940,54494859389,55568732286,56105668735,56642605184,57179541633,57716478082,58253414531,59327287428,60401160325,62548906118,64159715463,64696651912,66307461257,66844397706,68992143499,170744811660,7906480082940103114029633677,7933077041267435314578821262,1901354979472,1907260625041,8451390126077147916300030117,127989809984170758311,15624128417435841,15575371702440130,1038482444534174224814277,303476245283290184458277138,120540664088,122688147738,146312696091,170726461724,150605435165,148996395294,146312433952,149531693345,36347989616469660874584916725633317,129132171559,121467608145554379054,121503834853592469808,244597424051107799771622916636940865842,252573684006177816238196290913606439219,8153984033592630577723019574,567244319581955947308330195986780496,265865153430275555696232120871325012305,148461097298,146850484563,1840079802709,959924146214113622600290647,3644632100508856551023087980894,15324652449206629,1797660381544,15320253865824617,1031704150026294503215472,145237709172,1798198038902,311057201673539447808240220712296157565,148997968254,126769088193474859392,133427401090,1846523040131,1852427899269,121503641340619854214,1834710438279,3387146614605033934805225116048,15223485031092625,1786386157970,337644682622688423273093138116352283028,121467801659600867733,15474204284391830,15421421283807639,123125328636371276189,15131114779873697,69235813989854400959545846600099,126764729727234609572,4721985020816235739213540194724495856042,147386503595,88066000847858773580431274631656733483131696583084,3268289863133344097525284802989,730416145139295392617681729139864373028979547398476206,70581075010332554258768285503922,1051739546661867618931126,567179788214572678761046820105851326,147386044863,3693336544184603073,4615343940339763719919879950786,133428318663,15025548778312136,199394179373058743697148950166381138391,147386438104,69927305056287634861903425376730,311059716959742275538589418610991174108,122296565148254540254,127161046494980149728,1051739115552189626388961,8615850366254026133736362466,8398524109233535368553402851,8345329897430965788102201828,126372767029025149413,8371927150906203168004215270,8068479389395420396321346023,8148270264377416997968908776,27585295333006009325259093646643689,305740289611161949215212099532488085995,38682441475266792854423040603865357403099637,4692738435204877347167925724912043528699,70581075013589107424197529375231]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 142670353697048475914002611153904685376236092058714983598955620506659316296203153182824799945131428138985352681870106851109807033952021001860474221045186878539839203109936735297127322065563484597861753048796978624243602715832149836821614550006347919569034763572452601139343870713182755614498342889195704090221643195763598205591951069862090721296921090973989400766069070652591071920846061263635792595527532794156142653554981813455168902867735771651235600137014049895349003203372772994773627345339234533351859484481919345504992699870875138012033860948788169038034074164167379449170472568140432729829518653601088630937938885681975065133997223820741049601205019301846696439455871183836846308765810558337720603516639108286962424886215015974232642195170014906721263409437933792717079713602653214271512274308962705512757108954856699908137841367703995464757028152352392297539497010798724692263628576439362268658764940447965995391581653007483090773036641601934778385825681572235639093041263530339913045443048643010594057724261121567672576616882601409159069184668328834954831842759417031424249787715262887445751251848596629857645903430722179098738445153394166877887669388011620228437389524985638582349728621789487088899765885721023903190101338279408349261729882792973422961601740627194556230592228643264154824808603003995829354271325711306352293978404573372903801920819137515979732983853380310467967637306265602559075763363193309869218863498189664302840873033150577599884198326387156343942473114762324092230934482747744097337624563191078725467462812746821813569598779398553150723972889860985101686507640868208493767969108464876644539269319177648024066493396011119614475383892949259162323761014131819909747374782797397867328935930376278174803043173849276383369834344307754411370030617465708887294524002968732873595780379336766165177147893932143051306422423802718672863840916428292392004411273393168625385620445896391127975863852228314233328917423736095443908845431926627671061982357089402920237923215035839554237839826025777312022316168465300351492977680729618307021189387549223181153028302080042476939185795372265247869052778484730304939566654168675891083605114699032101776903965953252393289331318478478563886383824296734037935347378447937674977781653936561506959416745529044388385811008834952171272237492592648355238241053899810367896819250163981751152847850322591650593427115425395939970326286986040167524937815314514984829832195634502821505779839152062808327664952340858230517907350096047696415924918206077831138800498197845756592869451899466325346252648466382768869810223338983952369706370762636184463528440554074308944940256315637450380481213023474767614919466925559389109360214728911314764638115132398824434966429588531903546232856971766874553538325924292917263370890428217838083967355074612964046876108243571315081536181847146491364200258247652883576415155369571484633238685172452422842086478101256755152792982091862764404907517486173846474629037336204254018530457407099701525065489444060155956669915944269681078948525145728691258998830020439568380596695067865760581100850677147305581077779614783197807231098879016181518965602635161583355087295638690741794319611913393016059087634461446550584119498002285755317909231743955184029600572378510340152244896227282398693828674384109370745846335647281952149066947514688629280413394663255440608071018024349646737044083826784803211451882718276209183176239904955038738872665642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [128386126751916298760,8451413137669663191098036747,1041729071504341245628949,121503834854666342935,126764681347112178200,123918058929422537242,4971874301383395579727426818587,8451413137669733559842214429,121936281575574475295,150607008288,3367337155829698736964179202593,285804384960600707011213509683399037486,20402606644,1870148244021,41945271053836209382297112546185783,70581075010332608579074835452477,15623750214062657,145237971529,69235813991036703948119510979150,4736615763168766612058005986942802563665,133427139155,14730843690865236,135576195669,69235815202176403069772645077591,69235818830280045900932190638682,147387617894,2439313500914829728055489241521398810153577,43893531317140859200334999466349163,15623756119839343,121900248380509000304,4736713942984869075854294350433337348721,4446932103659464068746516370035,329669233399475295934678516137870135927,25962682735907564155162430087795330,46710264451,148457951876,1038482426519775446143638,36347989618887512621907166960292504,24015571421208787734643801228251808,36997412994932236559293698757726885,1798197318310,1785849221810,122296560900822831795,1845984662219,1038482372476579113145036,1845986104014,1857798705871,140938351312,889037297704418389391958189887704391847960917907411674,42269611266746657269405941041074908,730416145139295398599856786899428540779917382645846754,2852329912262680086762054226660,1031694024579704590013159,133425566440,1393956765705762571727413052665206011335406,30506536735829361033118341839622897,244597423595527730689330853911855600370,30506011840789485154589468643824373,64987088914678026340640730747644,3803107770711970567280909095677,3070233959825051595828614075134,8451637450077511537241461506,14836409692427011,4991683760158820886944415486727,128386078372599272206,8183255918123063861530694438,8156659550091542019687158567,4510083490855864051680045381765241606952,4583191030624034424689754770080660558637,15276268031677232,37572784662473815155961363322762777768858420,36843219267795323090295888164429066723496758,4479511246952810986603257819378793681729,8345251977951424170941322057,8318655609919902329097786186,8292059241888380487254250315,8238866505825336803567178573,1377623211850386526378156541195948244702036,283144549279841255679351079270186554197,9833197860365142662722582444608522269206364668666198791006,559878120757249813249022404493906790,4338039321449963725856814863207,3961699507091521129016755229546,123918058931033346927,4912455596463784758257938600816,303467979844908465599124341,8451637449356935600889205622,38682441475266792854423040459743572257477495,2931588308253025844315112641401,36347989611633514874268630997570426,29857420400348812579478538015904635,27585869709377320450984302746440574,30506536735829361033118351235912575,2069083619378608670623304015164262036444032,40891873363221060489675868710015873,37970849813664483375029323816407938,25962603507745049944881226211824515,37971156855437289494456716139041668,29857420399141067405525622757692293,36348603640773775629367404450026374,24015403004543931401038843736167303,38433018487753313394195782588405443281425288,188763032536238681218568994381411783561,36348613544294975356118540873143178,25962752096817538778953089885311883,36348613544294089912409603643020172,25962742118342495460176383590798221,338973910638288843731364207213693211534,3961659608259324778411347678095,4912437462133768681051288769424,4516285764802221305012859179921,321692972949234104031969997296585806738,241938643055705769422529402674851746707,3307908780684086572792720855956,3307908780684086572792722690965,253902912001965149962775360427838608278,236621000826574076888484617188686304151,3644650234838908665829292250008,3486193907448908483640414966681,3644650234838872628229737812890,3644650234838908665822849799067,3307908780684086572791647114140,3723869935610413541557664486301,3367337155829698736967937299358,3486193907448908483642562450335,3486193907448908483642564023200,3486193907448908474844321944481,4991683760158784831759117456290,4991683760158820886948710454179,237950228842168451241629766703257949092,3723878398533908756920509666213,4516285765982939033117445460902,4516285765982939033117443494823,4516266421989107470946063881128,4516285765982939033116906623913,4654922961124831598195174478762,4753999269073784576075503768491,4753999269073820604872522732460,4753999269073820613670763238317,4635142517454610866992379990958,4635142516864261006841076126639,4635142517454556817199781778352,3723878398533872701730916668337,4338039321449945700459967353778,275168207789067939686391908570921538483,3406956073380423191234962265012,3406956072347351475513652417461,3961620920271913868842934473654,3961659608259595000986596676535,3961659605898141536976525071288,198068764628744099781425390340964422585,4833217762395335503445597885370,4753999269073820613668615754683,4753999269073820613670764811196,4912455596463820795857493038013,4912455596463820795857494086590,4912455596463820795851050587071,203386325649000752713786837833012024256,3367337155829644687171580990401,3387146614605051960202073674690,27585315112239720600590357585597379,4753961791930654664802059719620,29856945013239396743135804331037637,40242826342706877899512577476957126,11107018054345552226680508951688139331301643209,37078473299026004570175103425582030,8451637450077511537240413138,14735242274247635,1810011362260,1810548298709,1834173502422,1881960846295,1894310384600,44461379309302662587322272380752857,44786076203709068153779755927016410,45435113311025921607346067968168923,42999599746691952033254819246707676,42837340469862738669863241236419549,4736716620114328340358944851130610750430,342953480047288922475410613373931754463,352258076017783333585737262795894166496,350928848021998417712833455735613821921,348270392030428585967025841615053132770,578212002633638396551788109022761955,42513000181990477314493308056507364,578212081861802091551879200240178149,42837697076396882880950791602770918,42513178522738456154167635582194663,43486734183713736334517103643923432,38803245693227757678421519636638503999542249,2918428407213271075427887035313955492238314,350936555694264008684753275828303762411,146312369132,146312631277,146312958958,44217990394058842542234905365320688,44218049870799285927118155486925810,44218168734806821381909232891007988,64987084078974747873327938900982,139865723895,139865789432,139865986041,139866051578,346276550036751212157670131024632615932,2836760639152245844196677129530331121488894,42026044085716671852905351184978943]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2642749462716494306484314700184429898448873523990212975550153481241108390871192053327151302878178431111253071514739300790750659860861770170111437199851142587338155314399568553426253422553792483610169927103359898066051774648107452489088340080112839907838857402690693155552966392798014196993037612109991123983673397789669434980787400573061993292646473974845512303724704982582591002747675410965578594152370081497045378031480969473213088177081400569463537242454467346239828530739808864613381365614230750977487642145492151318286728170419426821851500770881354753172384649971217349637794751475236571989713502259670827814399877725332301744334631759971374846404454037808189684685900650115559178281887432200470241428782557463275397128894180192793082049575099795042981340271536214998663958946151323657810699612730763468329629008082333199139553188458480587735590082898848646258090692081453770268551513260608978048618820906305713575519532300202915142588820992342538293638102263868797816059452449084310556977441100056654147568086028398582343020525896313330336940797712724063990219352539404925412915257467115505782764247383149281619900231240093823519752047145539668932738663106140754650136904264497052450953853489990498546888514348405801135383769905838948752744361502693414343533845789647217360025179409970480707693462733109083830261499071181259390728777956644822404442122149356755149737124189602660807784830952713632443311411855445748754519654799606678422101746338471731442625975981162056522046239117487916109825266126742491477198020845447015821010469469088831267008821525231109194797247126921014280338339808850209929300325751855415050132208339238593339960152865904277308100172186150290831983936596671454855587489634134081347524598881882414272526378477962635741750725059784095766839635814389468461659059346504476612396881112053230663513384260365247941075424815460170984488565992461927711015742352287680594850525665838982536359614069922173995335071237818152470578653531734963464466528484528722338900174414618671644951223689953822818249970202234179033587107265707077424519472424129772623150122562258722323020048559939594923776472937950303240392472990034292406618734316275719867861722002558907030412648682172959953827418660674138628261056166354604643326698122296708928048874037982999266278147636709364411817170770961748020814084721792521224811661937598435251821313560613023351221918631019529686475891061763504906280171018542382143797236321768486785782196740139221819479367465233442990909676649187719402500823218383633401681661578447174292526768668830517248495612357471695142034917624541573122349767746190420058250051144970061288297910989918735171994359746875219891899006089763095694568836635067858071911253101715218992714021660934983244027658613301215773634244588582422750320368555963402268511868116853600350427406587778765839764453943845353776341002901211487160710923530197278442287713429135498499778299041721697736114951342745770413843993524686737314533981619745997208423621718701784633841486956632229621303322970302194366099882219383125078192285641482061072974990586933638763063017283447554506903933423876653904173152533657447284464123912243441107979562337927274211725853002461699156606912663938573920981292585050768280210677858443933215905221299857618378356678267087933099692119021021519952785644700169864177860546720198280090519449519463606917784427403999149035044497178085565309852765400158863928671627596055486630298539574992987052024500328316628550770650802128166222839934998205472804927288970654257376659161591044973342709773385516774951752100634385613913784828543458690883029219172754855799690864207486919044834390164090432040550017151624460446228425958845314924855288024415443671101132682106477464919194626160479987519928759347074566457)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [42269433000960491897992718200411136,42269690494910352269497032258491394,42269789607494636109080268566762500,138791064581,138792244230,138790016007,138792113160,138792375305,41944914447302065171209562179834891,343623854507069263137482427995545342989,343625801717446971383782336996761867279,145238889488,43893095480028267547037878207058962,359574185521410097615783656898723419156,43893650181148394655126076870431766,359576944572955039761373216648038552600,150606681113,45516064608692549449367529447625755,142549750812,43081085991640702926038158618203168,144159314977,144159577122,144160363555,356910374003030539140900587506875372581,43567507215594198805125342282716199,43567685481380364176538565123380265,43567764709544059176629656340796459,147386373164,44542132587345121000604190248211502,148460835887,148461032496,44866651141003547727387346268787762,44867027501375695995801217406473268,44867086978116139380684467528078390,45029286778204909359192795416761400,45029346254945352744076045538366522,140939924539,140940973116,42594209048568778996280188279067710,142012093503,142014452800,125539552712201344067,126332283006326477892,69235813992955435547764557419591,304718471401982865032729500847412598781845279817,558093268712135992523297119877665867,127989809983096886348,8615846824533484254498001997,123125280256248845391,20317609429279804617015121830717685428643908426504705106,36843219267795729181776880734129774940722262,554523564621892117937061686239761496,554523564621893003380777224298435674,124710789224084608093,125539504332078912607,4586521565243464228630873813984763253858,125539552713275216996,4601143073207005451210001295472451392615,4586521565253371375722615702271308928106,127125013299914675308,127989761602974454893,4362538939895184885602001949324589765744,119053577583770801266,119089610778836276340,66314182397456707098240155227254,120674974607915553912,120711007802981028986,3049092192575986951805936803254530428998786,2967424424514961720574726897470906058249349,2989202495997901782236382872346539223782536,3010980567480841843898038847222172389315723,3021869603222311874728866834659988972082318,2880264941901751981802673360409854716843153,27422946905149825990960751887619219,27422946905149826026989548906583190,304413576891686011279253352534727824537,3961699507091521096030601090203,40080557174451183692190109838808221,36348613544294975356125141701498015,36348613544294975410179333151954081,37808897577396936539983683141571747,25962128096456232452716146101064869,25962752021863695240988312292725927,25962752021863695186934120842269865,25962752021862809743218582783792299,38620203875945421084130078857467053,26773998937976510772478590708946094,21905774882800077508576728058008752,40729594281769217737377141439009969,36348603679460730076663035773031603,4912454387537766925862673224885,3005544026357473576047363135114132470994103,3049100169323353699370675084865398802060473,2983765954874533514385707160238499305460923,2853042352466778826667104043907208446284989,38803229741518084215638617454737763683701951,2918412455503597612644984853413215176398017,2967429076082324593615180072895991424292036,2967432401262328468139465179081774431311047,2836714115766636157919455234969257122534602,2836744687442572381413774947629590805648589,2814930727371633718759206087874850406601936,2814936044283696096257799260093623957001427,2891159294473986312073595172158340036367574,2923821084786334027067485962253016234267865,2923826401698396404566079134471789784667356,3010985219048204716938492022647257755358431,2858492187249576219581111209844890288067813,88065688626536958410237262300772928968253761656039,730414683503842707470013374334550686873569741094622441,730416145139295399929084812394907570286338637953078507,659893331653958006471979160826178525357322985371863069931754394864,69909253375505328485190044751091,8533844406189608695457748213,121899958107828458742,69691375927705657841269740213496,362234264541587750314951799998160934138,8207183557138646914501285115,4391781955832163595749869744951503459583,1807661689774316348168214275873845123880194,37970938956228087074861534895805701,294816700972390175309010625653390636414176171273,1051738321682768973370641,38133128897534620452421466362975506,4601143073207005451210001302069521159448,69909257002875334939249959605530,8615847119681389467405227291,68344497162750221343874805241118,38803229740869007490613434010052008860882207,29856974733472189069246165476152610,37676169351769730377028408060710055395300643,1051739150345117590459685,8534839054684247048303482153,1051739150345100408493355,857411727762561820071517073124362265464420627433651456664096019758,346273872907291947653019630327359214896,28558900526089675608296515823441201,20586999988186816555138046905930272086938113950869460274,1017796322570415821774348220733730021187127873902843187,572681550304903623136531133438465341,294816733640162013716995567662107570181018588478,770189748149241345013522113320034469276991262725966089420784964932,68297809619693227407303596332217601510976638589758493641774413,70580908382810644895949970019664,40242687687381390667784776989447506,1048517509072986083398995,559878120758468183801602772959040857,65442646013431767814490816615772,1393962083591657975272665940582864705295710,20185294208052956169514641671376069242841403489130485089,212686864563100137711684613937781183842,559878120776602071095822210579633507,297767842768886324823196557418796848484,32453598597003619623325372789298533,38944762012252738395109119047931239,8425041082045989695397926248,565394975812547989158280073147684203,38944762012252738395126713922524525,3010980567156293577258751758876491555902831,8424816769656296485252339056,8478009210553350222332925299,1038482426519775445095798,112692685562221422453917425194896618833640752834509375247127931,29856974723800044138097053927773565,36483881088327079472767476226358661067150722,70581019603985004606715928286597,314843537901491039189031646129486709542943200649,1041729107541934894617994,8533844848983537246489580940,25962752021862366913267822138201486,4736716620163874957330856627724289185168,1048517509358860717888913,69909257002875335211928843457939,576495772315336434556851234006439316,25962752021862809743211984640284053,38803245693227757678420338630653635521320343,29856826167367962137818616701556120,69909253375505382526183864833435,27585225986601521151303505958016412,308768000409546273583493362331122897816606578082,69909260629505039838295317288357,37212347225488673046169250783704547504428455,3049098839933009493851878778757960548816298,570911811031784087508575155484431787,319035490701515105785146853529234707884,32535520538807575872707520401249709,4763902792930310916362976630191,38803245692984348953718776250015560152552883,578212478032840907416926284342531510,2618983257535287487598336548907738038375865,570911811031784087796875900380321210,11419370043260392065241621991400656408892806594,38803245692984348953718776664379711219471811,570911811031785120832558426624693701,4736724327756878534389210805982197093832,2967432401262328474184094277154920304842185,2967432401262328474184832146917868686906826,5476859528357219325319462524363,570911811031785120832488057880516046,570911811031784087796805531636143570,3169280043742926342063968490964,570911751599765191739505286534174167,343615903852027070285589506895770359257,70581019603985004606720223253980,8533845291507447745933612510,70581019604872646338391249360352,751348133574294689969554751514665679442608265607681509,3971621166606895749334604191206,11419293827322253826093745420911149172354455015,2918428407213271075427886747050593991693800,35340325066742077302880592124989790138769482068415160969949552767923033586,70581019604872646303198287336948,29856964820279730161315023364265462,343615903852027070285589522295644034552,578199712603117161706138072004793849,317868653718875396469029431593271702896078853628,2447661063330048514262063759587367049375124420400638,36347989610424589072672802137445887]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1079377890114095661158174987213542456946151509010938776871005538775723171537374528317072227601866425719940662738588487695270913732867096852349728231611684900092859793966380677416092702168715794312018835657471728556617592357097038943620254742953211109762891852953134395378468693574048603836014034252976651314654043985615091069595382707250023939021038744900897874315010402948997891205429182624646869698501406340833107391228397531751642754378054172144937170843662111564119885410543191149658678363226433891661476680673780057687221113028318834766413681559907653395025587783080029947344304777941714990572132306263592185120588119876694255389330948939212601699915460441118925509384228702017413727227511411892026318579515235185139764591948471767146408070948389663583654519136390734939694081573341206321669012496151374466651735457664378454815160339696538700761293684632092020061397740538015925374963215128990287921598323869687791000750206054667485832437724002208007329147163307440218394349651791324042197215351186626303506202191141100144402344259624687740307064605310792449199845545574189262288087907273957039887396206519011423967844955398006441087925855754832948556452349999586950499006775554036905353309905161858392928376798414924913190868687487301709427458463703493649534393509268913122152845063921528509383351165814057489452946193655868038676400053122517583826212592213530694581630352301490603024881096043669134542458505539431202260549025086861385609488111507990007711380616559921144092045334398113679509707366562336796865326153408326158158266381235163825018413848362035351499180586923265684838460516130668349608587592516472788127189729619553091840721421192455822390374529671586548231471117980292288063780557220697988831597080522516058571130144044769582490793709700393411719978621991644103756653443775165557804357274716553732978633579861861278756113908407853786243906446618994342417197193553352295382463874368519556693485674712267906007139999155941520583739569430171676162344927965260972494018219316588101636985338940859575260150053845360487808383301056835788513403115832538448044530025910177942072942795132185505931090033530252406030635921512566826299914174220176273546885284821528324605156362207395889881400873834959062367668010251299576706560938868034108070099917938543522802645718464598408773940299801765912252577998615419675533158811068188531847979786345944686213370772803225882737360457777102510440676989547411869792759996513466522529110204081297838074467167563715285137755620745124941958075667643906913419530056886606654793730054531020812509398703722383361192089103802134557544739274494280339186812352396078377589392541479315459578786721860504001221157027076129504060295922004928217836632406719905024054270133001969287909209997255038686056118870532783618670970136230177255374665903629630560262770351050779526926138006532036340238551115744351242282047043252595655590579018556947608745801415785440560174271740024213426449898569232128160692159387685268684931867440183355610129566699739391129772997387305286348486942587137780057747288058250615160272664471310665377787837811455196452867655984710168235755387966326311049800834461837597532616483618033448719813943050864349550379576999850587201139278523571027856167219486427275315528876062219863775192983343000115032574332696486657575457385373186237733862922150379824914328920588020783962495674314026823122226875926898019611136684375843715392744311591790890066849688470872006495782951682906634347007064215793736103754301501155179612087653787167849882741774597048186570781363715905988658730037991776840065550478479395310487797834983544503964102857777644551688608280902051748813662491246226483429761876380149446610468)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2836760638908837119493196089317221006218756,38803229741518044597930287319503132826179089,25962445012733952466680137309918741,536106195756114299248672129610257943,35988366817675165291961529195751734796981784,1048517509090578805069347,4753999269073820604871717426741,40242836246230733993472114470327864,362234994718233369408034506071582578234,36707063115356642654196238533494028869146171,3021869602897763608088399082635996689438273,4446893415671782936603391170121,8589250751613829999698679372,94017303240874187623720959104145949752459698901946896305788497,359574915797112685091926811352596944476,8615833542823565050775148126,2945633723661923264226420812182642966238816,9590436695133930672463180956031398466312935011,346271763368283752593004540962091112054,24309206231140994860516101056755233255442978424,69909260629505039908664060515962,5387824571549370783819202303611,343615903852027069252409709181450131098,1860304876242477933442474120970384705082980071804731204418248390988079830870169243,1050913588099670173243861643558863686047390,32453915545923812704590622852650655,32453915510864815857366645963200160,80553924677041616943078183348073366783196692958853518541100706,29856974723800339592255804840253092,285804384960600704945160139231764879014,108521983175888527780799955681024163878832344405674,3644650234838314113696827479724,3169281252668745956693143197357,25962128085574571766480591712655024,2579199288339713026758921670122583612676315926238900,1611646414705067259925906772037199222576821,2967430406040942752696154964602677319800508,9833254736528459421702004246048540704583596019345492121292,13364845814587690340936718302864637510997961252926511748818,32453885830526723620927572768200404,578199712603116866558250497722914518,68297883191452541133802219690258592717845600927767585813010135,2967419105087613117273942953059006972073688,6447142232231976046371756389363374836590867186324913117963821998029769183958770,265862232723678548598811133839222773494,70581019603987148333339675498234,4736724327786591513478630894235364529915,578198365717096877491844785788262146,37212286064288032692953225855205247503406854,367550121552175152984178522314863154952,6277859095411165738428906736566172373154893040637814347530,1413307576437528796476600960131680426783820024913681904964835087,559878120757253355600389289494288148,4601143073355558255924246935057416066876,200602295933807877158779142698305857785722914379586,36348613619248818948144110744540995,5467052735244370857320381159236,36348544258338844324355649970378568,244591987919657471765626453498810242889,32453915510862602248077800548439883,29856964829951874786206165306414925,29856974723800339790471362243761999,3367343201196612512266693285715,38803245692984348953718776574292325509273435,766338759793916995195297696270913834044454679795046241,2931567749430542671314674816866,297767842154857184857697456816582465382,4736724327756878534389499069343697639271,40242836246230734317731287641003880,40242836246231619887547615265855337,367550365178822037176870511019734177642,24309140885626566414948164072607541318466508651,4736722380437556057614031569266182362988,69917103882853906500916520687477,15603919843753883307114207927588141293538542516783786259571390062574229169849573152637,432660391256941176494680508089403066092027642004722666548971175763548448933507194001280,779403795321929218430599696614081835996291626949230554787017965245885945729,294861819739838949319773760677073096928016570242,8424813521786187682050578307,2967431071953203042390838193906554774591364,2945653000470262980729182219030921609058181,3049098840014228273622048099690179145340806,3005542697048348150298736149938912814274439,96058703042302383352608842618258325349575059826687553246898705815148424,776974380604567930862780250466250384671914135561254066359767512594025387913,307796251955655624610592909365736883765180733322,37572784662474458889622217725735091779245966,130763579527677212024177501353448098113436622547912980393937032133783683543227629943256882638833422887305713552,38312214258677607995443701296972292076443537,38803229741923663077021279180273104057440151,570911811031785120832593610996783002,4736712157835671195938823138435496548253,25962752089563983969351706162403230,3169280052007283877461758482337,308732382310491753909547548803049641105973942178,310694847887962448746002692011042696918500218787,3644646609242095474844290684836,6447124784617186662191405737548171694928400488691918687088782974963059632740262,52808831379323532860239407337312413416265047489864520014628140649017450836791498669,2521466940747445184898128752362395045237568123541428,2447661063330052502270569667993412487579463966365621,362235157135993127840170233060392802230,4437010450491282843585693620151,20179912589545170750352152741323177980158043393045403576,69691383182590831029883487754169,3169281252668782003083959244730,24015393121575798863379501210179515,91717301461705894771674126523603128642096358922172,30506536734620435123429530490542013,36348613582981044359705234965567422,10750206131169062305937165808199820430695045055,29856964820279730161315023095764928,32453885830527166577005508574844865,659898153056634926764237640688295488628917325199650208854515816386,20771574463036098655009667813742531,32453885799094652310978001356724164,1393962083348150193603015755314243566999493,22168329246234793880478366747381064582032955334,766339490455521786163539947042744781600108391279990727,1263271719511023984504821680364992801773512,126764632968600557513,69017936546041208619382311557066,3347538578714815561094660200396,3347538578714851589891679164366,4536115777825355249546074101712,26773998929514030035090420015405010,2814936044283696150659608752770706909009876,2891159294473837759268880926509956562261974,2836714115766487605114740989320873648429016,2858492187249576273982920702521973240076250,2967429076082324593615475382930757362554844,3010985219048204716938787332682023693621213,2853042352466709502024904062596416368908255,2814930727371564394117006106564058329225185,2923821084786264702425285980942224156891107,2923826401698247851761364888823406310561765,29856964820279730287415812662138855,20771574463036098654976681659602921,80553385211664795711911521978771629424676099982355438952159211,1017796328190263517451947144930920323470850181652649965,2603980010192450578278845155642657064854420237162479,889037299711692365554557798715225770131841398019004401,762066608480690772066030323424337287051603585547386099003908017820220364793,1418091169582039409928548639903431852687848432649400615676254203,28558900521253972311823613499906045,24621389435347596529836554104179475899935201279]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 103496033535537302397519020735884372353584879454051061411726636805225521214207684126403565392414690068195837894995533930263449039605248856727546358635643961458839980839915728394999044627616871481604583326372325519407972191778748259993737633206752558777408063962084824556232849651584418360067230858570101043147918644507457364219426290040283265217291855053975566363467185012480814844219438220877209265157863842059564498013719850083289466777946226918173822903723755581426735550132170502944099333358451114955759872198761592364341954193683667914286094578887994316770389610598275062502855540565824795650345053984991218407580916185947115400202273684645370526137045200599310388378448826128898822630613877904158497308976725578599573789110940969205870571328020810232614429494779418197561857858891665560178708652667814932915784935955347249390644085218455428406212492042067856298507949554901279475363771159184359925454562574482898810903128393836332203659768258852079996919380912508689027912071502786163984530928602759585238105359637993150958271361867595415617117776157530255196872254150140106320811322336378514900029527661786832542805331869307812745577091051705449612376346078107140768742133173617272134402121276323204613780494808736289156435146485875682612968545512084874127063117774859099042862650814146473364424144354629340028514338888393194775882015808854356700713796471346362714434243398634999558504204412361181006126201753339135164286813290402405989836906773521965925953509612147267461162537997768759239731212711559133884075814967304130638196498633845481656551169581556474635590617031794073666712519975753862390057220788946171835857298484155293849681946187462249702401617200761711895718620674703930023082092037912742393974370467952575867194123501420973812252677030931990496471617763537548984217016381619210728639804314063875204848943965188451250090707801799997056053069770893054105663590134615378087895672414467336168292018374589029688397909666970916937734586359679177205987315378265019015572260991190291088550251249223218510772425877322836049186606117942928995867188839881294789311348994599976959668597668193579324658578893963527601828662648680933643094974968837265745336016100906705216705421658732581504966857063015290869910006395197693309348769224544650157260652723766368871340384235879128595336479714883121855576143953503281903417276932286105922928704437588825950550496108340766609004109626120541096643451571794393723767646758190757129355096124589490954171365764436722133913901492936271782472186851396825254061473177855666298213985947573799732932571253901646479267694062015272372144970206588357995443339762098662724217930615365575000303470753071262732802445029928341250941051933199767609338751287226077312466335325894636809637103490925365753477202793358721497382565097193272724124605287533203975692335771026896979488348400536067496712088892799350335936703547259284640872078682084805561006072255694847556231219531709387776792907282435513656553970550608446198096493655679395160291731961180879158060724818546094081988475975272702724367023369246576279856141142646013852547434056583309174729708533270668163935686568261179861068576382531921977161024971280453095289620054891707377025386758929461043766707101687962814769408768439267690798811193344210618842494493369733766233473561023799282676583241752024150722096690349954024633903573141183437030365406089467750101247716463773017814225287417365761631425741526072900169887898009062700562818403962286649244963577067747711585587633104278737866822883392285095400017179501053953944286112235639295670405109180462887791705810956117541080157726)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [199140794345482287699634967885259408577796373583874,40242836246231324739649037546199043,4912451969686253803995791792133,32453915541088109462127916481746950,11247115250914162647683780910465910650196895741791099633777140078602,8533844848983805534306932748,220661827315511249523337508222084192270,11355677373493124332100017926587062201871740279256940842817652889617,96058703042302383352608842618258325349575059826682830880415836169934866,6446390659661771243502463877436613012285075498360841880490070615731076373518402,779495256955807067991993958842159272736368095506528646469862328013793892424,81210061156642115520382343101542093109913120290403588626091230215469658361802079690196826357061753119,96058703043910988760996126549945612232746213362686671693582658498042148,96058703042302383352608842618258325349575099445605694249146736697252137,23907765547115901946936268154591293457669986602,6446390438778951251466992372918516079204278036065642300198289350451384503343409,12848960475441717924639210000659377071296364965872558774578,69691375926674459633988532279607,6304364204202462793585870374354038074465377250267878807801388394818657161681210,6446390770103232271253482444216683178022058413148624566561084478078006906165564,786912908842020226422539462705141505841390249482054110675297413872079706430,94845477468905664721006777745454408546675271520110359729797989098690879,418950548592122317772798420358201294027380791003807802750761328448382047582016392763714,313898260708782545712212296736509606110430075210,27720487136205492019563239717415073219038814125388011660833447317545785675,38032207403254967746128640757906297999595877663497533628876091675973440128632633534048806188596141484053390006632,95142064858633937796704064528086161620641067729527219848785079480457581,2618951352168670737810235104201394227681647,297767842768925011777589798858937833841,7282936671016809591081693598049454116393104474101715671412,69691375927707477293315879180665,1041729053478947349436797,27720689357197657496303975389396153475299050993859211769033958443932817793,4736716620163874959101888202575783827843,43893620459703576591626394214308233,96069645652431050869694437646093542798286673761237540987239512418654602,6446391101373560488822229395681272122690322592007099052890398379115251092265359,244591987919657471765626453490220308881,25962752060549764136457824438819218,265862232723677339672991519210048067988,1948306967416951742692960020579860001898496527351422576358552321271703081662586140515653698051538786724,3049084216640055236460821452539610069572006,11280538137644085665926741493128881300747168591691749169575,1393966071032206892333433952576040139659691,2967427747260402916223941404964564476467629,42513168605917153752087133043464627,304843548471203209584348832471405397426292562360,745384844908838507618057089486756044506302605077617089,27098557110554701905088856520333787,6446391101373573655671663220357073388181163653190943237387067280956513222498782,237830309988211281162154476461899595499295625008337788021147318597414295052306593881113828897429991,329669233399483757972621903179025914346,2967430405716394486055687212578685037156844,24309140885626566414948165253199162035877812717,265862232723677339672991519210048035310,32535322501045829548710212323908080,15960489665327437169710786860172874242221263664166403971515442926226527877373284429933562395381276294093307,2003697565037834008704012213293834520926716,6364973021552335049823658615075761660343218855444524945932837095915451624561149,52808830473593637269963490859026578331084311862869093447569681635521997627929500159]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1219259429792858894241353649919476874578094033235612591877190839390266377225530790881649634798446141712509792527277301295886850513411088074714427795026731635216238724699761585815305265588671567503490015175823049129800225020893990652020809331183542638849498245670822608704012459603004160658232498740335203772464731158961724720834706677617513973780810668685759911280206158559130414313752997575676967069299127459224341525754659287559870770926646996835972804839599413891723337621666143797939949408961581144343657289891545865560287379807399561002299653542877528173076649263303126673667820113855817386921411689175298889839556488075639700593661890527247641218825069401890738191400946912815267946955827588777105448204183488452141502131113604895759278389402371664009917544314872058605661750764718316794077861130697379578178696752598073398842605938238087091422879206877679341486218438719431368917288862175108144189240340249939986264993044688151938779153862253924004735231985227214127835541668849800228535213709367116456095414138432027035700211685243095606562728227708767235165229953034267377617805994141516667250988505458485370661407494972579053852765362965996700092753318176632783115862051983735253383175103505099032284127601524149186545914528147854056111260781473307961063488234374001312936272214598440902486915137529991713410715043686776631023796305485836367229259707388570470676969032331285833755302192036672782012133686916692397151984518271555419091114646376392885232678900960062140070058760043258914688131445539215684744433520845080790554628643384079517826918990052953875765144312604546111832899351794920057400920105538689004851712454036711665633927209110549438309339071336771785323371607800651539182243206702735068958273929956632966677336485761231074382088268795103311368431512036606440546171998113437520584150649371392830224795900422896155456662203981775502448204185567314775021732553213862399589775834276542571310546811942132478537528753506903962218485918042777674048083028187900973577048410904522064834149515729072407464196895020672980686899862146673475677638826139692947166569777250649259536809133967720746225733065691700038833171366422965852774872262562584744837616420349229523200273669460906236907206620807700008418781640728687225368424137354164928432099204173427130508257500984617859745556047126154395268517481552992498941458609369146898845261680563548222190580149607343900696832865401458255835159528241568997901045055843097515897574132381473785131354743938874658823474440476601336375814989638463529130517381569248140992228719234344202114220796204546293571199659403254868706536041580220762332292279421872314366776395977343838750654036102474823095985098119982324661979884734758823150230085759572989543388812762658449609001739981835068102067302820503246123488230721434908124306699284081360493195913916626603942116933894947493453800732999188654573477177431288838485077688304511897533702931196399039038697148519532532384801033980284086773039293793614)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6446390438671098299556090192752267862681190412947887380109164351076140268493312,6446391101373537451356692387731934384236276266014738643957728760551466002913796,170160738001191724314144058423306853084,304843548375501715119357163135484434200091957983,1948301961099540669462859556724821631109512375736622054670039664119476541280186389452839200924907969266,297767842471780714951893359481869802228,2967432401262328468137103725624361966476021,71879657775652450816089244069355971978700807210878588104800346551622359274414736259753151929740660301956120402272062642986,2480176842902480521757909273209747756496462977014571,8207183557138646914501286700,2472506591164683164654126553410762443638145026202413,20856389814157520464135042219575993701790447700226972462,3021868273832037004734225569171607451179823,3010979238090566973903397581733790868413232,2945645023641746788918429657106891371813681,8262797686615782008771681074,20856388352655883133232124015891160395211617685588777779,27720487136205492019563239717415073219038814095677450717984320719966804788,309730488954035704134843726769351138102,1431386217985565858055858183511324448702772791173271067857886007,37212286064125713933346909993214386425142072,27720689335805495649361699720028225866268866403971180715127055594622655289,6446390438778938086224692751930935923029268935642435957799326641000554709490492,23238612482852622938003934053403255117115988798,2967432401262328458466435182585465026747200,30506001939687760614737651921853250,29856964829951874786206165037914947,2003697564794524332503186491130106107829060,36348613619257083251618719209003845,6446391101373573652859472603046532697539262524489039873079336242184715885452192,124242715843538027032708391715199964525529613310924,15960489665327437164239745488689738802049125382034407871856964928406862129751500640663979765316581352119283,50971251630510769257067995950516217019452240182768239585969567135726320118306806776,196734181878692968323995854476166863865,1053701035480273373783209148915490515022934349055892479]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 715279896632248830974771566666328364725684107513966089047794484441050084872245236416996675836827819757701821218106358717021652511904068659943101950772627447073134249272344552063628242636429713408528569413308034994413493164960132725440146243201741214336059569052637070704407572209085124478227126631737456704954705241189076468079386429102582364972706697188734851869901614081566210069997103693880885753174878362658968003240986021905427044733462256324931273388084075020925813355821234867172773329674866956407403876863537938503158647670898194305206235811330886338774089364117808049798325104881578548054343201313174726692028934914507901054594679557854363568984222504254710758719306427571065065215845800718481940343804603581539523614323771209344371742369498327769960317376783706446855759910832486205409174599314276177989649787964745814778273928273637350327716830340301954944744751278534727818608547189079193353176079011380389865736592380346103630903428907468593842147783552545356994762082751593803993673224787196852864440650070015279515363235876986601840978861149590933210810943150254220784749060562819999000315270698464042263713740851973735738273666198978176229777984024617953055202573781666693447439739604586576939658568475045956791505617165166699354225725053237460306066312328150634217233597109880079539614871265335331390964276775283086872752985004305727749698059345653015197046330919911167577682944460903584917746506945913444349867418268476561635402472977980864835057589265623520772647027326218504908763350081399742987881946185233007734287169781615248819147260264956389324498658387738020474451170269721342649801675285071370595157581824126966928712349371465144945093941773477125988824788448479388018775943591269219589307854151843490340765164775961991280197332435899162216364922650739998342490937098715920525772618773235258013561497612643695895483313714156387621769392352993135526209144621061525061000408961839036465109570292044856318208791920545151364321204432047892836375026175708197056845282525001225746264259188342471198930476021705811747056604248410623040527669613953619097193640273637126086770187320963699522084468074315648661850188956919560260814144470122478127503448972641628339527254957598008339658987959618086368140978914462090641727921603944419367501815420903706553746303188001810100564592104350656258811721275504230503076889195252869898774111044485961952685823881645738428237810441295989795582234464560130681648948144874709255645817636058904662147990452193027215223451899561152546507169117520434757456965344579926052674204773308380475457720399126790176296357747348056899168804507584952632316436801912154373877541947676850022390119828757736493966055190865479932978146108788454719109086370952305774099482345252575167685562615358369743371855778605198585752201435041202763966527965005533914705389352346890700337142132774050001581222471798835099701357224693251990692)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [125704395173594022478766391773949881146961350564864,3420604763223122963115958923190375777512802232249809115447606808915159762995442983605738723,199141017445507029897238936951423518152067944717600,4823762178032829925270437453059376373582097987020795182446870363889462920447713477998013619994415624293584076675074560018276785461,1071090367073602241517459421780314765485295046008258684632022296010714783495825228620599159262106929848970574404949,1071095284334634924230764015113067786119377981926425967408957937636302231464559361727861002832277353836651728707028,8774371986013097952243800009892603653834651046558884841044420239250216311635227959133456574786003655210896195366002138,96069459710416073573411674134575913817679610712084724392714954025835999,1071090330323864496123510743395093219462237676581895121193223698104809458544126904545882153337545877477693216366055,51638046706554191744981438857355070639866005381535806108529090762336732276733353450,166441760651631332986636578668902140259257382890993860320747,588838136321855831081535877338474227717409600980851491399432190633421661745272409323596077710446115448106862228885640614878719]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1102016901864794611460291855732187108986909263298128963365779572939253254681201514724521908692024211922244512186016701610777107955198267666477369990398858417544243122119047737157699764790587974955270390828549795632112171450171515068469843172262637574349857704383680766808704707004227985642339956086360457499046401924858329322715865213119864229141346682261600308778856243244249625846358484439995128931991747058469864307269207783539225473946832506426001223492095384179510576198831466835319446521758259978281108168422605851770807209161108896268232939774779018374871022439273314191527612210057180496982258807913093102962168326248069771904231269265826795832901856564328530852294212359803828082815832151806744578331839184906701074185762630106542925927273106293389323703852615902708888089492760923192238824696071469560281085797081787824028852843319244127412110578167153836957387437907994407167506161790786143921942583018307940693298641896659141366048926699127669799640069455681500340599963760439432735825545819663763175785793004004090818415716591448626333305391715960451654724059984876815005398168818037841694165348675210330651600462981082791736143234828358087386555849563573883242966446164941835653917312112448295638800731044047817855241929435974661967746768928964521262359747166929621420180621042425729305185625777895370925071769176054503330176125952022882505713530678006114208239427250709462356320193323058462902984225973404025132409688409746962743225058122424574423819440999561668196869538417454519801831923417934798793905815594249935508281676220533723610756141368725902459254668226045465381520686916745776645635766558262694518132190039981892313763349244937894085606873849216306087180362764411187518800412443861644804567454410838461404019849770856813985751370280279467583374890958903575219250080972077878204442728464136283580855421597798606451921340720736412858353964801197531051693425066571809734525648210047316857808160718523723623914370252490736224284322389748934656441467215813388445732876698370435527843511213749448051627864622929206719933191889863224270801518175781542630046335792634512892248310995168190112988906594021096773264619174933712420323218791172174412144025694689376205540608844812747126295246787690833114539982385889654562594772655845166580393520097148300570633563259228660129213570064756803429122324885265609225937717172233372871812390764667894402971853582471752195512923549076692136595579221479852684300187652007345387613858268302601667372706123735121608945229811844019127832086594683665592162292504496383164954131114537861066861288029572646964165096375599806386541884503041489657256133067107122351825747396411125321029440045422219708967892879399574844674625556144808623320214915411946062173846853230523319148934432778379840407956857980713032659118308231513204870870)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1263281689370098806959699352623538820587075,372202663164069242732033835730715385658,15960489665327437164239745488689738802049125382034407871856964928341523927456394193095518167022974045102026,8775327486342965077535158305057074409275752002167343850368990984893864066707480326057906834251392313136787297793056740,557336846411164883012787883510893961783654777483801615245718352436531525963402059378233580673760762666644808667975564084223976,6242849656916468211456696879845351710005942790722364653823717606611644911296498,762066608475754258394066705297872379503931534032437891407007278230174539772,1386191159245156434454212449010332200906765302573705358346133503]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11173375055374722993559904266662007462464401884877994597498260463664539863447071368859656698769371623130760083034512777791789209302161941739560646106822918692769819942887237100252554087456610274581584503063992828619993526554204447763337327538052418464632932556140471766372260608682887423722550663498869813592486173945817665145693261878177539517198996081192750066443275201823619969602052447923347993525293871475087710821897382883292946515952465255757289792562832525917957817725466173607591445888075425810083425053579626898773640454952253527244012173811841485521107342082929553777880562736538741045411607750286528827635207542293489397042360281979737556975057937515083885296989891788403275625377206076296860806865117394133359807194852216856286858490178292187328163069798282593459161378923617664526592526138755989147863221969879515960987393051322298577665216365401752497073370521379993790352463010774949878168479803973348741033128181330749901045740555659261375470276900343359712257423442666748273759230940986007391864955388904755001904752460447730677712848167776895492944168115675119997104831870501542087364938517706613156650950169612424819976638654261364931227219649011258486619230242289272284474676635313358827324271100246089031614406153767585935725715039216630493585358319011874158924477114039082590864091523825145123613500120413892716057573425293861479878200783493884283589840034383242036026192277101149467029577637717487428612580449976826294712647195630792478028898434568803964179510770771542805486614874964444732518069371176454990249477083205164182718536471863535386345288912002639864035033542874878788299060341295938677580512347728555473958587859209152207741713830661805221395008096751494469231320186515191466734582783962801607552435105076417322428442682931270090313067594446014097212158961387364771650697399954557841456629245516965801544020460174826586877388120285617202749475014597607330094740262927377998303751442500096336271962756020430128101157544487005762509789459075093259644628588151657559508456124677525234926162947894403983881475818117785499641611300352803505698435745503348078669389343258293747421913956306262918116846498779318209108063076217462206805925312982096276177384048265940722369142466711316005205335435393378815661530102357616640157032780369189958910783063093338160803944965049645572182531553650431100681678211879982352008953008143218111756128981883168491915003431200232509895512573458256879582218060196240570304277533035840687494735447498045132686201007447645002503374685554904143983279927909790621852182144405845233369559320896429304956593959618964936242638149191437306524584584441140864185165883829670261068390717857617146189255031045165144628000221512342091380641627667747595086013887211994753322358014803086050658537491174643223726783720080562696371473254842241027561647344)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6242849988240762396485486572131098964998732268228444320235240871381018460921861,51141429817434962150125377380032089985154550821428990518098952837461529530135060487,24309206231140994731761874490338382261711118347,1886785567937615010820988611612407992089470641346365148831810756425428453318388335310333874307153895440,93025709045463479828355077628197865874303197217673060283241295180308499,93547390332982419612670688378171710177963742699542,1327940684974769571446741731682578207537925174306343191973830982,40242836246231324685605844165337454,329669314529127011824483075406943396221,762066608508664349540490826140971763155078544300456080839949436770951733680,15308723945353777637317516123298947627923709171058817233941167550146914962565728398310114110753861592523217,93025901571103624495626271106761379348018196527081308598386325940183510,659897751101486418904954320232726019082544784859472501395480748510,28272963882778205114637059206242097507114417593229452390200580731978228197,297767842154857184562459473043316908520,317911664149276661598236735514709387223884800489,37971087504197098042047007650619882,24309140885626566414948165253271219629915742699,786912935803617220611997368678794333254645802386293411009680018003401482732,11614021588820710644481221204260212146810473256385709105894832316910,32453885830529675334199533073834480,35988370805683839565062935397533173250367985,28558900526089675536214732529705460,4437086614293694133112160035317,297767599320549960002950986585326658039,69691372300930018442830211555832,784483480643040100722078913181647541824639746242065496371117315449851847161,227088439178519405205821864982747307758767625499188588364287967545777694286330,2814966616771087183193542832953711172329979,2918412456315052476086408713612968708612604,2874856313349172352763096763861702377546237,23417018484318924731353970279741602692564361726,96058703042303069919590982105534300798307674562286952706761668157350399]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 718517784457574318598823024077389810865647772694480910929231025349959144508866767533366015950789935414530634978035655944622235560667059588984953887372650422178360236161312419341375853760074018233467297379542174084765445625026969836031872072426108468112801890963125006355021218637069016434624489208362566720315995180553882302761875562268510057737983445563830056355589072650833906096409298485668831876690120620328050430427212417697101708147309498791489046013505542173060314947420929194071279561367895014488125837828814982008444272944547715872254592083402843150241344561009244048344497642245509790725071547972653546120413220939224957307423589125386663460901493022920421674727742178346972280182971159440548422869031928782718274723924239656121982943757775841941542717616424638773257590581657177787882794933242333938775932650287325747911042663248239337318450838855631290511314114892643252581161457086479776996757206644965668839167662228847697143528739061903349806049412717811231395155569545502986273582276340419555331652828699332821226676026512065350649864991107770401848688892953191093852219955499803350364287418648169851256174654673661485431666549232660970949247346664830908564536216960164075647506806298528830698721226243648994517452256391913076345368940289708195874177280162324905174269764566767956485998025718202699065601973744527297157585770750461117464110977355590216009902924986971221882791411036198673366942140283415039922329935486039822389673923937519584637831025994521503309972698944599397246087186218030812126654272391296982041512107172603317071566662097963679848877699096974256047071642053005780845665038009576660527427357782278937754319211235260525826902722647445759784485685142766062539825165681479829013201086529526662861776312840128546863698264562002375981404509433846401363233338919705867766696515895320822237005120446227282376728514191416211087351716430695897550568608964971427809197062863499696466521529548634120621074003871363805422967599859497730246387513483564737883055539050198723906962812579374341996392481612608051318448338918854594412644530996407942558192413862024516971550812852155995511178576039857339771843648203403037224434662174400183197285786908900817304432466275284141593305052378183525986639473529776174571137397123682767802588572451549700853856570962077351387615528106107940924117478191131891840653503560534129267596604139067914260557058875252647470545046009031597594702942479160585730870992833564879902335487166907454433423755069715822528944458660617996177327245228869486158949448738855074821879758435220995896699236471819285670289650938056366094603469279913585881687872655046771445494143467411512888374337353331468893540061166504267054459420874825233034345049013013066981343433645136165279236405850051477140664318046939966432602093163321435938514786568999329161070440717536654989041147781221923307624292389638129840117462744096353307628909649367711532470173596045808787504)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8589247504806682855256203776,2853078241866232291101440788986069212013057,2891189866961377399009338745018427251696130,784483494127949947969362428641619992882127215734934890787835117978286924291,227993396442701918847236165537732095357090599439984274928407220079820883993092,69691377136633296910143003402757,38313243082525698025324901408893797280096774,232516524834174776225502418739221885400387171457411551651600196090728865178119,38313243082525698008399644209923057177960969,38313243082525767351176026633343068502336010,227088439178519405205821864982747307775100513685930993325185441760000044278283,38313243082525767351176027209803820805759500,6446390438482256891286090864466101872785065548341340390087071551628314752950797,6446391101373560488823014033398195457785802065685000011192411173545809096581646,229802758305451022305226705135103559833754145588285575943354182725448904057359,38313239094111395236626066630860337257161232,232516524834174782653254595775182987568235540821893597058185489425279815361041,6101535461855412883626775774340438237436055073631039619220415121575402650313235,1904775371551987708387964834910661778996404115818333263821164148462360994693358100,38313243082525767351178093281168873294504470,786912922321993559997859360038649049351205505170987907338901958634879689239,28052094519704156866513186136058003293485591057346866565809844042908934681,570911791224741243513593725497483804,8262794439988825035890598429,70981923697786878029694773355777667736506359674557350665019146151776036612547771094674883859806923721289265528483294061090,11419293827322253826093745420911149172354458147,24309206231140994810961018652428933074285666852,37571624243594224950764233578662333656441382,6364974125737375899777744689536061088259145326600829383626704558815825985905193,229802758305416453050476020826587162980235957487739313992941920781434387276330,27720581496005770601630136542178705339047060018109620633815066515307864620,44786095978100139202010901833032238,4626626363883972032520423737313787044078818832871446288501562034874846460213462029342822722295275207454455949197503376531728212532,40242836246230734317731287372571200,124842886163128111465560932373613352086318895133093584977210771051614147630991215945687643,562242375604308439116446808762592712513585517508757525865581431329837066285650466208052959424346125869981,562243743170097823527287852890262247199586130438085150627768651483774791367633189651428159603828238427099,562242375604389927020702261533269798361091118543870505907258029145382838629656341071116954055527343694821,573443287100008638209546703981439637698206365362794983256932256652571154455908694144303755887627657651195,304843548471203209584348834537801250384464061436,20185907670287369058367036093877363684305386960421233663]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 23723328102577640106799854066580587335152286189450204317605505818941799806768582163256526685490359639917995396513565649163063963112041179260599172889641901738385455325162924292574830993844005207656638450049102145223621037677665989830300995613238587044801854176548515271830128883836028381556668116278713322677704614385902018781292697047159102309374882556774578211042970295007380598220130350521188520744428670596629267615490428140469206878581489172072021364006938484189862831143694105009426619919257898004393679894883178875878199074361195469511687617176869355182277286328896024876871034916867974450112334439983382306033882332256843290183289440126062782243096069764030334370167509460877906919708865607365471221940438088438248115301275034799190957642833451440069071624518746666565410712836938832151866618538743050135262266077250331839191933279905925086656727327010299582550617400596555174747522544517532402489368514081885755191162422138854126133895633192848418689393461428832111909341358157565416192864318801874983934860061110017698426470553568552632576460736536371113104704804614964015551268187562388941046529311615125167625281592755746262973141716603086585868588652796817903967183293126982802870082956888405787930825899627601112173456127572020009172905184543701306859926457682206879094259860964833707164283569079040611325776744850405087049017616458925416296058779994249540394405769174257443526297248692461779854452579415638897317841834992172658053644271385274945832087510407664073298515254372919132000479005866924789244001385636143452900641955346217110574372021353183555717646413673431850324509703017857897191015393921383997049985784550682042604243481497770912226090370276458454285239155869374704454489331324800764425957152432371715768993700620616043355408208440116465393122642470090231500428812202064688035528840124878007078876323822901512044955323690999008167690834557949829797101326923548657312689498814700854251238998766682269761938637149109366846779784606884551032719871626884085470860659422925624160660224295768565437117813949575209684450233728570540251270505629818707827030458702691133207037544820076910963585935683489059756630673504055850465098764796247178183383328070283278738724652456688961438189865183339186990649176912478741883860142579950117070049246852444747514835464861009133090185073422309356044497702190233788402450563917156734528433196917513307022901640105376753086176198447930919805406380569945962889238314188623504980641960004795425372049910179263267534049256926887810438252935909050103049662070405431726186845586637731270926645345229354140784154260641906868839364692985652794654733313341222449065951184463846429789891554044677496558571863663226811920144486084184377824042914738226407744876986854522198171154784118540452017082981089968560560475762192296609606496150234789317743725084459564012776737373606063084834007059706783983827659225919113579453945480263215005137166050192205299402716669824302916441682921643594166)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [68633102490760306841480155917902499065118070724702322535046805840435433787492126799117610096236012590,36348603708474949747414136503313455,3383860045899141919144303777121423991339296150425762839344362360513585,93025709042450470995369470861556686951163517337943929669898558614119474,285803329859291806493873877949378667572,265862476152238097264488883459977356359,32453885830527166613062892896101668,1948301961099540669462859556724821631109512375736622054670039664104189770251921533399392999470683760095,81210061156642115520382343101542093109913120290403588626091230207493641310354260937721563734379439584,87771813330991151293499849782894957205972628583083225935368542026723500307952388707392103265448601057,91052689418165669180058603123571389254002382729423044590007197936338429806751452592227373030983181794,91599502099361422161151728680350794595340675087146347699113640587940918056551296573033251325238945251,93239940142948681104431105350689010619355552160316257026432968542748382805950828515450886208006235620,93786752824144434085524230907468415960693844518039560135539411194350871055750672496256764502261999077,96520816230123198990989858691365442667385306306656075681071624452363312304749892400286155973540816358,100895317679689222839734863145600685398091645168442500553923165665183218303148644246733182327586924007,103082568404472234764107365372718306763444814599335712990348936271593171302348020169956695504609977832,2532094848953179389109076890589483941204220544374159168777604714333305398009341495114023266198955456512518939515612669417,11403541418212291050413483697720476239385659016749599379318150128677979467975440628395272139240527365113514450020829685111933413015791099,20179921358421075913750103347371424358301833538140481021,908408510400597489786884093670710495277903512192743165850060432895]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 95330337952547019941958708631326209543036064731123202461509404881486241719314079855249868930754375821375093689830904730029229169274124375390532636516056389087240082104088977543436786008153921223457037260204938067330419927923844058237641277498688801033821288648245784529817164030556482373382447674132318940833553475210306512407138263515861406620420358821412161841369430427900488745156496717306284297990754942503509398718631071883702880662287821082053054535913801147941232599318485092071207377440574661333648258034529628177416684140800073943447303234167213300988052128037284491143405675147709739510414761083141641328995913919402384615367264609568923984361230578219183584250092185860623662783594140880912728919055999208364451383454985551662897102278543966187336296765387762997681389385093109426736222777530384300839136023784428529332512607045126259009782544320871409392590754200804653591863994065351061761672461026876141603305823865541574630153509480243067725205521359202587917693898530973954830717382755475361858336371143662624213643332358158069090383127639597211342243543499050577531817989286737329917569465140325798773903403216152891146014386338128148884483292787097612299276249556209484798925321827567952856029669280009916253350555981401770208430786698915194331246754509584802972600583031642640287880685289381687294389669984370913934620587880591534329844622116545583712102443837272045398345093818103381608725601116783160822142179538162526573594952474118673704943361553597737751859712971548757680203933768759671787102387487176055436054440097314257268036450357269483092442152634277374129406030540759765852284940059747012917235239506508025098175269385778725882999640140630138438976375674640582169112914768599580463089596399711945594899135783426208138076972266432728595089418724353099826640493526021778255467194831333374967792842790855674678932032799478200715111115685244769572227998631571543641823719735086697322275322016091829225756302987169299909965047566989572331192201204433363130798479687380137754141094899442416284133321944304166788005268105645044104304211798835001303951309458540593510917768617323501340881913211122839038864927929596123878604028280147435080413011454571958687986563698381842767581270281170744045217843281963065591540777314383300666125318762481110157362216096875823038397079127288638319323445679704884719392259534809566454418941602949971615643139319888309191063890192780237644929383093620926965154445296884880560081652865871072457041528983631710310349365549140060083595371820056952846903103195569174888827407847945307288148601203523977000549465867858485247943841120827600428028961334326179845507677523571175682122740702279137492515123421244247781929894828914870829946095394501827167376145513712085131714338776822136527542627754213836234082789020757883504969534716198513814825900012117094183901839300244716651504852584106816)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5566400987311455616157939597100830525013864409757426984451,4605853699018879322664500961017409174390596571127678826628892020064326823857940213384332695423116798884685322,4722653366777495269352516043917138961931,285803329829580036330057194135986021902,368880972378460000182699468181652743696,36348613544294089912403003083105809,762066648955171190977232247574597041625821810086480019411094930797724018195,93025709043856541784096087352655903781962034615150857289458502345008660,765282060652823877484439810898990277411622791256042770268833559833711690719919579780658748670828579234452375010299157945375706946059100148049433,4626778406756814727425548806627634540879634668481241256684561411390706537452864662567207007028559073507960140790181445560067794537,127867697082421102926749514413052044472510946076691116866352524061259890734829950581370191839994201902539712117,37731410423488597046948521711109150528404601480092982822039294260801762619599761435324260766861760168891546445462,309093609491354905897104112620786613916530828170673718429096145734294188593199955846699155020097953110810925138552475,6269163193574815852385203169169740185306428493870062703064285933331747710124653218519704558727022557811961117391623454563329169360455509745877493414,127867697080233852201966502488679542245393324711337947435459308701830845466614161174801150484204649413651572392,4605853699018879322664500961017409174390596571127678973748463943278887430972283620638052336908357122608178858,1047492174452153019849677242358553961011166818330464323735228384100833603261358503915647088679883504087727406687917,6364974125912620489627895811819523151232320597949885842719034780720965869479598,309095563882535847914253162230059831792901471811486307365810539209857044988243751685076913679507109021339767082690227,37731392075499668725846259055546140833286564964515332478725514203601940819402730018125818694709941218658037638838,683416276525939834728083749275175823235669902045515463406762621565491239880510880829012233417302375850815884733032123,362234832399535420818180432880251020988,309093609491354905897104112620786613916530828170673718429096023203501896616580457089070909464227754374871178576766655,90989004138862774146880756368002474927861647124162,6364974125737375899777744689536061088259145326357440468382884513728458970474181,37731153502362659411267591872654615956607767110677946755549183233616941309772417630607931167924619236555553351370,93025709042450470995369470861556686951163517337943929669898558614120139,1263281690100344780853673752223233410836172,4605853699018879322664500961017409174390596571127678973748463943323488921369344866921123773453653845620139727,2532094848953179389109076890589483941204220544374711510701405218596032187359258518689777853855110424237092155010236655312,2532094848953179389109076890589483941204220544374711510701404816763438413378570426926696995797239412976476492749269477073,2532094848953179389109076890589483941204220544374159344041944034234454127443980394005802499294610668459255739977004328658,309093609491354905897104112620786613916530828170673718429096023203501897241061212344506442596797419939933291949434579,2532094848953179389109076890589483941204220544374159276617391382960408453497709789967056056209569983918494546835219261140,2532094848953179389109076890589483941204220544374711510714570862188805523917607604319074100727322944792593858724936918741,309093609491354905897104112620786613916530828170741151210274763414863694513429128388788275098844614077207332918503126,309093609491354905897104112620786613916530828170673718429095361087595606812055716714496493633331578784726584020543191,309093609491354905897104112620786613916530828170741151206658686819888502076515604583668797647026594510154257429276376,309093609491354905897104112620786613916530828170741151206658686819886309690227912454587476830771075851266523859625689,309093609491354905897104112620786613916530828170673734884945237104123480419452279763898365845854440452588665246426842,2532094848953179389109076890589483941204220544374159303577338050160088106203184231681726332952975012416960667549698205403,37731153502362659411267591872654615956607767110677944345142116832341961264594837136853875882516193658905336850141,4605853699018879322664500961017409174390596571127679169907893174023431096127674384185272654568059960748517086,309093609491354905897104112620786613916530828170673748048981695673771817525368601924294256766034571923023953251116768,309093609491354905897104112620786613916530828170741151210274714372011769459304021902746826459636024573011398806841057,8151566181466953185988814562,129115360329519701829065800980096379768304277430798661797665772389886376779422086316960281932886110276025427683,2532094848953179389109076890589483941204220544374159168777604713573106783948410006939984144409735067285028722275071928036,2532094848953179389109076890589483941204220544374159236177471382209904884676879212663099950291816512863950142274638292709,15913070617227907441461874176627676289869589570720768230995837376212885331906999184462007243616873252759270,298786750894780988029791363946512774867257763559,547204605563700181110692641332111080,35988366817675165291961529195751734796986089,7991968493083681950412154602,20455296766310064798166141157770165574088420718125623020,24665990914441919475595630612341086096374736621,562238000368515542317443964967945455858227120498984273670397115969656451612524846219177831096032560260846,83424838409510625056552093953333213232215831079679107209887166766359939340394107919314699774169989866003808495344,83124224958915574403382240436944178092711743713418842266436633522003816585179438038551346302376739472015720818418,81320544255345270484363119338609967255687219515857252605733434055867080053891418753971225471617237108087194756852,81921771156535371790702826371388037534695394248377782492634500544579325564320758515497932415203737896063370110709,81921826240823302645020920845010283877893439081606704295364805528493089498195015180332220766238320704711156672247,84176427120286182543794822217928047424174094328558691371243804861164010162305039286057371804687698659621814249209,659893331653958006471756153374193219076381561923212584101534869242,8153984328254087623691052795,309093609491354905897104112620786613916530828170741157792694359396843139938987604491067098846930136113277619304244988,20586999986358139114640066216470395189292146155352860413,309093609491354905897104112620786613916530828170673718429096023098726843031951657263430267499720298577093353885771518,129115362570084663028663641009178348671917663564451597568903256205014623407971359671122020769808941080813610752,15761152383273612589500133125719147261296298932780524063250865898388417545829757316196722743856431601133313,37731153502362659411267591872654615956607767110677944144176739688850697962917198170536259017706494997793037461251,7562678109189880977342836911332732136146200546217339757434122140755717,37731153502362659411267591872654615956607767110681239171175985063632069845864843569903379025927309444802259560198,37731153502362659411267591872654615956607767110686175684406577980943153038355905302952766595182014818096246793991,4605853699018879322664500961017409174390596571128482687969879977404890651995038405349240054678505289483921160,1057713141914084214807509496135294203984931368809351714049343160625036595191388804581488425095851579737260316272394,298786750894781799326175510013329732759993558795,1057713141914084214807590983542226420345821812501475066937635300566257042209586859485030323065756077355908158564108,1057713031772384742057452261915781155754305788783313332415123701211744315311990731234847258650841201711299942262543,315253780853143405268729794751928862440714779590891596399535660729518711840111796693626787535767066013508453693237008,37731153502362659411267591872654615956607767110686175684651789252526808927956634494077364567634130766659399558929,5405885669839953320052634752518516642848021385258709365658413164504850,4605853699018879322664500961017409174390596571128683555225412351189333397256581050674555330052728138588333843,2463368102207657816707847702323382995808726762497812,1057713141914082027556784713123369831482704251187986360879912267412600169420782394628489225719928356224083293218581,2497274244606489872300572214562888058848692632921878,37731153502362659411267591872654615956607767110686175684651810207903820168083189659575177919993151754748070831895,38633434255163028212179010130451467420963995884704181003300614545009279385226536289967461998137740443549945669400,2532094848953179389109076890589483941204220544374711510701405218473417576119987452790137961226643854131050691096146454297,37731153502362659411267591872654615956607767110677944345142122834365237778869437917564471855947943112377861515034,4605853699018879322664500961017409174390596571127679169907893906826076216179438661899904960802205382436038427,37731153502362659411267591872654615956607767110677947759885460897678115979495079721140084993375914880284974229277,1057713141914084215274846295793830838814077884508818229519621120705349499380504755757938305605470251020255848671006,6182240287238176822066848377061094224134838252225823812594214972791886432020255,2532094848953179389109076890589483941204220544374159101374447036998724626226567763792536982062140490196828392411216586528,37731153502362659411267591872654615956607767110677944144176775606715472268630882831288543596834422250155295221537,37731153502362659411267591872654615956607767110681239171176014996647193304736073483090235262202831395027066922788,8497326630183288091520713353376417124987940493243314584585272944162343496239971170054378068618458883669946053572011813,37731153502362659411267591872654615956607767110686175684406577980943108436866837794309953780873647491382272698150,570245947289008705936319754983740438403754413343420965230708962459388423797230399570824983292140153990658068377893777122109223,69610099752506976422153936971271936977040868391431574835842177172710662478420131908349345727171857589263542597415268886312,37731153502362659411267591872654615956607767110677944345142116832341961264596166689397925017758673375719216752425,68034283009175400758395864777618634588738595654582045074569688590382957318871263629154381189482400203660615193255282321194,4393111183798237950678789511711037695787,4045161443811389366288392283275792618725831711592389334891828362025813527025397610191441436762902654999476077267081340717,309093609491354905897104112620786613916530828170741151210274395600954224017834326785561263856242678554196335912920878,121299117040483270621615911127878025191793851360734515815842641156603314348502619314201213484187514736895698735,8664785607639999755382395810863002110190750250283833545405238390885709808164174224773190698489669396720213084365498161,564773726060055179751028287152653125240672134359077737182564354420329851676385829210435981988851880919986904356403363591595826,5568285396541668152612947978138523044163136115452261287641833971141790870388381437302217913074280761722543863891958540083,37731153502362659411267591872654615956607767110677947760204246910769366344858304746522581461264242008882296235829,8581055893112037538608555969401274048603478575763163744975303482062828092055361668683650936570248885366327320170833719,1359072559234311272195345909245373594561468597919301734634727229,1037271427273618583141234674008915441996426310282288344725276006796383822066184842736581189637987329432893331187523,6242849656808628424788094320666683649657864268027816076133555316687230470301508,2967419107278430314271948121839390065534789,309093609491354905897104112620786613916530828170673748048981695658814445820953064882340422400199101397284939662206791,10750244246116578343970461430548399188575758154,1886785701436805253140359714742377100372783029606072754260616155215983536074289138804126806069479581517,8497326629944699270282463009188468869267684129813424660928868326234968766216551412219925188836814680296105827526354783,51141429817434962173162842917040039322893004867754982878507885507080093315224414049,1886793711388189956553168696073774966583872487952651830678541271391398403527877881018424219874820728691,6242849656916481376698996500832931866180951891145570996222680316062474705151860,232516524942014562894104977917889945748465694151791764659535804218522915153784,1897364678613983846537010591381513545589969378737509170187502009011244694491735934,109478932124239123687034596447478268451062132796759971270666111,24264604741408547612135159996686886344465262468,777064022445336756870630784755119385952034834532132588425245148978415249285,65442646013431767814490816620424,2532120709826934099187672953627439446809326031165641808694945567033151818586185706469408683860785945222698377125046626187,309093609491354905897104112620786613916530828170673734885146202445362261895060628866395110809204287214277533412468621,37731153502362659411267591872654615956607767110677947759909992800415509274181980973812287384932228901417403918222,24621389425378386561449685057130706970190391184,70296009876373811516281290501335237006159696492651837317941389671889195799765245457017908394522122511682201515668073981847,32453588691065453448841339924096921,169926008853499457991324122216112557640458032738411417295309144613614670263258577243037685581506522843401651045039800375734019995,8581055893112037538608555969401274048603478575763163744975303482062828092055535893255514457063542133165332385495099292,11419032455900392726435509867974470083201476509,38633434255168496739537429738300897943296786893092629483255399821414185225170350681870909791511916604917618419615,265865153430275555696502343445772347297,37731153502362659411267591872654615956607767110681239170734614371221616119356185941482410222046293691484032051106,66314155801088675528019800074148,70296009876373811516281290501335237006159696492651837398839333638656372170634413601133680528855734945535672891084151826341,37212198332400407052087534963524634992027561,37731392077745429208544954557565682529560531331871727565386805766564260887592016970739009922662894127145409423274,4605853699018879322664500961017409174390596571127678728537195284009027590032478829318272877026415640397850539,309093609491354905897104112620786613916530828170727671235333882236797899967139911830901807090622649550489123060557740,739539308398181341434892095556969389226247239194971481551006944629293688749,2532094848953179389109076890589483941204220544374159344033714101016249800529901653943942059443760644619801181972489938864,8581055893112037538608555969401274048603478575763163744975303678222257322889135538552070411809824388564934959671912369,2967419107278430314271948193896984103462834,1037271427273618583141316161415847658357316753974411697613568146737604269084382897640123087607891827051541173479348,8497327532225483433092994400588192432975906635405457935945392677170787726010905087479515735611501997173016051421652984,570311661274027583858998592221547706857293671843845765841119122496798720958632304627173305321724362247270946117987980957296638,309093609491354905897104112620786613916530828170741151210274395600962628678099595486431794063209761964058362375153663]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 92059685609423660675068230208021772927036884866478709260597076468793909190105095159789802928324070471124671723624990837427229379054781748979363639465513009754863275975221749363718554545661550366726646503434980888341500878285028066092506573705450368868413892864368978615063782297718731368119962372286645398437880617801066818230037487799160370755812813781632236338604960499201483034857288502400037984355522496226443973026109423283289072256453983009172261795515467431594622889008131061111265158963958571980001808454617436477215868146344223248999290396147831831795947032089037606319661734055505884565202954430901477192625000966129266694085146522948162082323570622826755100144431926875955014319238210842185519636558357509667758761268329921730927964469982891594365701287217539835275839285145113549884140654359458193455127156930027365329425634570181258585509642361882250321705485339759539312984648151721374189428280091489471053463442625124801422739403401674081655436193284588525457762092255229058859328128917394542230592739972704473304058879199641661082414048413900008404225398946112979253885723227407020375465226000872875457716247078077940996154769397249869528778476301370517503982420411284620638720596388271857301892883752188955397780265340451465833190813463489353741210830229757022940557087351851943069206796185964474069698448071800997150990152733973164872395084375348820455589056730053559414947706421752980915443405848777663893963845409137764086119697456431906770128131827308510878544297585114335453050958124652961727288479006956864296048519751154591277406802721019530459465835142644084001825947451104954996190934479607806239140949977008092304460283447467970526984289065748867023750058025640834176090261804562305805634484914179181401181663563407140630076144857043234869114672675193793938620498469514027541052518827907236099307935525476353755755636832601126281287685163379013424038310325677658861693393473687714840475725538982127974458248903352079792770235334960870427396671693614736995613353943159836805725269232207342500544722659871046341244858079667031991467449233814648278006749583233083119149374836165780866717749103735328815390692047097892447904380177112723780366457744627949574385511905284091815007816052325839020509943396693855082182285998977513720677541157064905066316669720499887259494096711888451484261121198321129039974994004033664555063866913422950511693469607213583792398534118543203686744730267538621053878413793715884650312943076674523269476426884142603149598259392207387478819274534747915680063896432950716268432483522296211850361508398991804422702793641580003871516962436508700290100090887229672802502199528699134319267752254393559284847709164592085530746711078196922249075354385293702359411581688572286362239364879876384904229328034026587922143408487215256302024874563877093430459976251791615790113078592439755435209641993009331558936426447270553041860928847628825383894877617009193552607864753179434730874231461484964280431569496242528982134180580912341034125989018371468916918405941963137800418195910074479531798059045093937887922639587145979240790141486246656341079724980662144348052128790122634185555548187852669084293690599622165956677351352395176840045186505709181669078415615180208325398899277717448671284884511075148414999729853530673333309002491566304797851136430310036101947736576217820654133631150292603928808283825782094961432045302973455348902595503398560136768187732415660083399029936623462767430688703421642405077137630111191366145061642548842684)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2532094848953179389109076890589483941204220544374711510701404013269884381877280796318568705354691962478805354001519978744,126620047274611877073439801413084064946649530746272277645228405590616643790665007483700750577280170346485491978,4717485366536226930207754909998598238654138234206649154444086446926023493380564838606893459263181790669204501652628276110617061650,37731153502362659411267591872654615956607767110686175684651804219766057957626480514210155315865749117009479706899,90302754430474327164834718828866921083924683028474259468867037709838621,15608849740805521903182227050640493050384027038968567894877666639522879698589506371910823074313962317261088,126620047274611176113058089026908973844634718984994272696461192518815741717037975478537733701048728589474834724,126620047274611176113052120662301080922552391464463993879521433584667190053073970780313576105330234187908753713,90988825716566302899356279462981420495062837602610,93547211823567016050057723370925050792959122975030,11419293827322253796378348774783564058076653895,69610099752506976422153936971271936977040868391431574822358911222837444650121332817419276827943629640289377466842322413897,2967432401262328450003216431404924345887050,8581055893112037538608555969401274048603478575763163735100267220360027282032371835861371552314837660397467180223015243,309093609491354905897104112620786613916530828170673734884945237086170029867783107014538568150856507863912870985181518,2532094848953179389109076890589483941204220544374711510701404013269884374568702146669941124218358934485685961683286206800,90988825716566301276723872910188818424355716442505,167142680144275,126620033835595910365031104336554271955107317393252718113900921075626076284505806629363074871334769364513696184,126620033835595910446524479633378525767633337037135885222980621230221711480739163689670187339475509313418668504,8497326630348404310651333592497667785160024212388497754050698339288039313438544092659519330982942936603997585948125662,198775642025283938792643362795644309401563206953442,4671455130719544945467324546117399865906623490591509059584430470245558164482038211390736925308114446544824514058219389303222544895]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 40461062753647645379295523487444884587546308308342996130127036498923263023043487330643003174812985457379994115366290648023585250937219914956764032855331653503609236253993823248015164473100133157543317472492261470535680696052322901924770490662046127778407045386750702261836372284397682441896546805653339951152144252387649393060667660324326658222160493275881379703520749141788999886891077502518824052533323434248954750908156066018040764919625836552870070046011964994753840270617473458981271960256765879770575909016273537503717635089031429449191126239722107006499929339501694286405949942548179419315200072681927924560895191423393332477750923238110286265249313929345974149951186072960222564694793673967396884821611501446034233413511404522746031577529408005647095917177571143892650873340397674976300043621937303920139294328286704949087621367100186387928763027482619158791360067097193359255468521432660436539789508408316778151618794663351316767602976462892127485916803276864143046722156501446534030406283584135488656544597636008054379927674351839878731113895813850142897400147260906481314245389418945410503254193123076184756754723998827859330225561135965648744422504993909536078631608531986766375106319359582459417231285358786142630006965087248521807134514885931333248320929855233201607271392937504083882022195654933006639930215852342519237079692218945226918248538141407940670658839906985705320042545627534763593172946350865885050334027539311429445795840928897467293951775712234663122229066756480859142850731051142151778359762458871356380297818373904291935614720074141651499669672394345018469673418600539948111438579987366752406819382234936305580641354173104525797616398166676464260347980064842803316416332923512122537595032348612589172857510451794275839455368742891534044953099161281857493850665615488001917392169683555422987723202708709994696121567251301039147226102739140965159591656650155835055998266056198459054415913427913600832439530688652226070032220565395477522300743921149230786869248708473380207158062048219194747608978776041292865965114785840050553891045848902691550293426112066869373728266417063615331170741533632670784955975647364232604575134784955711748583957117066386543784689316577942288876714237546475691580384656598937487683057654124958904118588955487596598413012124185405261637435288116031771638381938557881777877070577561956811385467010508097142937057112939537968349084141112573829115093392049446324851893682965053837180039641491509046019031094016030124463689389944269330433570180638676902897005347277810539325623963309945884954529597359632922991740150900880418181200154799028241412329960992608397509554905650689565867598433618976501678890240272609357992001011280691943334208222049538802248164512866693614354288453864627114010152552150466770236273806236086201480811528797259934137370232771101451028607547948542968732008237873985467748429222081008059944441756437963063912041836)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15456547099071766401981335978583285150769936205231044691638296029739503289181411275492169750242109637634739,36348613544293647082458842728540997,309093609491354905897104112620786613916530828170741151210274640827193046655144654978404974221892543035419516723112786,15456547098337431226811271474733054059042333660609995387067050735685788876550895744405246986306510848633785,126620033829580236577445360299661401471379666333167031634029785328083203919005144584414288142803929493365959638,15456547098337431216864320975561838839471755145156611726505198310099749605882743018943587476224544702835672,126620033829580236528552517431802583772952618149122963410704033275821247031447859891205408917061402152811998181,172366123185158821966095469460286673109549575721047078345498595461526886542030923371081340314357435057499220790494416322803191850417264148065560931327]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9386318174225407687303771241717005322938755765161442852166547110409789155236502862336834096660290002537165367635696748624133020554648171672744254828639028209001740841130288402754861210534032707037591641363954240797908256512326340281390288620563296949024354282543787361317475001838773606163548327535608179971854991978049944735582164030469980111771923284083332879985237457758169854689174187520229846262845070198840032196714716052656375452821420515083152103512661130973435918297211348006714751707870534935254164421583405957868812184148367523045565084540752036299674683735927575723986119399823486078056047651137438052684271830116530775697963063438420335244303972880367795959746861025306975054870691450355256207585802160910375051329209284243451194831784303256833043672587128433425402427430997905230436297294875510075420229092646661150815438578050013138904248130979097167687283550608943094897355203700061250840995779047869164498215357320568193093483960622544606713220102499536614064394368350196194498831880065690059025912813838312154632286566771094788965545233390142577653477356584912181920796025855479312793708597863478238390620789779622584377812872579933179441317200579955887933230178740778290330866381324933294573249632211685874330376194755870698870560309845284916555276189198853514410413299790083165351823213503964102317343348055447505599885607219531097730464558557471384971998974503030311013613926285710713435848054891691046992600923979171314766457089684625240646217622708077037969418361477965395494069941962416826589714064783916636066462346680761241692347037101054681448487531145100922899194287913372434961231893918373002498808271772548602092652843571474483956248536715896301176895623233833265444176939244514498577461209740059714218266434138783831495605214071929779414218533825622824374838199675676196820372168763828884720712613307327120325130809726978367996890024735618143434654208733568324400689393060901299877770077885818130876924745866045275221577006570018722117784704502822464056676267149366005592958408218746109796117652221863818489067044270903381304011411027411413541431531276566095902485789516811487011025372803628133709186850047309638811153956076664999935935115183857527333661630183563314025563962508648041007129849498149656403014383285481490195009245011941654147907608474059419391614184902047166852555056377533227812993954363172265122158171402086037306270624740872366002474303803160836443888371920301821436189074168310544410857897013607936337159166546978171673044192698273913535231537562431265021119388074988002855023127182173378263826845843300155425372097557634577163334315781601251692579775143319034256140715157442412414566439613878653498370103120783869847585757791469314441882647233064155681055530074516296048472777155775831580276108702882508437075654451036872331839813346383203120373451238447184)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [170157816947942488159970876605941984304,2532094848953179389109076890589483941204220544374159236177471381866566011645819316450395235667848083109480528286889126962,15761152383540700610509449048216682574369890467785615414119176754044663631950802599049453969009525248863421,562238000368564435160311823785643882906411164567354724986894770379394498559266416267379027601194441878756,27720756748836802586297431846159025111588982641034751306561599479759351014,4451598675946265712007151805738636127463,20185906207759859336706614080573980029398409527607536872,562238000368592953663980506590851641146048895861609445538194532975283496368361168564607499884127380942057,15156421302885605452649623709965667306203454648527168688827868841166305365706258968851783776705455719558378,562238000602236906077593391713669824715227752177890767354890089116081748077230179869830618036850189774059,4605853699019246478035838196231957266555161360883979239783595032180494326778737260574282946015019705286372589,14703992864965689002117020369290841562022882258085769482778071042728063264761986334561534573313324751105269,2341259670679056222939583355142869825826039,776974380583175769015837974796882457062883950971366035305860609744715230457,562238000368515542317443964967945455858227120498984270677241762775860959393450833133402849169854758497534,4697647403548034971321278637543642000207223324937138725685259184827259245403059157945516367543334160318967183,37731153502362659411267591872654615956607767110686175684651789252526808884400491528197241244322181015393068494227,4605853699018879322664500961017409174390596571127678973748463943724902334942896083468766702361324352727788950,11419293827322253796378348774783564058076622248,38483127529865502485063914598757515265697573477885040440813643242104104911516043072109566284747893459451430153661,11403663430573084479795408579733838579779281261368376981573411934044460717782204402008674624116053896963001234897822048279002873638006247,20011045221079471293395507925825796362215199154401397641363385188768268813588690412252896281285255541247586160252726730715954535365568538574171635,298187006419083943684423482120820393131099006822484417175429909279680391547994919900002815866822823651893679039885539374247629566515457535]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 40978061410943946062838998634295273140384647503940250920588434051192115330929767993173081593491635538369782484082593049105285418285151811624954264898142754098748537218682829325419335142586104080279314385674436685229416275672871878269564202902865064773338418667897633380610421279377685596851947359058083910189556921941913547155286277860967439893429949996927018423951631496000219280882614711116504290464476039060627747216789738931794052609970083306440781579150691827089455408310213333647525822004810164241533848014098613906634483130501092793350605898344133852890606574475812552883413830581058880815563034743601405281460074170935529741680460272980056264910845068896413096062167542926727502893056912968652817842382671336814644405906934324843356865864565323831518274024136826611141497745846354781013159174373344916461268354872175639280328483429056470293179536702481986422659729503386431196302678292518430022227122158220196115380476918901253124555552104810502193147716319015837891207826600414549469536783908435821963109769573750508676768716349144605303827243082723025716648149385384523099495533683875524541690163610044469613092810792491653745109794310208254792982677387548482269720266477037114644549949067924770129089182451195292722608019525916349564887623268325910740887647983968170312697226769795455083020266530310747595062814823954104232542090870480095456146926533283020519993283270184320778736309955317829626953486129761564240352630404370761752820126978342231569930759669847244318616007653805636209638530997535056523456790812377106734659825747645215209727941766827207481894750528579530370668791329229036385861695432668764602498942541600137396271950961010868132515185408923666994752076558695151051919178300960592909711364003887383051712678091484548670419709618069851111930657367448811100558186387096776116035215567773984306675199125127767199212274883904043964761734428883271214351461199734563419349600258242892656919361417477466259868036126655504740687211164943646724489846785728091708492923540376673482958293787370190580713465045867789180068220965265115472075199466823166714955944501289394789830788727313527623954934301357625863097882292723353695303163044251521115784216734778138141932525788031424590418579516093435798087677277364071554830293379228243723888072839095367399206827737393250443061301646909899382840442908658708272959287634728709350021630375110490387084838526332609267995551163051626179115780584630556756607175821404887562110774969727161618606616335359459421537960622744211761827750438351857012518692880687139308237407012766294137660588861364023490070248350485739929837797697984990854350591505060125867019016376923009123800755976924227858420706269676696471771032283543137040860212270836261418051576526375714567215589286515624378705242799681978560211791187701272367783805002661577257525635884983719012302467635898739673260113009564645457182163404232599402126236500528115544)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8377999072797828053197919800399921176705168493076923784496444524136215077429788048637037398568928]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 481 s15 11776 (Replay.Compact.unpack 481 11776 55092566460912326830492844861744608005810438922748881434348032652846132513860428152661941738714415468375065457852887863350872599490818174887832172116209480294474666331472195587510376529738564210655797084839160539026263611823329899987024169391770284470689039225135972924151317262130182952272450709177752908593048652225336192229032706158694150520899098402368362562445147809154034810194307191608891028081956828949799171817529656370011521985074784345413143624235296362087504804589944143986864660680455856232921620963573501693280431565678491635578586564413935894424978053298002848537938677300353434940257052224133367441080220752609478310519428762666718887711541465991151328920047865677339484007618236242526504950292619579932373230506077405622552117820633368250740208656448284450109926978725238678301917816363717858662211825212859678728214548117301022089388603681760683628348911752596065940621750806731682666953757855781429923664887694542694684875135064325369655468923239856939209754795972232589320806089650685764797316534329641388067079687418091993437184285685257276554735182840336917104212790326310600433549783782897377586134767366973113745663276435839409544046604826038881289907483585183155109660495596854334650326363957525699128590194636557342562428535884196054442117544595663195296287504016813029759977709712192665670654356336508513109859808422511646493850437310249539448030852782231502263635691541963642430018070820613845417574175427879167524772017273799755679556175095232628824776648253082500435232455825356496214806819631475864168383744416877503747986188790412793456232530341437350822575370110062372098492033144132990952827730112476956163790160679200517659961821803168825345151567394390260496841105807830627045048234050658062456784363972568374584757708863778562128385991954444829166438300924998471453017752892757524611677112841653820751419201767395657363127369299882981683434297856730484853760298313862292128998908438269884522761966045111862817782660037979318032536774934213135307387306836495618649799943319660051048890094534831187385244359395260416001704065178946321632184789704828609687088677759730242408664638544364048669889906246259702723869692017462307754814545743945031970901302779757363013726920686913233165043215628165051069993189877138282854982135328976033157870149497832211001542459595038147008125863195194552169813007979387454536500252973890578192502681622903067228978253558526401270712204778413536159843861828840541594689489232779722943932870055398542122836688623136505628765025179814340785920493220521752509571910875121647640319156996263223673489056416877588684341980026841803737959322286266393936456717969861896773482199997160858104788)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212204891123100187547590190185048491892937242787406938728 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12256
  rw [show get s16 12256 = 3618503004345755866212204891123100187547590190185048491892937242787406938728 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212204891123100187547590190185048491892937242787406938728)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212204891123100187547590190185048491892937242787406938728 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212204891123100187547590190185048491892937242787406938728 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b49,b51,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have result := Reuse27.last (plus l z d) (Reuse27.link hp orient incl fit)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b49 b51 b61 b65 b67 b72 b76 b77 b78 b79 b86 b90 b102 b113 b125
