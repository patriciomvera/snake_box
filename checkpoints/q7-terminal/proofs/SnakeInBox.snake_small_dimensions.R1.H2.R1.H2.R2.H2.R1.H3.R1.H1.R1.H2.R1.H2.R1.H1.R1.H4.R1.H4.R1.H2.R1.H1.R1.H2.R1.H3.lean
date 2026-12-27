import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 39729766433) (leaf 466329117457))) (.fork (leaf 37934023614467) (.fork (leaf 4407807) (leaf 70926889590849)))) (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (leaf 72022508068867) (.fork (leaf 130303738880045) (leaf 141304224768221)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 16404059292234702979) (leaf 139104396091565))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 462973264647) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632))) (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 434381398715))))) :=
  ⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183602189) (.fork (leaf 66526963769369) (leaf 4522455))) (.fork (leaf 87421576536091) (.fork (leaf 56318661) (leaf 689)))) (.fork (.fork (leaf 787387293610796814962434359326) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 53332555800657) (leaf 43219853397))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 38118957065)))) (.fork (.fork (leaf 99509627953189) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 125909316427875))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 137997098901563))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 452503003883) (leaf 123709890928797))) (.fork (.fork (leaf 52828443) (leaf 53328528793625)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))))) :=
  ⟨⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 1163737994057491022557568614486) (leaf 70926621089857))) (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 44535523155985))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 69827243663423))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 40133852209159) (leaf 132503030833321))) (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4563499) (leaf 54696447))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 72020360486915) (leaf 97318390046765))) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (leaf 53330676293657) (.fork (leaf 114912723574861) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 62125695672337) (leaf 56367819))) (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 96214717030447))) (.fork (.fork (leaf 70927023808577) (leaf 15976165094388424707)) (.fork (leaf 70925010280529) (leaf 43756789853))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 137996964618299)))) (.fork (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 138003407790235))) (.fork (leaf 112706183635021) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 35738356211743))))) :=
  ⟨⟨⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 4587973) (leaf 55614063)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))) (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096))) (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 120407060602907)))) (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 4538767))) (.fork (.fork (leaf 54663675) (leaf 58384665)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(endC h 11 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))) (.fork (leaf 623) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 461496689413) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 444985893593)) (.fork (leaf 100617059377319) (leaf 58203051))))) :=
  ⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457201197817) (.fork (leaf 4522423) (leaf 647))) (.fork (leaf 55528894341157) (.fork (leaf 4587981) (leaf 136905641205941)))) (.fork (.fork (leaf 57662313) (.fork (leaf 40133852274697) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 464852542219) (leaf 99515801968661))))) :=
  ⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (leaf 140204578660475) (.fork (leaf 117111747322053) (leaf 50601672770)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (leaf 139103322218653) (.fork (leaf 53008689) (leaf 53330676293663))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189))) (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (leaf 53332690018391) (.fork (leaf 4489725) (leaf 96214716899371)))) (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 53823291506) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 130303739076653))) (.fork (.fork (leaf 4588027) (leaf 52212482138)) (.fork (leaf 631) (leaf 437334549187))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (leaf 62127843385361) (.fork (leaf 58399683) (leaf 70927023611969))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 53959077)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 4538827) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 48856629288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 121506572230797) (leaf 48934106505241)) (.fork (leaf 4432411) (leaf 70926889525345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 123709622493385) (leaf 69826572574767))) (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 4424165)))) (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 139103053652125) (leaf 114912724033613)) (.fork (leaf 1064700371365736244199323451438) (leaf 66526426767385))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 4506061))) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 57645927) (leaf 68725718556749)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (leaf 139103322218701) (.fork (leaf 35736342749201) (leaf 4522397)))) (.fork (.fork (leaf 57088803) (.fork (leaf 70926620958785) (leaf 67627146567723))) (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 69823350956063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 53332555767885) (leaf 136904298930377))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 46843117578)))) (.fork (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 72022507970563))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 629) (.fork (leaf 110512261111943) (leaf 53330676293649))) (.fork (leaf 4456879) (.fork (leaf 123709622509769) (leaf 16228362279233740827)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 452368769771)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257376845) (.fork (leaf 53332287332425) (leaf 70926889394241))) (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 132506789159081)))) (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 4456865))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 69827243728959) (leaf 455590388467)))) (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 67626341195803))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 21 42 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 56630151028807) (leaf 55433817))) (.fork (leaf 41877512257) (.fork (leaf 35736342700049) (leaf 121510062301261)))) (.fork (.fork (leaf 57269049) (.fork (leaf 35737416605713) (leaf 56351433))) (.fork (.fork (leaf 54335955) (leaf 4506063)) (.fork (leaf 62128917192781) (leaf 96218610196615))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 4522391))) (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 136905641074869)))) (.fork (.fork (leaf 472369652513) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 127008828055651) (leaf 55024167)) (.fork (leaf 4309291) (leaf 137997233119291))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (leaf 125907840344261) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 681) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 4522493) (.fork (leaf 55777923) (leaf 53746059)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 68725987057741))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 141304224768245)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)) (.fork (leaf 16512158879041675419) (leaf 56498907))))) :=
  ⟨⟨⟨(monoC true 22 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 131403384971311) (leaf 70926889590897)) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (leaf 112711552966797) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (leaf 470624609051) (.fork (leaf 13745036271623) (leaf 136904298930389)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 56335047))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 1 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 43354087511) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 139104933028021))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 4243755))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 140204578791547))))) :=
  ⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 452637237995))) (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))) (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 48933972287513))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 136905775325399) (leaf 70926084087873))) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 70925010329689))) (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)))) (.fork (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))))) :=
  ⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 42280214599) (leaf 53332555735117))) (.fork (leaf 136904298930391) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 478275953455) (leaf 48934106603545))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 441898509007)))) (.fork (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 140203773255855) (leaf 88521223397525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 6 (by decide)),⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 47830836387863) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))))) :=
  ⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 66526963769429))) (.fork (.fork (leaf 85216110796819) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 118209782145159))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 140202833862863) (leaf 4489713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 4538849) (leaf 123709085556937))) (.fork (leaf 58384671) (.fork (leaf 72019286745091) (leaf 4555237)))) (.fork (.fork (leaf 625) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (leaf 53332287299657) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 14 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260159) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 70927023808609)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 4571575) (leaf 649))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)) (.fork (leaf 34636696870927) (leaf 4407755))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183602251) (.fork (leaf 56875785) (leaf 46734412161093))) (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (leaf 58384737) (.fork (leaf 72018481422339) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 68727732084829)) (.fork (leaf 125908377215173) (leaf 117110136348821))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 121510330736797) (leaf 112707257475149))) (.fork (leaf 12644987756547) (.fork (leaf 53332287234073) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 46173003905))) (.fork (.fork (leaf 443777786579) (leaf 123710025113807)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66524279119897) (leaf 53762445))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 99509896421429) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 89619258433539))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 70926889590881) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))) (.fork (leaf 473711993635) (.fork (leaf 585) (leaf 109410601984131)))) (.fork (.fork (leaf 112705378295877) (.fork (leaf 56924943) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(incC true 18 37 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 9 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 39729766433) (leaf 466329117457))) (.fork (leaf 37934023614467) (.fork (leaf 4407807) (leaf 70926889590849)))) (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (leaf 72022508068867) (.fork (leaf 130303738880045) (leaf 141304224768221)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632))) (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 434381398715))))) (.fork (.fork (.fork (leaf 112706183602189) (.fork (leaf 66526963769369) (leaf 4522455))) (.fork (leaf 87421576536091) (.fork (leaf 56318661) (leaf 689)))) (.fork (.fork (leaf 787387293610796814962434359326) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 53332555800657) (leaf 43219853397))) (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 38118957065)))) (.fork (.fork (leaf 99509627953189) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 125909316427875))))) (.fork (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 137997098901563))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 139105066770555) (leaf 124807926014083)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 452503003883) (leaf 123709890928797))) (.fork (.fork (leaf 52828443) (leaf 53328528793625)) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 1163737994057491022557568614486) (leaf 70926621089857))) (.fork (leaf 85218258280467) (.fork (leaf 460020114175) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 44535523155985))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 40133852209159) (leaf 132503030833321))) (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4563499) (leaf 54696447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 72020360486915) (leaf 97318390046765))) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (leaf 53330676293657) (.fork (leaf 114912723574861) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 62125695672337) (leaf 56367819))) (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 96214717030447))) (.fork (.fork (leaf 70927023808577) (leaf 15976165094388424707)) (.fork (leaf 70925010280529) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 137996964618299)))) (.fork (.fork (leaf 4424185) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 841863304062557166928214507540)) (.fork (leaf 139105067229307) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 138003407790235))) (.fork (leaf 112706183635021) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 136905372803241))) (.fork (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)) (.fork (leaf 44964896879) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 4587973) (leaf 55614063)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))) (.fork (leaf 4424177) (.fork (leaf 57465681) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096))) (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 120407060602907)))) (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 4538767))) (.fork (.fork (leaf 54663675) (leaf 58384665)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))) (.fork (leaf 623) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 461496689413) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 444985893593)) (.fork (leaf 100617059377319) (leaf 58203051))))) (.fork (.fork (.fork (leaf 457201197817) (.fork (leaf 4522423) (leaf 647))) (.fork (leaf 55528894341157) (.fork (leaf 4587981) (leaf 136905641205941)))) (.fork (.fork (leaf 57662313) (.fork (leaf 40133852274697) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 464852542219) (leaf 99515801968661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (leaf 140204578660475) (.fork (leaf 117111747322053) (leaf 50601672770)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (leaf 139103322218653) (.fork (leaf 53008689) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189))) (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 124805644050563) (leaf 58022805))) (.fork (leaf 53332690018391) (.fork (leaf 4489725) (leaf 96214716899371)))) (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 53823291506) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 130303739076653))) (.fork (.fork (leaf 4588027) (leaf 52212482138)) (.fork (leaf 631) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))) (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))) (.fork (leaf 62127843385361) (.fork (leaf 58399683) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 53959077)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 4538827) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 48856629288)))))) (.fork (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 101716973494325) (leaf 593))) (.fork (.fork (leaf 121506572230797) (leaf 48934106505241)) (.fork (leaf 4432411) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 52883652708) (leaf 455456154355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 123709622493385) (leaf 69826572574767))) (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 4424165)))) (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 139103053652125) (leaf 114912724033613)) (.fork (leaf 1064700371365736244199323451438) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 4506061))) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 57645927) (leaf 68725718556749)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 55253571))) (.fork (leaf 139103322218701) (.fork (leaf 35736342749201) (leaf 4522397)))) (.fork (.fork (leaf 57088803) (.fork (leaf 70926620958785) (leaf 67627146567723))) (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 35737953542169)) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 53332555767885) (leaf 136904298930377))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 46843117578)))) (.fork (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 72022507970563))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))))) (.fork (.fork (.fork (leaf 629) (.fork (leaf 110512261111943) (leaf 53330676293649))) (.fork (leaf 4456879) (.fork (leaf 123709622509769) (leaf 16228362279233740827)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 56892171))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 452368769771)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)))))) (.fork (.fork (.fork (.fork (leaf 112707257376845) (.fork (leaf 53332287332425) (leaf 70926889394241))) (.fork (leaf 85218258313243) (.fork (leaf 15935627749403353115) (leaf 132506789159081)))) (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 4456865))))) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493))) (.fork (leaf 4473301) (.fork (leaf 69827243728959) (leaf 455590388467)))) (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 4268551))))) (.fork (.fork (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 56630151028807) (leaf 55433817))) (.fork (leaf 41877512257) (.fork (leaf 35736342700049) (leaf 121510062301261)))) (.fork (.fork (leaf 57269049) (.fork (leaf 35737416605713) (leaf 56351433))) (.fork (.fork (leaf 54335955) (leaf 4506063)) (.fork (leaf 62128917192781) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 4522391))) (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 136905641074869)))) (.fork (.fork (leaf 472369652513) (.fork (leaf 132507191861423) (leaf 48185458718))) (.fork (.fork (leaf 127008828055651) (leaf 55024167)) (.fork (leaf 4309291) (leaf 137997233119291))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (leaf 125907840344261) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 4522493) (.fork (leaf 55777923) (leaf 53746059)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 68725987057741))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227))))) (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920))) (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 141304224768245)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)) (.fork (leaf 16512158879041675419) (leaf 56498907)))))) (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 131403384971311) (leaf 70926889590897)) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (leaf 112711552966797) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (leaf 470624609051) (.fork (leaf 13745036271623) (leaf 136904298930389)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))))) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 56335047)))))) (.fork (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 43354087511) (leaf 29140078338053)) (.fork (leaf 4538829) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 4243755))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 140204578791547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 452637237995))) (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176))) (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 136905775325399) (leaf 70926084087873))) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))))) (.fork (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 70925010329689))) (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)))) (.fork (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 42280214599) (leaf 53332555735117))) (.fork (leaf 136904298930391) (.fork (leaf 16223858129850556443) (leaf 138004750229731)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 478275953455) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 132506789388489))) (.fork (leaf 55974555) (.fork (leaf 43891023967) (leaf 441898509007)))) (.fork (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 140203773255855) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 47830836387863) (leaf 881482221023039860632889884708))) (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (leaf 35736342749209) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 66526963769429))) (.fork (.fork (leaf 85216110796819) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (leaf 57990033) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 118209782145159))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 140202833862863) (leaf 4489713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 4538849) (leaf 123709085556937))) (.fork (leaf 58384671) (.fork (leaf 72019286745091) (leaf 4555237)))) (.fork (.fork (leaf 625) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (leaf 53332287299657) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 4260159) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 70927023808609)))) (.fork (.fork (leaf 457335431929) (.fork (leaf 4571575) (leaf 649))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)) (.fork (leaf 34636696870927) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 112706183602251) (.fork (leaf 56875785) (leaf 46734412161093))) (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (leaf 58384737) (.fork (leaf 72018481422339) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 68727732084829)) (.fork (leaf 125908377215173) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 121510330736797) (leaf 112707257475149))) (.fork (leaf 12644987756547) (.fork (leaf 53332287234073) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 46173003905))) (.fork (.fork (leaf 443777786579) (leaf 123710025113807)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66524279119897) (leaf 53762445))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 99509896421429) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 89619258433539)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 70926889590881) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))) (.fork (leaf 473711993635) (.fork (leaf 585) (leaf 109410601984131)))) (.fork (.fork (leaf 112705378295877) (.fork (leaf 56924943) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,105960926560810311716918,955101107435453978611777,35857699053635020676893603502570330621317195,127596536630518583378,116292382422731106390099,8451416384296620163979120726,8448998237527640862274719832,8448998237509485726276882521,2520761214370643857659362973193361171407852240965742,8451416384296690532723298416,559878120757257931113495510918467728,8212023098997335974059544745,8151540208415268605921169578,3822993396831870252159535780011,4476647504438383016675815592108,36775956653,38386765998,40534511791,41071448240,43219194033,49125494962,51273240755,51810177204,52884050101,53420986550,53957922999,54494859448,55568732345,56105668794,57179541691,57716478140,58253414589,59327287486,59864223935,60401160384,62548906177,64159715522,64696651971,66307461316,66844397765,68992143558,170744811719,1901354979529,1907260625098,8451390126077147916300030174,127989809984170758368,70363060031578063471875343061226,15624128417435898,15575371702440187,1038482444534174224814334,8451416384314775299976958244,303476245283290184458277195,4390452808966030393701401638669801066830,1761687081298,146312696147,170726461780,162674381141,145238757718,147384996183,34167442295173537261249508619067484918094795099,162678575452,133426352477,121467850038112489822,121467608145554379108,117432083801528930665,121503834853592469873,244597424051107799771622916636940865907,252573684006177816238196290913606439284,35857699053635020676893602926109578317894006,36707420013154838631074700506050555673678206,8153984033592630577723019649,567244319581955947308330195986780571,281815158975264327168581929053797487004,148461097373,146850484638,145775432095,150606221728,1840079802785,4511460428695014610265973698532470788529,959924146214113622600290739,4448938840780566692109169149322136228279,4463560348734200766711111026985220018616,89162127092199144606650601701643293897115918668222,43812342201985809133755960339599807,15324652449206723,1797660381638,1803565961671,133426549193,15320253865824714,1031704150026294503215565,69236481321630906087779769586128,1798198038994,1798735696344,311057201673539447808240220712296157658,126769088193474859492,122729011869162672613,133427401190,1846523040231,1852427899369,121503641340619854314,66797251107861371433813862617582,1834710438383,306806014093868873628156406454549713856738529778,15478992077165045,1028742545615871454319096,1025495918658898573234681,1022249291701925692150266,15223485031092731,14682453367886333,8451718616184010128357429759]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 320625202400076560668483895180142346367302023738928567315203021160446008077891414536389052761951975522535744930204093920954648733162891326628349630946218631791686593659298205795755182489858437281780627025545162562295827722825984786185526495670788809994333521659785484223527818436832563535819807774380168532430042672221480647940112803463596753110548420457186254009407037651824468962490011733288085723471568801066385593983278317990465774177799556143073025582543011088925710329553157001511227027515696099343142336932061369248305796913610159849671041845498805157765119447232821546992347757051775861055917204305144110183221743444966033765198539198078605786996645178591256087635103555459457752960998951277240796645991148267816287532027420923635885478773349456353960531519613755831035827184934350843008750741670092212177916827998771775772811467707369877005172818086820771707517182326487032439037925327956409629960908855032868250657648612045265200192207457157525667070985904242850049038463629430162100999381206646953439298980673567570530865491531055639993830752019492850930356360073491430367863311341898276878137016194199007177739779353946947304399964464076252760272343981528866378936012157963421613534701553667335613033551981979347618174617130553947764954980843702155913007036619690616368191582897791282036092768065555224522301169366869355770862262266776680592634062581312516265158646949544071154180538260524775593830257054108095426686417409308566653291939110797972144438096355168886763793562375359889485774930514471057317955567212240820166213972119817121540235304326091376331393129266639949939841737245777008602830686019523738804403355931924976506189182141317589035947383179430628345047308780209560990490418010245515140520439778435455443923001690857188540070584086165777031065775265722457184408580348021632458256641402873881940970284418238689088384007602829467391816547411698653040478575511020046687431740731410074335152556185812816240910730279407794331811419708553198472059819618985030688550473308240907687946331022537154729413426353665750047314784772706904761309786497795776647622864230826989808222903577527083073784030996206197961703919842215082913447861203475679283046641183422775030797787391231211936706651836274181660891595298000819653996734414567303718923191871917522491843366281827224258790300333556214622984870394534461827652504764601919189157657099686848429822441757723393954045232405371922803455638419745798989800266884283448041949550934487885336362507369124998468176730215261906930136370358480640023886838798382038329326234324911346362535799465561594786364526058078555092246940122148988389704921516854256577670154616880140146238646914658039205725914670556197675536446132213329384442176289138160166127893911915269549087305690032940103813803990134471281870874850588566912647286523959305455772562106017925940917349276879387838579951857944927334299277964848419979820197835273839401135282821582565055707511211768098894342118162391169782886607365842458836473165397191734939848087982329770026638783611149611468793073907715610430035528704537426990621149221007302290007808622685300583048228827581938739036171633124559433516544983227025006904856913757509424440443552222116540474901604203309804197605765996232885377197892880160596895669494433391483510928939848175142)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [121467801659600867840,15421421283807746,148459786760,123125328636371276297,15131114779873802,119089606531404501517,64907355517322089671424339678335502,126764729727234609679,38682501290526603175637321275183071092642325,730416145139295392617681729139864373028979547398476314,70581075010332554258768285504030,147386044971,244597423605448176703030321461914473016,28558890617733658046795812816556606,148458738239,147386438208,122296565148254540356,127161046494980149840,1051739115552189626389073,8536051226968805609590755926,8398524109233535368553402967,8345329897430965788102201944,36097637999316504259295951920954007879783001,126372767029025149530,8371927150906203168004215387,36576764876537156110263493694867359483925084,305740289611161949215212099532488086111,38682441475266792854423040603865357403099753,8451413137669663191098036863,1041729071504341245629060,121503834854666343046,126764681347112178311,123918058929422537353,4971874301383395579727426818698,8451413137669733559842214539,68800059097207241285037682954898,88066000728069408861265608118170708138271052141211,69235813985132034476676201386654,20402606754,1870148244131,69235813985132070505473220350629,69907439983678096490954147074727,70581075010332608579074835452587,123763724972,70581073804653415921418541830829,225985960004830868458990729612585734830,15623750214062769,145237971641,14981562944295610,120674974606304744124,69235813991036703948119510979265,4692738435204877347167925724912848835266,135576195781,69235815202176403069772645077703,69235818830280045900932190638794,549169008486529847832570688017601237,14590089022247638,303082401606292808860307489078749958872,15623756119839449,54762345178,186099059372704534510309371665287582428,329669233399475295934678516137870136034,25962128096455789640779783696323300,285804709538530755002259443106014761701,36696154805728213050867357940807056681439975,1045270882404120682926827,127596536656289436397,249914985150582943811691784691282252527,37561895626732384739211792467493757958066946,127596536630517535495,36707047164702020962172350988170147037025033,1038482426519775446143756,2504646386298111504377845128535401736278800,69927249525980883532012458185490,2635308834400125780231226743732519950226196,7962950732034438240679072534,25962128085574719376470774232421155,36997412994932236559293698757727014,1798197318439,314843287451682364179987028236702886542369755954,1791754801972,300707217414871662475856439030086955863816377147,1051739561584473791107900,301819652241779611036573086726936753138586194766,576495316749756603471949587488772943,4646336825053666954309271387596708221776,1864239780692,8451390411280832438460289891,64578777929998067599364373713766,94535470996944893688172662026522354586398214559959504111215709244625781,37484250259842012524943799266415482,1845984662399,1038482372476579113145220,1845986104198,300704261041667853362485869232092063812408152981,301819674035807022539834598100551240577794020278,6261905102591012545533927298811033519979698239921554619252606752484156256654267,1857798706108,786912949281940227369199465408709590829665443302839151764456966204308952026,48325364397931741302659967988749451143594474107632304329755159738823335810191954923,4615764905906974142465186883879851627501,19850890574570967168959163834206651718879371480061285361,49642682155016096818200940983415510711358494445903630530601549688192420381873771519]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 803866808478297627349184434765370093619779761345045549784862561030958100504971531150506428692064978573009811676084324268595375748186452907536413830773187616511302200100795901257684689675347714554251103173346720611557750311658923936080008046198513461648604270984675099446654327486678020923152576587050551436674681413844767715038756623490369945364948264094046311084178045973520176736133393186339552237820317104826477241854785929155245211980715573241290275114069789142647489935244444613141081494326728776981110655950858529625653764981608861188339482736894055015236034041142357048464441704032224816038256916871083974929219536444082156921461850132699485538673378161166295020475683757951801711544178657318166158923203001984937052380250690733709505486691725435162289912901074580890292772724979087057507687879043906306340515141866706881428881289811739658820393459702361334448334818814028651245684717977883280245586585646543320701975519552812783207475367324840102882922865589629864006229260231765474323848328928304823956983881787753100206321914671328061305434677260679170054879092436661352773299957048111961922097042825736172841743290366107934770125367415912789804355117843545704298387638588186909996413381004680000296795719612893247882189845244903605455512473866844581418640152798316909991461636587418438221432816869759639982363146012674511479847358743515261305465589634590813328064959550535581936612743082975005688345491202711130462740308494035042798731649646134361723027405507737022737246966717891442637158313421837187965425571970435050292484344418425258153959037341067708033815276489863141807205075294000871974592930142091516580489652494016724552192610128036223333081283421378170035299143729450984439805898138850585619763543966055171945039503626931191094803777331502317002071212824836539202021043089978251696670686899292827118622507025078899549002023783325611234218751502599521465901817794211798037751544232295025650341898805690091730903890937944089978112433062266374908422375829113869854677662754011989470525620006111633197345455918152313176763233732004832846673263705733684358792016202715765548545622245825959879282483922476173679753636209139076499294817428748782345984741315963408104976724575236109790559065273038381071371173104871717326936655362367710655240943718445800072451849901056270560493958229978109284528670969990222554639245684895695265449134839581995907608556804345569154124087089916760220498593830193639769353362100293565722331984180973988944633764920767926569917312236607590328377151665242123294479841030113114416529192238820414979068063437129092939735647694227963923008580484532084881772709336771630322830660685808629656832366015491608831611417278790748922326841385819949466998266641811298438530809042949475689820643465938881507127778021934515810331954378362711282486657553130166363588318576817285388624409822949393425204800377165451770505080427112329801581981524744192382484816182776219675367633209520950961037498761570279452546439046857950870598634206609521963844785964210396789153035176968371407775870118620378203496042363259894179299561754231107158301755057673206509648967090139673701207591502787360361806010926309781804523204589319895055176639341538557113427699147515693594473383418019438717252063200862)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8511596051210617370917580408872466557527867448101912904946812335934345954925753739986175489315918,730416145139295398599856786899428540779917382645847126,1031663868564554741027927,1031694024579704590013531,300707315805657300819532451725589772498274194524,2308641085631612934034811810755975228691552,4479511084683619757185956711708584154214,36843219267795362675362925625846749343093878,30506011840789485154589468643824761,212692057483966287548131021742082004092,8451637450077511537241461888,14836409692427393,69927251863552292394157164565635,3424327944299823943998243509508745945830225167213156359928854098318502,4159917395235073531051071968943795440325803,233962301564917945434110957298710516977,781951241554674109054258028170903110978615626195900585779837311527905826072,4203478855761973901354729131604803010041119,429928526649655623332703438936867838508500679230434605841212714045076871398579187914030,69453621983519533277166187602820277425963456970651743380493331624830183237417139333403156872146556408,120129773348918048888313,37801829257368411597789366450112910564824575]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7488942446995802356709754699353919866958904862702551843820184641195737964277766750968067669399143042969691942913434625299402746126400457706751364062682444546922318304455453492318796251027445703230665623323888205725309955152179625230499184295662248622974919535884711982295774323633824650874389597926142654570610804407668268108354073615832193420986253784220989257694705611677836591006260271836105782850629878537248833172097436739736482422236298075844106588769116355019892494444036218869633462956194256137954097513094540853325195985143903315248530497971150263974799620017096579038587888616341233865634828745335168981345301598284409360835625077125471902875289843207456163618466583548994833296176305645518936781440704566393673715441092171722666115843091237120768716791598239735790744068567882069980619278836058654645091823067154923649968793118000009769535237269405715350764737969743327083759612358520349257267589229158083414230064311725572747672781951421605989451449763539490307769009177347184133752493308960863402785881937412374001587816796470018071942408696707196122117766904217815453686760970586160999223470195410555496258172636534120360769802074374917213083673694902036326480942680641417984086482404849774646739015418387276676541746654563811680790255228304515050716031291034495333431623997787466526640957753617338477250617001718168529355588618961594343348331621597442944356689259228237086276472252634799841417292655680227055082486847884285122240804040145912316217792941881183693838401916980399474077885307996520805781601624175258147837873202493913623180578119252134267731339253441625118018963180347339846247164332300688715834815562093972378582562198114583289865295973604912172083219822857552176248265957202876583598770634435265341116638189521866382116382482140644399034831571606808126958922833695434110791779840914410533840289556552682202851115463178638470930497800010288976270379122137121861618424760711103154251239868841684992699640388874341546644264696078916502669582349027955661362180396763377438767544998393140650871442441016362127640446416333266194168957096850879992268954114602271506732763424859464608585423307128456442355425690847810122439124585144333220897427761756021709886911228732949772187106442846347519124497482039618321511695032417068182493065608925032902970235214353279042494570530910529918818647377992407685720398424832152346092159552692196104914313462045699529352766616518437809199873833608246845669404646812557764087996854762942992225173775891003233937791863303320165303607255778897714672390914427302324653784675762059476488326842878108071596036952147097033056991684229184676392390013925677022737283074476994016020189639138807927732650016315677033122283606937909261145762683079759078706118898805977152293718369675265725888359726491526671609852593284)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [69453621983519531516385349158299851899267175338782140377867140585906715290834923631579888390072538977,7879800040531506121725286245,36707069096963951413284253900986641662711654,128386078372599273320,8156659550091542019687159669,4510083328586672822262744274095032080247,4553947852447575046068569907084283451258,4583190868354843195272453662410451031932,15276268031678335,37572784662473795348920734756678379382871939,36843219267795303283255259598344668337510277,8345251977951424170941323149,8318655609919902329097787278,8292059241888380487254251407,8265462873856858645410715536,8238866505825336803567179665,14735224557115284,5358039045545741793034449819542,3169205088571114717585278277528,123161357585078851481,559878120757249813249022404493907873,4338039321449963725856814864290,4337971620718603565688125331363,294816913309916605468259178332957488240373372840,274454940333379726998607791,148459984819,123918058931033348021,4912455596463784758257938601910,303467979844908465599125435,8451637449356935600889206716,38682441475266792854423040459743572257478589,29857420400348812579478538015905726,30506536735829361033118351235913663,2069083619378608670623304015164262036445120,37970849813664483375029323816409025,36997363477330665144080504037939138,38433018487753313394195782588405443281426371,25962752096817538778953089885312964,25962742118342495460176383590799301,338973910638288843731364207213693212614,4912437462133768681051288770503,321692972949234104031969997296585807816,3307908780684086572792722692041,253902912001965149962775360427838609354,236621000826574076888484617188686305228,3644650234838908665829292251085,3486193907448908483640414967758,3486193907448872446047302981583,3644650234838872628229737813968,3644650234838908665822849800145,3307908780684086572791647115218,3723878398533908756916214699987,3367337155829698736967937300436,3486193907448908483642562451413,3486193907448908483642564024278,2773092081736095763897082582999,3486193907448908474844321945560,4120135278462438794663798773721,4991683760158784831759117457370,4991683760158820886948710455259,3723878398533908756920509667292,4516285765982939033117445461981,4516266421989107470946063882206,4516285765982939033116906624991,4654951976229964090230274463712,4753999269073784576075503769569,4753999269073820604872522733538,4635142516864261006841076127715,4991675297235325671585865275364,3723878398533872701730916669413,4338039321449963725853593114598,198068764628744099781425390340964423655,4753999269073820613668615755752,4753999269073820613670764812265,4912455596463820795857493039082,4912455596463820787054957565931,4912455596463820795851050588140,27585315112239720600590357585598445,8451637450077511537240414193,36217417392472674598435059782769990290216946,1762224019443,1774036621300,1810011363317,1810548299766,1834173503479,1881960847352,1894310385657,44785977091124784314196519618746362,44786076203709068153779755927017467,45435113311025921607346067968169980,44461557650050641426996599906441213,4736716539004507844794726368940751525886,578212002633638396551788109022763007]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 256256215329860926695123846094900218167827374610958038754715195732377436000195694075773120415325869418911159624346280835428871767998434875661274419833211797704254141700587383801916347071260807040267778508077257565385352123236623849757215564501186254923685777098654276192786578563522272593696268399004173441761120902670949117777625128735668541570726200120560700501651253349636512316962248715264688119689991386031199150666693182531493942047256282513461659618660270340474932635546789943947512740538724778386435271992458026569502943527250291135186862028715346596379372551958341451937383557060399291095005847930584238865991078996558923371805457597066229990443981736737337489243912661762484159428667446400230748496499918097301646405287777911207464553007666014031226077687747623669320402823457060234240884032103949642428710489194564008850461099705620352224480772758109651027339804413873559023763577789481339389675194085994495285137770795699812083054416649031959840267510006946142373076160244404723287656673600998595526353965421795999671646690079596060813926956200169603585373310943660211641690790089305071474459444305856138717161578498240076037535669850223685973802954967137017846749182056831726625531247789803467096272239006035018356589250273625774151492338233435573386638425289813162237476277851325462838805876456479019924756023097304594032649777004290248434618353108921589707482961183924891555226622157794937058395354407952755299775793288976746413524695712258767922758990964575617141530939803915667916493156225709669169398727799507334155190993737327814611058922090768781371869229127778009571409498024084108179990573781931363061256695169292687741252965259202779479120778844237545207301630121868029884158509232624145238463558132344984822366270865520773359396889108055265831061238898310883699902940586335149844496297641172334737829856996742943171797891624611130591560494804915489584346178438995170459179320036401608242674663176581778774776651963425153022157489652773153647162776844690030729506065791488281731478489928357143255626244192229531088195089839962492903189520756577149262784940418003273512041309975735269836989406495008241355165056108211914947759840657067633739314673293725868597014250425902919892928183358923622019978955789640457840272410424974786016306601646476244276335513606760215714379658040760138150105956403777354967525357086862085906376271455331869067131438828962424182933351420499001331489546306296979543779381820378642416497215655607830251454104017321859293292488616921776562777291985097302488625697591576256914533501004923362682221935426381870273633428878928445248317624416528772884536711413590695780775492829356958097264767815397021447897376205883405423675600391006227752292376887749725153486524566485120654081989021588518455961225788198853475092137558725400210255320160393997774072069439732771969019369361055077252277333039743206938841832402951203729879429828539505254006912208266070090431968924725409541457557304974025260408072586377405640465556142523333387539319813144531597010512457797254670224062558690125917783037482053865617899466986322192971302374938416867966281533934969345604963428249387228878821)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [42837697076396882880950791602771968,38803245693227757678421519636638503999543297,4736724327786593931330864671223300691970,5397653126802873961831221794820,44217990394058842542234905365321734,7883151592712914041070688265,145236924426,145238628363,359576944572955039761373216648038553613,150606682126,150605961231,5556109451831402637018309695505,45516064608692549449367529447626771,148459919380,148458936341,5476881289317138299424765745175,44867027501375695995801217406474265,148998232090,45029286778204909359192795416762396,125539552712201345054,126332283006326478879,69235813992955435547764557420578,123125328637445150756,20455298229640368679865954445956416496587741678627035176,36962998660951939142250800645802330245306411,124314472455802132524,558093268712135992523297119877666862,8615846824533484254498002992,118693294010553800753,119053577582696929331,123125280256248846389,36843219267795729181776880734129774940723257,36843219267795768795858137866298572786440253,554523564621892117937061686239762495,554523564621893003380777224298436673,124710789224084609094,125539504332078913608,4586521565243464228630873813984763254859,125539552713275217997,4586521565253371375722615702271308929107,127125013299914676312,127989761602974455897,119053577583770802267,119089610778836277341,120710959421247789150,7991968198422224904444123232,298652494482081362803187105698202739880629475427,120711007801370220646,543652193074331871110774166021544040,20179921359580834459419454614838309577411914239351822442,36472992052585609469737219363277668569782382,3049092192575986951805936803254530428999792,2940201835161286643497656928876364601333874,2967424424514961720574726897470906058250357,2989202495997901782236382872346539223783544,3021869603222311874728866834659988972083323,4476665639506340921022762555517,2308641085631612934034369088898206199453822,304413576891686011279253352534727825537,281815159004980933183323050765439998082,281815159004980933183323050757386934403,281811264752620426047860531181550573700,3941850147122770305940413683845,25962128096456232452716146101065863,25962752021863695240988312292726921,25962752021863695186934120842270859,25962752021862809743218582783793293,25962752021863695240988311486994575,25800473008111698387069222691641489,40729594281769365617581106337093779,40729594281769217737377141439010964,4021087981043735693349764667541,4912454387537766925862673225879,366884777219143264779677210175932831897,368214005214928180652581017236213176475,366887698529965036138594132706239289501,372204610513104699630209360947360667807,364229242538395204392786518585678600353,362232479233896059224513885464951625894,362235400544717830583430807995258083497,2836708798854573780420862062750483572136108,372866303200175386207744341947194382511,2880264941820453903744174012501749903202482,212681753306747125441132805437084670133,730414683503842707470013374334550686873569741094623415,730416145139295399929084812394907570286338637953079481,2415138503568797123300156375487968160852983867873471,294816733640826871212750469672263642575836125382,2447661063330048512720323292452462393105862191323344,2407469768303428076839559611747699690166747995936983,536331906920241960295551676934101208,8533844406189608695457749213,576495772311708179106422151288789214,166461458640625677775204177833597452694869131662953271105765,35977478446791191016032711364386313031751911,1051738321682768973371631,2554350861391875654152300898329884454935702467025144,7879800040531506121725286650,8151553195445514046972729596,995061853231101384694019,306725816185460810574775086749248808765686126854,4601143073197098295116248308012542859528,8615847119681389467405228299,317876188716927786579346616863273541070505810188,291121621600943313329662244648699140367,68344497162750221343874805242130,2463368503626515907643051145458570665205936173455636,21332309919940352018181517955319969715885819001523706138,29856974733472189069246165476153628,317876058045839865010221306329915910777189341469,37676168022460515825641877386671301433858334,8534839054684247048303483172,536169211882473992611026943523461414,1051739150345100408494376,36711272116292291327267335252883876903754029,28558900526089675608296515823442222,572681550304903623136531133438466360,70580908382810644895949970020667,4722649634814009722271933780220228704573,40242836246231324307301269732038974,40242836246231324307301269463537983,40242687687381390667784776989448513,559878120758468183801602772959041863,35977478446791191016032710265508003953350986,1393962083591657975272665940582864705296716,38944752140167004341403877785999694,212686864563100137711684613937781184847,559878120776602071095822210579634512,281816538684202956582497904739791149393,317876188716927786579340570610501642094374197587,8425041082045989695397927252,38133366595321380386980485113420118,2308629782568823617723482925987616550820183,8424816769656296485252340056,8478009210553350222332926299,1524523496734281910753966033175368958056798,1038482426519775445096801,2528409028618337052632728968512512714970431995615590,11725915898718660409305851618152077649559151890868306348601631676779,180786690887018713374651612783545031024,4601143073197098299838614790882188073338,4482691348861447499631096559309519952278,15503581737923242528071483872669552423768611288741859365817248954746024516131687885106190400308291181844895,558077341935084575824410840937568673,28485201925365824601913583285275698468185811122556294142382076615230901772872646861051939363234,367549959491002583521650454820613822883,2618784297996533137281967793783888211462485062151376332759995568616048855439840476133109393559977829114148678378062429017509277557499870943673,529029348126754341461529853692058042,528966688551307135570590763212446139,2601949158450512240550340812423609539413340391481354435772588396446652589003076019597207423468242968791957136718169576284766875375562657995229,2504638410930255651633488937574980466612705,38767637589206288652381109514208952019329889208986672036740490412503458977802759915141978293980445507777411795203431244646063301302782,4333295112612308054594441666222010505727]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 80543687722253487679940618794522724197618915350688916052585435491945242233498791739078324473106621699803934186477045489296382519788756028602600941946672849244583476416628043354474995497550291520380018162514404445615529678107037293737638599831139490373290895990003509276242313778564961334523503243259982389951711535700892095467045593570308091647808898817828879132464816560179758051251001729308344339953527967352249509067848942256714633123083878146899635485375635186559965588980081185888278896975272691128628227385621893466853269281688645654733644509035209277400391202947728879890296442750808839081253382864402701670313817197236361561399310438712615163151245731166391403697561762416771741605907202678510638157199251690847154380227375509326233228186506157759500346509069831661842395882955653789194656488295001627416204610994022747315604092328498925645353514508458341526320949088606918643762558084799935822222759388037218582702287634867102485136937536630263237176623406379731279276789996880114459514480786503489886040722710230939576094741187463039474522549871407239995417350829870433082830337510244886715023297108617712270546628671427764448820726313687115061516032962678875977324632832377048631851659973706970096813621737615800036902859757461151557131294038241137825171318054415179645600813590165595796184766325868126465739883371871312717483729374278811718739611635992948187347291738142338653494348680205462599016947384992255182090940982411646300572706889145784690277121936843248832531552082177973694126382277518077429687052291643845645757322841076203834534600115236427931631201858817663016567332874915867893453398853993365333313180880543309759297456136080118557142861610402077778217493769130551092842898438363220793633420149489813854555374860813153264106920755296563141101374911099396469983845719600520614979962501985652982120208926056413013873169611126355428451272126076492134603666408393211085595603073807528887832182571306679432844951859396983747415315260146063227609389882646302638759382220255357901236545747579156382928084386993805741480291939745082625562559638171933468091472987122520920486623224799199616534691207675245859776523955351760061418693979590777789494461173716759267365188353121780884920430992878296318496832153698218367045251992885418956114700970690498005958005864231328407201051498674111399253965054472968909773412019303749661441738754923178637765468982682754000293260164479037034122275455506235763650949932105863566581016938283815159858752499613553702489065393455131986058906465794228193111555830674498465188637704396974649139557711125316909963674042496900694061746293059143897023410134850144945789467319114306474876241358438812936617993597527517122635574057908038537292147271619216806930652715614450944162525910480563314913733750464480308786064212534737909508702488070402349040607063536218810314722647615805428212484800988136296955343328779292239886099932144124539817317292126435094926779043698883326838805555160623851469637738176879002575942667944320727144448900623980467691195693957480518131362555145623996021229261037377297553943960043375768557392381559258200091506138199969868163133357145356371893226333990202461065721125115213193778695912686222936765022955483308248389187833580670922693507483180966175234996420442638320387085581924122176548599588663911548475637324173864695162261502054133530430432487301349647460243611248288681451808141781658804617361275183304609009634410)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [124710547331526498821,4333295112612308054594441666222010505755,27292332852844251066308738319998826123236541613402630814757435697784079378462850825926895311411,36723439874639132944116151736528685927078452,36483881088327079470349624587129402717739574,37692564055630341990399714064117582786501179,29039353790676921153884069420787502889087525582096569148365223996177108428523647347259875629650,2504638410930206119524807686988434405169759,1041729107541934894619285,25962752021862366913267822138202775,1048517509358860717890200,576495772315336434556851234006440601,165382180722250952782516611217998242064680360006034920413853,38803245693227757678421519348375142498998942,8507248038050141200851737248,38803245693227757678420338630653635521321634,212686865177129277234371782578858367651,29856974723800044138110248872811172,4646863663891627600460940204167673256614,1948798044186421969654729086526187304283381838385439497133285411177011011646846002212567355300671232694,174235018351640168589523038835867598441484093300602265672375,37403100767231881279788628933221051,37731153479967126100937307998729789390691624419144145204176618022590228803226019081855240337947848492316245465961,19721992341941900603467062111014530974938957374063483755,8369173125208409307160058739,21268923138627950267276329494016416511377334763762228096,43893491694595940378911130672798622,69832011851405437120216579156478990553774994842135047997586517534505773441206020693583455709272029781168206568923506777067,169752217435575359617521009197235391345632799027521697389556,322800593162051757451647786115058931129638631277056505595156457327958712367001618919503216944318232717149776484855075383590757433321036799]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 619801166461466669878944339602791012594807256376175762807827745256411813479648127416934661963275421608541472199348715494116004236021100338376635234829780424133306122537758046371672379320886181882579594697462991966452210603466669832772012063098459897896053198886162042833490203656798506783685678642375693026839945290869652384733955684476353464603378643266526943997796190202846047530008766879715298349193810545430364069140018795412441687304499197264461169378721282784844599828794447322976674824166527246344277964294912653622285230935692479565837231104225258328976056983850237078374233382390615702501285392294634994343151829223458660687417410312516120481743486572108030799733547502378543296945422882908520147068082406221222664023887580345425314823362751669422033781380526697701922638368674256349753484253280667171038207146337665490779314930266404228595136486686190318987617967270517288739307654578269970456402737887084561782722784108242201467507361551499800720450984086227127986896964650924160416103247536860953236346283687573164711609548402629112138930380308876434382622544768089286398712613921945120580578045877342927358207356959187985058603823784441467599278377701609859124450481210437000010255410140809654521428423385819392946731851115484049045795140135009258945777680059303343327827855466960351819286733388911636315245711605283613413630151894393998010311457223206597556553071363094970714418825500803047875206884323913823853359925089573253190858612241998786302963313942505409406353404477895047271716173511230261774761272367399634777873035785466485269490871429524091360924391470396418492589024998522358971161775264183655781212836186609684791173532061823220240133640841976782349948638118770751104103586953689618122435592294808198496277755453704201568288062676169393157503334818826501664549409471958144810209002296720348141871024291587334576312294758094775791569614419644335290492505635028479972947528910004472280352199251466408003854122524753001241796359838578547586920195400120905641073366730142789115315062022215224818629485411435935500248201609560381889312882467846103429463959512843358410904550984050747163387647985704822149249558299214416000340957361978825253477446622271424861759378711905870333641765355185975781001886582756463939163998434905872762766498062077921872417194191267580246747536238865374933551589844283156033393901421361306868219891773942380471436644084267753511834005613143475101676817747920087392361049287444289698742199075691048423445729191900446002668203282322837416623619997667027609668357612740704296429023672966322841805814016393009729282668939696857461631562092732966829243062730670995137735164387182821494129072999221936355323437995884093708410718083531405011860990062734089462646298144928951582535969413507789703379025843051046594424274114301665461279242513053150405295283143767095423341456867978106699277462440005092270028)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1892800473958181191873205576791639642598508799794113164051341431656790972906594486592271167283152395280,169746464599756843490643116295097513834679084853662706670719,4605853696285049572868323730313694993980911183977556787619216067210590613051386455738976525212282041770548353,329669314529093158654852810641228864642,25962752021862366913267822138006660,308768000409546273563686321702556813418220592284,1040578065088464120997020815304375419443807309195368226381196020033740830586416975055193921412795880747745344068847,225978901399467791160198382917081767152,570911811031784087796875900380323060,38803245692984348953718776664379711219473655,570911811031785120832558426624695545,69839841772431674988751007911161318937090713685451854760605038909375097866439202093530067137405593642930637491047076306184,69839951359261408710896317062241597461516609063476700742628584140566128424852879070147080133333615041602263484481174347040,4736724327756878534389210805982197095719,118693197253530557736,11374735896390822939866802285159752443698978105,2513356829884439656089631496807677618883358725348668,24309206231140994860522144947677298678273252670,1040578065088464120997020815304375419443807309195368226381196020033739447874876464023751606465676340501251635649866,572063841103952019470074921274029035567604562789223275157483993440380786229415274620075935733604158351254421490707174734798231,572063841086708831558603688340934235163831667548142925694049450932515151221434326816288106554855571893709763820527212990406097,69832011851404886664868614299430448628397420354997915734136897874556232834371919786384894310010067487935706783966570847716,8524416261178747974850148895783866475924626774868525752606327444624757974414804126787705779674305479133399811159596523,440734064014000103834918273667634282227846007827148324703728244930602673058478410325279966300312003296894420865234571102900706779736978372537344452362932393920388341755583503871]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 563854253288705276237857198755127015295020669280331587775460736584656283045173366014238193990132166140876380553494223894084578706415897887389119468501463928111417181843672976374900347568415398487440444904797917857761810847786662152097581217092444103923314502507313332065120063849410926364758313700202112518916168923310863446843288549636537695041780617784126715375089682751687245188982979268946946706681679462373494246017751390417374944924500248206208569301589205205700177118962619768321405136637325402041663252957787232543255362044446259859789468482525735921071713146766800311453130626754327273881169697301022003264381095730295350577084377161112374106982050117713075586895584173426644618198288157525243518808611631786313389580026416087684502587069351554145476789208513366521345385598394808492924998585592840646356427038057833938284431689626622430356238454195318042703969472833006362324266718138163615456493554416223712114878083481936495810078861430038802889724772802882818478039562440590828540052678712435404673749962488935555903580090579197188135475550352114889735211022542958125489301317363917777275801956112697277902657838679585372647641139432160451615979616163480456001063573519349899704963520566999394908181001631886161199976707340739314960897119741458456871702994953286533955084574942967385235365142390936531772657604072035648337920193525078146095839825378320963477287565289124614102517254431280462414449062757961355618164757150529397808310437169475837120774931085459694123666851171667194123653583362191990469718107911245065625144341371090143954525663022268172397210444110498485945604710101107014815213902215959344416980731179464081845641574367397884164108294481623729016859989729814337797379279218170635457633843046090248351155778917822260509344189030369301564796759474297575532455317286376788575451721458382477748009588238884849982795727523509986895398128393193881745943135487909619433567174383509222144253581177249220517804986386522041169163872710133453316931610249440825760804892697453431048157399018930349477410234792236317862716321753325516288790111017611378907624998740490150412678887702094654869734787773711836576325884130932472710160989103652837619867526907347186174214503530401955085317615848120715737154438354425091523578246889230487203632739883672828994060485432834017520053902240050041658524346881867741144697441521510349788151798463342449597525635376284524359457186349074115075356319796199844391595091042602364908427450267376461349580900781217014189159832091880115220290571139005937072789230046677446313081626799175052907389443404318405873142169657198011189467834357405506597046715000390548854301997561019220834237824179439284882627996037201430475136055994554427909570770455658915302026131662474922681030872293811869126395773635536436244965033043743132448781494579587934389744807948157995073229748215675047955019673684661312515660934963041)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [570911751599765191739505286534176399,38803245692984348947671785824559403101494928,4736718648513749867438674265843366764183,69691377136631531492494957649560,2447661063330048514262043952546738483290726034415260,120638844651531345588,92449122890397352930794308476276169357866535067325,3021869602897763608088399082635996689440447,2967403818965572450595652318522077415841483,281812643986190080376190481306280533712,93181479624086525072266518985502425282892467150546,2314082280026759870725047651201911092256476,8615833542823565050775150302,536331471165348131841694912442375904,7879800040531506121725288161,20455294575261881710969113405625692109165008121061547751,86238410063006605020699875495496520459366093430530,69909260629505039908664060518156,29856974723800339592255804840255258,3169205088866370713557492834077,366887130226279150138436812913452687137,2706051673344568256187119982858911325822755,4736724327786591513478630894235364532004,165382048998206335135364971609241848020953882236957311737639,776974380583163516064207646244234272861131819867665297639952306935049592621,2480176932252467286236691975696430238927770573971306,3644650234838350151290476470128,4736722380605930410362078749169836007282,25962752060549764136457824438624115,1048517509090578806644596,766338759793916995195297696270913834044454679795048309,4736724327756878534389499069343697641334,40242836246230734317731287641005943,24309140885626566414948164072607541318466510712,6384875891277244156981713656727835928621003548347384292160110992598548686675833,8424813521750158885031616378,3049098840014228273622048099685781098831739,2983764625565408088637080175058881602232188,3005542697048348150298736149934514767765373,294861819739838462522136232408416837793989107582,786912895322540722665513704006300340646259269387811781058415502288715095936,6364974125912620489226136753884800679371703138897080898964075284474506996981633,307796251955655624590785868737170799366794747778,37572784662474458887204366086505833429835654,2521466896015284364934989143905531652415801546088329,38312214258677607993025849657743033727033226,570911811031785120832593610996785037,4736712725574765744552140082931889708943,68632568363622569633548315320671355856819234209129619228760823913376022805901283485183644454436839312,281811264752620426047860531155779755921,25962752089563983969351706162405266,29856974723800044570451421764788115,27585315107403574456169878897958804,34401264525766285732600836907081622,3169280052007283877461758484377,1892527067617565410896356617612698209530936571716697000592708938514791502104358452388250502751055880090,1904556946603871976480405379861845127040379003586609668993050676850046243599955019965979825224682676123,3644646609242095474844290686876,2521466940747445184735869475533181681845990113255333,720103990685608065203145267259458734266532534537128694729445775422680833958,2341312180540010392155246969108659447472040,1038482426398829167845289,2967430407258055703266674675349132964372394,15239647180803972210564558270028434262014528829434645648745941828381644937410071601067,3169281252668782003083959246764,291121621600943313329644225852143148973,38803245692984348947674147368148181741641646,4912455596463226243725028269999,29856974733472189069246165207654320,180786690877151461277913056612027244465,126764632968600559538,37159860451945310204281440874635188,2836708798854504455778662081439691494760374,3169243775968373949579543355319,317876188754146332789906385329441914867593813945,4912455596463262281318677258171,3451289536471531934941834009593263520082806209011437215999929552314301,126620033830674596165010104432864171391655834443902991536853311198185381955461466134863798692120447127887388613,1418091169582039409928548639903269593411019219286009037665968071,28558900521253972311823613499908041,11247115250914162647683780910465910650196895741791099633777140080589,8533844848983805534306934735,11355677373493124331369267107921610742769897862898799332989686620114,15960489665327367905016671636719186365214248076939050333975069400909789515292731270204621798492680298274771,129515864765901929197119457534168505051517428848380013302595054316833130062873651742795095336091590009888546777,15960489665594525176794566407054953491045954847055967074588327310455315164019168944193383122999992742158302,37731392075495020818064250262062470591687792228728140986098768721250758456006041798793784440712515964158074789858,2415138681985653728974851847546772098770814999044067,2415138681985653728974851847546772098770814999044068,394057793117409079121651452554106505145614316944446780167354032713783346449279872737211491485265835278283447786905595,1057562725062771719807247519880480255463521911244552240603204340182915439582263697429777229581722269762547909500924,3432042894066666027194764656283174798071056950421015290921360718178237242288307258068672511]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1067193289077265975630009897821219656220455687547561727946341519514782198376746498840845542070768542819962646962314123992600864798719840165064373850024824731367686208014919133742965267755931657926832852330840538113189835215240989491907373057465809253109708402892524669818127666896290802085286663978352728368461924787014502532748750198882411973828061244559329375390638113458371017329549768144972868250445034294873865874751348704557123559806002916637549291476146427815544241607448510058000288790404142963662849622669816135044225040422043052287515806891687328211410292574702613639788856434332349431225924683853053981864609514584440869083908620504803444847300062146228684846498265842233693375021403170886499496161630658256668562547967401350038523254934278767237601696648811769707750923956376075404749292188900623036888552791959783664481557867020655478166685895233162418275510563116751169096145103171030787172399250185091079687525254208227166359867975128768086709678372835016851029690777576493827252928223785367806850846597667026060898305868565808550605838785850982041338212420533902731939072811533960414927472005848323293371702678276986196874933482757385162313644001110788316636224043315226846627925140263593689894808387885357433349482835320902971629925301280749029705515921895559633200103852400419521804878638571351112359650930525372246789927884139044026963561269660416380592423097351774310854140746794848326089412406094591389815559201257286651632543304629264508799531972297037874307579839407119424343815203009189058027998436723913180067485362446323168666713545307272659678282632467810366275607165784918095576822694329801298069061772059480450343822463856621097522125507233797016319827410989096913699826193572375731862470028223255962935922838666560821271714257884349737626981227268039045503112349831012957115400313585379171590286625529613050849377706602477426696892679940763999232636340263533718173999168201164478497442643741144363251709783850911358572829634720001171124069686052102933115387634798111712503982699047951323396997747770266371311313723069769969752598413876693180003682963671883612326455734648986186312014509905428920388375766111291908588312241553957794739786687793050132060116794829925700528438846812800150844799451547199947607275173986947017399393911312862929673819247303299563103122524566885373428543360032483153504180815928124747631832918833139699965447933158242350621031403791656552100301500335641197795706961825942547650835372404107593054315079473620207294447510409180460859056836242071053814882623480852570059169747274162149566109201796733543752644799274681510467796534877120235688863802696172828572344083505138855277615161113547068144405247545446453443055306426248298804801108747443598310931210034086370572612200540610334895174350340664868914964332075784900545943565604677847538480189627016250697178573339616445378775974867280538513019067085187053438416159239075950609427984884402145534932524949560399642989223570974865899624130617104242629070563370620803861060701782291021145324891107447259205673140310461865240122544395464382303107231336109539637520665996999157253267115998927794683499092678275298907474102187091880747350519671939168082332586488869376266265446700199580287451786483357674800137127873036237392850843333218123454986541373081535346041810493479163086568812135349248606806513072153457373526810848572640098710089132)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [528966688551307135570590763212447750,15308265717127938869504422184791710490978902547015588062516162475619569246307964771276792583953109263425544,2415138681985653728974851847546772044710027284553748,1041729053478947349438490,25962752060549764136457824438820892,528966688551307135570590763212447773,10293784026563242088096260626775023852000740974526613946274418272509746633713114627450063523180576831686418462,2967427747260402916223941404964564476469280,745384844908838507618057089486756044506302605077618721,24309140885626566414948165253199162035877814306,2308629783948007657686096020698923003027491,44136910331282511389182649236365348,124561251510153916635406391069727790705223358829645836323008132707642705968843264469432574286515975026567651367,10000216203716512934610075552176356723578780655913073962436006901068220505573788572017101148382480743807426600,1017130215942051537081475230408483411376380443140420906522948735231734951355984694994162416008880119846669234839593,125405312754712075218980226537813692342099169665151697408132403000275516718248735202665030255120339797790531626,4605853704213833450206741956178836954704665106397013060688223201459396407354677916855727720304353049191751723,1017130215942052630706837621914445597627494001951103583107664181837953342647249488215647147982587912790149794209836,9926824248004830646238529283526689941473290576259688966476404058207838973538957058158860554682956721837678637,10147000115139877511353168089475690287789760815219843954355212586788983569643451599733582335781528787746922542,10000216203716512934610075552176356723578780655913073962436006901068220505573788572017101148382480743807426607,1027200766536982453019828553817101126776861066374252608831216207852437496299858834258683729620602032511848860983345,124546711080724644530874258171405434395540412225374330460431389554717611424359861614374371196118170655359344690,40242836246231324685605836648914996,200601983772383734989459049751810835769408929308725,1948301961099532214967855424404197554347442392204473917721566088978245303583942538430450088765143752775,40891863462119040783928672781082697,4605853694370971540655707113081920754019072240271637637562175350985614576779229668395379512736721388267741260,1037271317181203338882705426482046367329318080091877853236911396431259136024394372489255789682958716193185638490198,126620033829854377143216474961224483056486726431895553000268356534525717978057733760164032720911629686503743584,1037271372231894278185032913133238402791217553307159106271377825503867566766794820525610246299911357135730352693353,8497327532225501351051599347493085402949412843675770722709232777732851476769427282712596989201952819616161090691506283,921533980321584991876333529539630985231092614871946342776469299312,24309206231140994731761874490338397657021390962,38433018487753313394195782588405443281592435,15456547098370895647365292353665098029356289847643500122103070866025504317148077448975428126855119662850164,15456547098871517608909255654226431241739778624503508994530411358981842193981410197205265755766751401975925,126620033835322503955174004772155738624280779845278476577501393837105907621611202362672225882809136335810568315,562237999801143986896448622202382904543343779330033891303976483263718130804229618239993590855705028567165,536106255190535403727764223521038463,4333295112612308054594315580825606922368,25962752079892577304348280902131842,212686864563100137416446630164515627139,24309140885626566414948165253271219629915742340,4209276636240164724941923819654,1929710329938876613610689155473697772741940452041881612011947038823760703090747843083050226760447795336,42188659967862248089618601730744457,7989550346692917055403696266,183437992320896606463027765201249770146413596057745,4605900743229222279282689545385374869428226896582434848625814159683378625173103837640660010427658978216485078,4753999269073784558470430499031,1860308493750484888984931429446830354249820413748453926991431335753386509373382872,4605900739673638205889787902070154929683033940339816962275073529283518011501435401927365722679515802962600154,4450267176241380651409976687526680830192,28558900526089675536214732529705203,25962752089563983807204523095138599,30506011840789780194377462024151342,21073691125899001392705025197597674644060488593610620149587137480694920579778405431764580822663801666805505942619666509832514,4605900739673638205888793134106419941301682378707738473774419549682562774106558833799331266451783322452468169,4605900739673638205888793134106417227203613672959893524913410764890186068905575809950762103934248102616211966,536106096731792523559820195665125887]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2052564709872789773859856939812583003891464025724111431134218183082840130019113772240012442496962589755260324155401531376312177285268042800982260481327097041368363788284180469531879632331312674678386594174852376479309867996197361193248355270535516837957862772075386593436035550540585739374742424389371372987369525005284796755422177397860243283610256966138948672940025005412939310529248102331984870327958780280121538742263996441330135911568584144655896096712720547617350657282570856445641804318720074874364199968768231399761572039331815192565678334774466470657773569455004643896904947275315107689113935138682444953196382686770957476934172754047355038852201295173693825832344985839334240111912804666752406534729063661650637152366663661330812550999492146358232638219169911353142217413954206546623696947721475819585655621819869050352259278214389674730569901945449956097630741069875403269682518717722512069002756738583627660934508012750654942438583494113495070776215849797081502811946038342812086743062738576627669579900419190444112793591344406857584189418996567527465843505776389988831207109841095861942030157601955609081615515750425891358718044902213420332554961161771693472189455326625987686568161610790062449795672564010339775432288033782755842684142197342201376163041791327059693637246194861925552542718368183341372971212091265829705226458815534979196249189076661106034446318529932315029627652482474228262184134615877859648334216660353560230032848032460277962360291095011144292163267690971207866986054747836733201242716349453064133266834996094141705115533117820954563052317157590763803232155681765335533930252208630263977117207493856136741650474453101158487488019660600980783758246421388864380644999336932782349797039456739785759258548259467773779481271461882988244349063930713842249963697905057918906343936729180834855542972539899739791132137089621754090350906767905262179989510007265111173031832215132942014849590433202481799731725787778491672238839173441944111551233370978405449570981372671613480423398983861041256737244052194516789539519886172853936624032137640638442581353075969745164284392966233432661442674838812379670824369281286964589092968433660148559244229296407147016179397637515522745062997873311483481669097752241973278861850383620451238337311774851352149851015094637371847182459238544798041780268285570761858658188122635385508972922850786423781909158854339446428636046744316375956966095879375257018123910235073425816994739847259675191028199746164340547185668289085980571422557633427772178801791802789986022513476867483082414116142192715062685434016220480584418700770291941227160670262673784911070946786238450295066515295088332440658747138855231019875346969103094718092088959988686740521234429847453607183005136622880719772867664301561344598992312289501602955054946022727423292791876544450265333996728336472556419012889180665403016116853513551064503985334295951091620280129748299687560099540479133672632220987358932690879758323165252977673442950591103889365636965445560441320895437572375872382553712869796438)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [562243742635942163804784318128224759180128622187487002552906587510987772992882718274821638519591459201637,65839024979730712591233744188240025798303896973665582409256530070462261528841030091284003863017889199989190664807,223512041135625026305063094861683444951179942149569572015945826254780862172347871864355815189226189,1860289489543375249550264010579506116458013455817467917441357411792066122468139877,82973918217935186638595425823852781442887189739488989577127416373342246545354228418107540680232287820122224173932,1022704962391210325795100497101411427439299792051997051617703146462239941013487564872642306934,24621416663920423584484299976771252827415487443,10128652126213191835286911028054250964704737238233665838816738930303453721703370727890684308693924316033688532,2572472058109811042072245472081296183345222728311304546297492538934557896564935943172910028178554705072076593683134260207,8358188295563643190177159030334230084233395499031806075516747375779850529748658814736194012534284500526365822788150271]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1371731786178774898753710902613883745058616487472446060253101819605338823656358616259887273788156829791707971160423909718659692059084109284618646903698929591437383912243688710269004650117213776588459641324138822530199815308037486037923834204011975003004930808413374173779088474687864689716408447548620084181587581091913213765456486349100242393658816076222179662455901796993183688377279050407840755438843709556105571228310298964473164173634355053608408573551676247403671782199671033526553999314695002697737506005970036415275912757443308710725243615246105553820566725697061559739179043041313359698639837129687030356212479383236017184476918824477366845470358253528151312328680356786787229704093675548092177293882567986470498905144881956247466453861320918695148192664562718665081270785964112106431746537194522886279163656693591797662391802117202809079241403012727154406109418111518822146831198703884830978059329260580124749665890694714720983640019058783796278204251733859967516271587077397186589677936696625926466434938971904551046826087744233740391349849870888037480612609374315242617663657302181223000021335757257676436949186542746751768434373504351655572808118415563215648597386034908897576818513731525592960172045761035888104994528306391591642849497518155202400870754877326945037703151784866171889964665078326894870803294335834612266867542773186575676302294488061581832781500201883742682835032626692997785384307067063228658141002898876358176561763751164325319676034119419357287642037142611077327245453834618114464245182459998345218660364866349056276787823368258569277853235572485892980127076423461091292042037590417616757877387937359997750286617339776871652966003806130273887771238324843584236889156696129290854148767419082370686475111229084943672953122739868527853498641687748023451326098541966413625706440454436278994873577224520855067688450680408325448200886424527622786903278720871396517682665930606212194217224767518157717772814322305025985799353528665524146492934867715964346467926122345324196255673479520104659015351897512405323079766511973498805782530122637296255922022024273552697883692499932321011397193476325991597964628928712183532027100160881582507589422787689377364139812674284723987844277779703757279762511537959235696934120106567652119654731751584784716211961471290599184566792795480867688898402581033941260238762854642625429534148341714259358150786635264852962592525994321440301177170441140216138002618298145058434823213806451740281323054886621194731741571392104888825904191948610829138584475041363595443388451263328645706604597382497254974899522934069484180231866760128490411959758627804671716681308489022061570566789427413931711051764375665837937262270013874805110351119252101306919502538880362419919271290792060809910977414184924378041313345134210126144653207569564)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8589247504806682855256204348,38313243082525698025324901408893797280097344,38313243082525767351176027209803820805760065,38313239094111395236626066630860337257161794,38633434286525470610183462804728759440774075231766560530751077205841027529199919792564477969935438462560956949571,38313243082525767351178093281168873294505028,37731538859406444182640993354235504678430404420343782001932514649413478773939330695854347305117579906449001260102,68632568335100584337945393880414479607609820126554247672982833053417059037020750192596525859456787897,570911791224741243513593725497484731,125405263480327747307287594274083519836325050988950758245842635200515295514827569239124231875815487822433985980,8664785607639999759484225193897230507264528431273779217545874631692591323777650762102800624112142751553023729763198401,4605871622991989894434055887312303864915595895701282849586474960832513186844895662422875411514971654092596676,1256565432930083262707063064787349679345645387593649721095153028554944191626431613164577842834477638854085,528966688551307135570590763212449222,40242836246230734317731287372572103,68633102490751852346476023597278422303048087192554185586573230714490967119513131830174699390696007126,15456547098370895647365292353665098029356289847643500122103070866025504317148077448975428126855119662851543,14800301888879265323947916535384732229147235709371501874896875046610541337688333913577728759091723916912088,2308629783948007657686391240668293463549401,87771813330982696798495717462270880443902645050935088986894966900779033639973393738449192559908595162,91599502099352967666147596359726717833270691554998210750640065461996451388572301604090340619698939355,93239940142940226609426973030064933857285568628168120077959393416803916137971833546507975502466229724,96520816230114744495985726370741365905315322774507938732598049326418845636770897431343245268000810461,100895317679680768344730730824976608636021661636294363605449590539238751635169649277790271622046918110,103082568404463780269103233052094230001374831067187576041875361145648704634369025201013784799069971935,40891843652658051479112226904384993,1220729517055238395338143988298254570895699059637895328536753202939523521687549038038483802942131925001698,4676909069105394925903251599885962683876,126620040555651157005008900528959765965724798987690320589767800964827578366721538066688487423633501299599844837,15456547098604519229419141893927053528468584610178170929235829762738461993003632731482685687013881141110246,765282060652823877484439770545178166381691543619980927065204274278895098852487336435725539820035916225872180091098366617710591836903387300996587,2706085572309274689532806897112491807221232,38268722892465224343031867039519643932002619872255481509665928902542354523219000797872567277592413222090376847835689930517321292555763,28115397346136213041371114518194268464693090670662435470026587713088822195911922531000872969723,41525651522545154628968561816203080442173878206447447021416367530182354431]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 30484651250080937126377614073001978554227544319860722112495263792540925038401966950730074759225338986290320783339789280857472927318202541821412024298298351320946202980853911182034236702692745964265143729427511550626639760610034177794565313443211629587505112702464028021084299347017786250973297042794586769662565626895917289521337808682103998736208946426183114117382623175956134039947561150451482206121770857583606737285005982916369400112142421747165713741697055026377145881549443404415520292530653489786332694975770634574259155574162837644174630422508667501238854011700686356814708808526194714898571006764355919331832959930997838067492739944320763900510092039383288430103320294931437772774705447952212354324104776440903903325725181961546204375550509655941736331325076000221873161094951316838607309679428039114222610884566308849575775113751029504483751266843557144483396177266520235314509082950144467569113209402556300496938517466140206593712053360870009371374846747544691511646786594063292012795765503882481639125250624951129381645504586929848327025977846700631493301587531649096582123523282631918152435768341371844765218274261133680280602065792777843179268556450452071243843550013665201509857448354956781186970042065716300093984155643292687888568901327228892106717604197676710225895922734013752387819627558636855227182128761692986670654380880395830738096041483379433149625894527384719754355238930139550091352193725901559183812208614418229856572360434296600971612900249903347445271826798151428137443690339577356039830693896406981998524249586193774879931240200754732496062576452043791538862928668767729460958260427963781865428231833513243913659552116479027671206067645310508912764625677741889281420738690897208561634002681558112007114717036554711760130749894600125775222680513672583953398308226891601460665441630665980008046457449578081670088354238393614864571640955391257221512434221151050077126617720221933266618866517315730856330463559039995561404449029895473478165727155417483148383392991890418645508537472235060425280301657699118718159276834090124572664324025441436215648595606058636893749223603749078880754813452899095323435254060894636823692990885715087266981664171394016811187716520632324590500326178933035780952689123356168582793514409950393270133050623263336973599296981248629684499823918749648979000223853893537839496598420134964410340450827096801126543723812529917619740823640513240679649513706534905941670870569028822228338908420985128024461758237839055053139769335187656826796750025832900243712178825918669667514431417985453550222006395546957181433175708880694858396507848634953504226431047397212432013571567240588823130429323141956809641775203683744457896818190854613329696437664059895162697419559743131371028038274573798432291007535784624706514824301316361956339850937918227231822385283849492138327063663272418749654749197016132333039598071682210960157454774190674137152959093448511581041792276043649737426732536)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [39017343709795202259791793010675664619581942164085159527852057731651085917313696327939536179012642365835459886413370610042106959472189,1047492174452148371941895233564706025522746446806133467694137409083824029137919003132417710251386081936720347113024,4605882821715700783455108674523706707136986503928769096390934959300826012689850246317760026393937538799740483,8581055893111999462948005753362071761082338892235845372287289061710322504509220417440326403510177916807230140148983364,82372709718495544144921711097822699900196622798863127028823502215325346203015879417734098769990039708777790416456,15456547098370895647365292353665098029356289847643500122103070866025504317148077448975428126855119662851672,121280769051554782677967105392196559812226899970998035857135001804423449494215606091264037796326908776209819225,2532094846397965063534463545144502196144073706525754048970863291022966063227465825644319712101217323245201705667297125979,2532094846397965063534463545144502196144073706525754048970862889190372289246777733881238854043346311984586043406329947740,2532094846397965063534463545144502196144073706525754048970863291022963068609763506306696149071616730286933792924289312349,2532094846397965063534463545144502196144073706525754048984028934615739399785814894938733524420790754719226924541868615265,309093609179439094669734319475647240740243372378632086057620719521667146157497403163756021858920576346827130870539874,37731153464286998861051552670367094816924239792313487067139238638512201381907210862136167365353096117800811996771,37731153464286998861051552670367094816924239792313487067139238638512201365570333936503216312630838228028858934885,37731153464286998861051552670367094816924239792313487067139238638511933756627951569025517884011566447690787169894,37731153464286998861051552670367094816924239792313487067139238638512201381907210618697724848555078902404433946215,309093609179439094669734319475647240740243372378632086057620670478815221103421291357025207326329284718969600119776872,309093609179439094669734319475647240740243372378632086057620596933996498299278259315036778089260277976166769159677546,15913070617227907433007379172495355665792827500737236082858888902637759387440331205467038300706167712753259,298786750894780988009984323317946690468871775852,547204605563699885962787461979285101,121294910806419947153723102890091677718447544632171696235188594002295750785846304237735507439490327349819450990,1220729517055238395338143988298254570895699059637895328536753202939523521687549038038483802942131925001839,125390718571409391352864419336854991278047774647233860123112988149129036090115190687492479463933914987372848752,2532094846397965063534463545144502196144073706525754102907213277884538834663951778472631236504332544676317753306161194609,8153984328218058826672088692,37731153500128109890272747892573856418296952527201954014738728199730281693859496910325178497378100244442597402229,14804781378363620932369031419945869117703479000365971173966675024954034362086865977936471560077327443535478,37731153464286998861051552670367094816924239792308550553467275032078418644363378668121634068038175147568348112504,1238647474992660829022603526542802125120672223615772524815953115747233856656990325601530822888304781928057,37731153464286998861051552670367094816924239792308550553786046077931579455474203924264086950071580607786019563131,1220729517055238395338143988298254570895699059637895328536753202939523521687549038038483802942131925001852,1057713141914084214807590975087731416213501188424712996954103152429308568634460915018362344070787134445202618558077,309093609179439094669734319475647240740243372378564661504768406509112826847450224542407264329928323157113899346667134,129115360323776866961629669570548488801987965973996884323002041771818205711492096488593326427288866798155441791,15306484200611449075533898490793200636002727591746532669784272583569923741231222029701788118570167437469313,4605853694370971540655707113081920754019072240271637637562187043444739020996775526894436246488224470644401794,309093609179439094669734319475647240740243372378632086056013413663503801311178983145984312264074265671180436457498243,1013789010516060600845679844473696385628800095627201618373833992291635387100516459782441245675349703079716785858181,4605853694370971540655707113081920754019072240272642464250395343042522982017588360824419639381073261574071942,2532094846397965063534463545144502196144073706525754048970863290900351451988194759744679819472750753139160241753206924935,37731153464286998861051552670367094816924239792305259142863332815868977939062950225639525827481154157595668358792,37731153464286998861051552670367094816924239792313487469364160261382057582763769193155123559545985014082694129289,121280769051554782677967105392196559812226899970998035857135001803263745404360247176961501364224148180398352013,121280769051554782677967105392196559812226899970998035857135001803263745404360247176961501364224148180398352014,37731153464286998861051552670367094816924239792308550553908675654215974023014101599622967921036601687785515099791,1256565432930083262707063064787349679345645387593649721095153028554944191626431613164577842834477638854289,8497326630183288091520145981820996129645174930691999701244103993833855334983919649289248049718288310157561593904342674,4605853694370971540655707113081920754019072240272642464250395341615220844132921129611979529994389042277492371,37731153464286998861051552670367094816924239792313487067580609339325888142322093943421868806907793877083292280468,37731153464286998861051552670367094816924239792313487067139238638511933756627951569025516675085746833061612463766,20742920981692129800474325361823761990812251803858977611015866487652095352117505622711213194052909191027519429420183390889623,1057713086870117157639383354407663710308591880826723469490242851630520220569839196292974074492110452859506692040344,20742920981692129800474325361823761990812251803858977169277156802238002663327339036663671318369583229302932084063980400780961,1006909358621816533797364251715784337655367511302128357947603375641874983894812480616845044768943203148600923236002,1047492174452148371941895233564706025522746446806133468296714625820737995707529289396453907220798062225814242567844,121280769051554782677967105392196559812226899970998035857135001803263745405689880880364447859513145897561204389,1037271317145365781702019272094302673741527341253016038555199818686144279744787679789887819756996862310430556661417,1037271317163285380945230026380575212335722801825393763967498897082061699671438475401855270450371523338314528695978,1037271317163285380945282992797586829084770525866904689259034200152059223216684037519814502119911696247012781565611,4671455130719544946519508368453411213446282682713891356196976649387689401480484855441452372059692075291478707411120778971969595055,1037271317131916649734120214007478830779607476353284459013702521837845011596346396761711857969293118687133202228915,570247692325059282125044433536648825296420620343347660031865984437142407285553139201159370427752285446055151967132966547728061,1037271317181205526333784919982325453332564441842436004814720514971102387662569012478954516178404684779736893859518,562237999801143986896448703721823972886722182019447599717205881561553081292426229134934841814290572355263,129111906643947482607507527801887461009959686988144269147130023163264443902547362434442831210379655101609518789,8332330728997295150750413798723138335764430863983440552817985222845741741648928655754524044276382685099363410771027655,24487546844556111999766572959256573417166907086,1806677476669832192864735905198331570940824671554138412462997442213200846885782947401727610552901019344,1830737234642445324032833429696625405959709535293963749263680918883710329876976082557186255500154611409,313496047049560163988140476956758308261162658445751295660609075351146669564810726178364835968998344204958181513826179164416470802059339481,35121180900956960627872411611906162345119606555297352172526090223646613273492829828609293523002971553287848953000235005748959,309093609179439094669734319475647240740243372378591646136012859358286924525425809870184400044066266608858845709182689,37731153464286998861051552670367094816924239792311841562827128704052899366602560867901915588448317680341689149154,421299992245125909206065072940873746989299391333438172770126276331,38146758610024579686130734929923228082721025005627993000562633546150075384394367625587735643287467854995971096153742220906609680426736,309093609179439094669734319475647240740243372378564682898336545036222865491956957657623754485863512287870316521301749,38268557046082516508847477922362723594810345669407119060176329752060277220051607900271197724737317869191572051788950105652943309088502,309093609179439094669734319475647240740243372378564682898336446953513632372816027290154559990450647858297748972480249,2967419107278430314271948193896984103462650,70304199065195171428619796146870740188634649671108477520605398590193004206132301913182488316333369356813398744997432502094,126620033829580069683087819336736909878314733481428058805436335767040530197538162509910902274281601612902410155,126620047274611643449849293068539670670526341689439759442273135883246355707044685260439248350777100879467227079,730416145005480022420572817930474478614127147960510418,2532094846397965063534463545144502196144073706525754048970862085696818257745488103273110563600798861486914904658580449236,69618206719791930502745970163912771889563207988693122903531230293385372629010013243891083025857850091127897241443415205881,562237999801143986896448703721823972886722182019447599717205881561553081292426229134934841814290572355579,2532094848201774216466278707921206116937615776825774012150384285135703594316826738355901737813464594621620521687840827391]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14155720691384369839472564306523946938663119529243845883013304981628052373787157743951647368641822753491659537576147593257807596269945378922542354942430470031190789254227103945226803961299718607308058806012842880594839582168430611596303058168328205623651445432950568314878977804481955456776971231219889229543519102208318786240556205889537451838199104060774646536627358493526136504814059806753054503830290917772223183021718868663681711421883426006226701352270048548154059421861356209515892026238477274912561902937623401433023219960613980825383412418274156174114931787453377716361923727527541941207596679512143231044722399221984219794023844870202649007216135883352510298660745937077824136505311884571154644063156141022854976234481378140865031768235254813774272292320097350863838503580593502471281305145079832257531237697665704424174553977856019095153705133552554640758172995770272684597856123049053009921901207760302513743819527999781617933644658151457470886048496276078223729315334834198865483569916844115579729251718537106704312375791342978997832798840356467031239838586306141377728215487066089211558027766152044801042037898003461417020286498153843816407629211395815118985612118117001437628123561767671656563982792165871965641699352530150396351264211963449746759070434009995949201828333114368890493196871105846357208291046197700096401569628522028411084710870586498525016713349280754288412282551188601897672033870800614091670058466838267388468204661073320707530302890092481265082417432110587854810535408588037140165327994821226871445071287890168307465061665928916861513097769117864849341965647243616871105726934488403779636855033235580158596127877484167165673465186040172105507067665916085099524763281682013505764093004849181116431066510113830712471108964021307674589920420207099055839214135859855565326597339820164566786668163532977746419739779617644799090227542094171716977324208710966485614002692915337736206659225501961626817125152382228498491722966950070130689557742803288155820733184813693111551318517701142627611525979850698537584086315729274752450927176201120068289864674113191578784303157031437200548753416627758509152418154904957463884477449104471527657453412659380015585909725296526332286301536625752537490934970038518411609834585164558221020308019408403146030617223490852465151136219493293300968028908138699493216197006397478833385893304935340434846980483243139680694694289655908605744711933079513236678862298520275977916231792672795778103978216198942997549513623559202569488957012643629869485074440050086058074690969752673612109471845649569937543440530899155704328607635355811446936294461857104433772691595753051538306296432395097408715501407315542616959344874084314971439194899230246366804110228562333999627789967361593629279581312846589144699873853192356038142719098862074477720391529093139602772062825807590572325626291655364222865543807766592528847147798226840476050910524901591560607972854815854591237257696983863682523449257664106062166484867021685509998569000075592120664513538222054018990735179968216335726706002537085654348286992087591669536624740373628688394959494542107689798858440456012980526119555620798542455224806214562243790463940194946718917516804924455417232735666073453903434046725915525174179399492)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [70981920003397491513093491122303474145918933764916940596064311462647274386743666038065458217156264712809805473913063450733,4717485366536226931260048806833262738722217489620050437257911628687271109533435616662110482333620048325662625817852708435303442555,126620047274611877073431346918079932626025453984202294113080268642143068664720540815721755608337259640945485988,1220729517055238395338143988298254570895699059637821744798241127467071222723018093270692524091995341301929,14804781378363620932369031419945869117703479000365971173966675024812468921430694227005714520784292498483371,15306484200611449075533898490793200636002727591746532669784272583428358300575050278771031079277132492417201,126620047274611176043792897588449110370115556587158898521983551689139692984447358297205700241037076994665326783,8497326629944661194621912793155234582066965703414788291587195518710428685200415483290433027842674164352363492741851385,90988825716566302899356279462981420495062837602556,37731153464286998861051552670367094816924239792305257535680077296256264278545648784096864005275573068260287031574,4671454717367886000183816774119942234546476400907004585043865559350922323682675107905465510122254735955469577904392127590917318982,93547211823567016050057723370925050792959122975050,69610099753258913720078378836818051924569316867700845356794247460631912901563529772650940189426115543558755232906517522849,129115360323776866961629669570548488801987965973996884175822605280036786981316399982131334132719168808575674792,4605853694370971540655707113081920754019072240271638078932876166411865788242770265387949386710307106176739754,126620033833408659636177502207953475596616919996518849495777599311353043221666845149607801857248943771152918988,570245937199629337665637035295190899619628343194689498449553581629334719041899306562049428297425148278542169766457978139027926,69618094669434528703866856455397967350540293890404786942123885629635473678411428268578450732380666865333613248874815793648,1037387992047273834079282805873715102660022454246827838839083367527041312622085087576574586529499880876658577746431]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 29565834292419559110319374503431483022748531673233907705081582671166016104173880070676516819566751890119771980055296167808931750982768223196699250251165077468898058164014071171186369610860763177102322168423251436318252072304001585235050931315098592708269311497465224903173659830686971126412938861749323350326339832548706771445864710889940725039509107897528576892279438591224803798316513020386413154508231207728188586816281171461897850826973488811710484422954881026470300827796573927619265499747247903570619267475954923603020626177721780979555366533975778394002666982111169286997362368652353358736774439735151582470677889196926771248145865620857783471507356671060201575599937979398652813811537817523082897062662383201777354642546824621468783080452241281816463233945334583831793885503239408571561146777691864264603036742868290282633268454063775730847569647741697023793998042427746924793000151456120600465831661486712360445795322555547238473465567735017791909022866212421272501588319818829011882863139973242962046446815485526876969272214936381930358588732576669576998045651428686060955604059503873659628332956266449487850576933608917450274620619750639960494503718714581679414281130402425416890552753018804256693063965219683216447534322234367519269094039795466631953163446259545600685839294850342210611736317792172357815450243602736716312914002758789465072503189127316922004447241387549932588779056290972221209620983655212717107461753983308016801469855825164048000551833705300483835034119437410857364539832349016510967577987345666317886625278967868688212765989479623034008740305216925983527691993101941630767103962684200340152149645586820499993152752017361615630497652160441972937837571315091947047548303794911527271973971025186652032913153997085979573590159194328359550968527196991616574306489843080393441325639915242877873909762377467383581111314552079074569301918561608668330936601364540661564612016741220694060798960625419017514852275122844772016473788745572643146610466924369216344920997779600983223135432939196976021663961782292938431924192327802250579614874832862333126187544523599789115530102073988565465074048732846001165074455655474616494674146746133149956275690519739729928800635536744663999352777062245721756436467090577209727132111775837073063065556368844159556894500598091780888959276542146464114810030179384842387079588459758268875454758527635872142749400122448908951105078180119997870001879204396655638875252873815836650778760086716012569792030013559084353970188018087921106690527926155893559345368538413873237012740033383393078197230864033329411344765887390362523438213288248967416852710114486423764297974219750308164919124891647831200844102615919335049265133039503690945067385613588696693290425507592013744716878007431727802681560750895050322893738361088760876313450875846250624620105830077951400189319395253319206835975890093416520535704727669348270)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15456547098337427146274116747267707466695723764457424496395139533427552529565184964220316504772526443965062,8665784696443052406227638447469300073134126522094284652603627287824772237435768885750867782536044435080940755536161590,15456547098337361957641247123602142131980082382896922884514780014264803150604529606262977751843591090711531,8497326630348415512381946775048554119222364053540796137173225765446883990490076118801767933879792440595491833562377215]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 862021686002577551304249270682655808766888012031673347187311500729714855183847267175278964774176879300550522904356750984261046844251145765395039479839597444043365360066575238823041376816563804656586050395781298084136634286115076650869888819733773759659572601843553683234875642203853372944837687862189650304039417459166623012884620594008908733292938380383826752079840270948817463046235707396100513741295841136261564199537525199719491963727721207314160485186685340348839289408500502016306207334299979670425584357541299049694331757685862890560080376597238253839528841583967404109272385075160593371039890713488249782928276221778704130922177738406324228793113790043737894154177217995444215669639486725693548970470243332280193720804087433149475855113449889542836285826673436995036432542694180059833305035605309778607802617216101783794899527217680680890860192237409372634345014656911428525821031244693521197312821048662884817945524170955601882870501679272718353111590535871757553029985696656501644740763722549184228851330874846223157911617958127013920870599739811846477201093749902253323330044256176576680796706941330575098294526228975754156677738504561455396840907886806632210466295992708334773233431774622237205997700454768046754778531833791122833370625341601789037999110016101653951516403861468882067833341104830563279525123971337914823502280412419875790588474160859196764702664979355546953709283668406990960191492969569525180226027345002454909045869218026147029115370519023560008199556440811117473470465153792552936000080699223791279037347461618046391765676415603603533835092924219246816305829357056238937250221003406622968158151957117151722716929420797860275087380562668370055501223295913567448550308862047864839598602728345115696133626201103683209061734426474273394954953258204565123735518571661297591873629262387176123850546916026893242563131559372893006022827688991623263615518689443360733891075359013862789654747186903184678233352199705682385212116573003123612528619500780348953257554363847072611645747630479674117098073580293746327032947544474093503651605158029475693072537423746596751151908549201703559133340834877755964999788582768564152462717779077126395362425571817501847951308167218615701675426128971784500825719516359676960052336490029943523364235482068889677704118761118086757638179053512073889097328998500650430624479372980856589658176331598995359750481503001883542270728338879956920222354178723510256809365377085521931916968404501987415985408781553861979364196106505312371557796110035238198875155008609360884921035938774750122509322435329911448860867300782905296814281368305774000202280561681315075091216843993541431836280215569202867833891876972479497790316507950711012591810882591589943057473869382490089467001821219257856805737796974314525188632335255038858164908778638221899125570716786370800612095600525069468)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8377999064343333049065599176323159106721636344939975310921318579669547098434819105726331858562280]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 233 s14 11264 (Replay.Compact.unpack 233 11264 7678657970616260793257989252001827942665834407226534185209453589055144152384183524585856397232738908251235536527411783386213926446221607352790307236249315010623903248186073202088340718573148712117564258785562437557885826573424780781990955309516689732422056608302016602172487178284787093969380306243593286405969612033172867967099789575464687678670624652182979424766354488296188096564384042135477096278259965995358423099062532822661220284150879231683453172896650102436661196360281338732857694600405485798140604998441583339495221166809457003295958783933869679816146212987040982589645073649756978682571526529939681362278797235938814116993428835431919382320318361851546649664046931489553272847422466044659534465709625658647455625046839274842481052239189894744519017672183662953062593725113058339814190760451258630343225804729538991197535588775819647185716250733751495928484074522245205131118987081055263030865691889895846180463676804976886562087417597759563458892483861893042110530359625333850851152747154772357810066768645864521336554212904649654895989341631954951319725343137397221956725275277831043813452124336188901327625859898927447850678080607321594174981667926351886878826493603365748623571529262386336784614964750092349366466001317314499127497046510438913340175428514203527283781964931958804366296175102706)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444587155351736553701552698297068787991749709383645005873800 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11496
  rw [show get s15 11496 = 3618503004345704444587155351736553701552698297068787991749709383645005873800 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444587155351736553701552698297068787991749709383645005873800)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = false)
    (b72 : f 72 = false)
    (b73 : f 73 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b94 : f 94 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444587155351736553701552698297068787991749709383645005873800 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444587155351736553701552698297068787991749709383645005873800 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=188 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b32,b49,b51,b61,b65,b69,b72,b73,b77,b78,b86,b87,b90,b94,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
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
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b94 : plus l z d 94 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 94 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b32 b49 b51 b61 b65 b69 b72 b73 b77 b78 b86 b87 b90 b94 b113 b125
