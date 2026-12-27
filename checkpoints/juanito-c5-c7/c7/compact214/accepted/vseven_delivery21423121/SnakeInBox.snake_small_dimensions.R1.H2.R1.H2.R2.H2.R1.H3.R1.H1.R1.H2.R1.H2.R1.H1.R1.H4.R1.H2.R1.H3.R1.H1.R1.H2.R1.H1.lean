import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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

namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 137997233135739)) (leaf 52883652708)) (.fork (leaf 54122937) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4424189) (leaf 871577492225609516479488393296)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 140202833862871)) (leaf 454248047345)) (.fork (leaf 55810695) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 4522433) (leaf 1129071441495734758279360872520)) (leaf 62129856897071)) (.fork (leaf 42548682827) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 139100905971885)) (leaf 442166977231)) (.fork (leaf 55056939) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4473301) (leaf 990414902064898750246514917392)) (leaf 47832447000599)) (.fork (leaf 58384695) (leaf 124805644050563)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 141304358985951)) (leaf 464584073995)) (.fork (leaf 56531679) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 5218508) (leaf 1188499817268455153417153937504)) (leaf 67626341195803)) (.fork (leaf 48051224604) (leaf 132507057627309))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 138004481400955)) (leaf 435992208065)) (.fork (leaf 54696447) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456849) (leaf 931005867666333557036501631032)) (leaf 18143619768329)) (.fork (leaf 58039191) (leaf 123709085556937)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 141303419248833)) (leaf 458812007165)) (.fork (leaf 56171187) (leaf 105014032031887))) (.fork (.fork (.fork (leaf 4563499) (leaf 1158785629363639204299945443412)) (leaf 66528305913909)) (.fork (leaf 45099130993) (leaf 132503030849709))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 139104664461493)) (leaf 445388595929)) (.fork (leaf 55417431) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4489677) (leaf 1109252612881106658073752371264)) (leaf 53332555767837)) (.fork (leaf 58384765) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 822053844696854088489839919116)) (leaf 467805692693)) (.fork (leaf 56924943) (leaf 114912858284177))) (.fork (.fork (.fork (leaf 53582199) (leaf 1228113899115955198964373258352)) (leaf 68727597867061)) (.fork (leaf 50601672770) (leaf 134702322065461))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 138003407790235)) (leaf 54494462076)) (.fork (leaf 54516201) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4440525) (leaf 911196409186092210184164016208)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 123708011454609)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 140204578791547)) (leaf 455858856691)) (.fork (leaf 55990941) (leaf 102814739554331))) (.fork (.fork (.fork (leaf 4538769) (leaf 1143928535060736335292688089166)) (leaf 66526426865689)) (.fork (leaf 43488321625) (leaf 130307497500845))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 139104127393965)) (leaf 443777786579)) (.fork (leaf 55237185) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4473321) (leaf 1054795642494563965795006758954)) (leaf 53328528777241)) (.fork (leaf 58384727) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 762606125262424593148619816980)) (leaf 466194883345)) (.fork (leaf 56728311) (leaf 109411541508227))) (.fork (.fork (.fork (leaf 53205321) (leaf 1223161534422098876556561989742)) (leaf 68725987057693)) (.fork (leaf 49259331630) (leaf 133605897822307))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 138004616012003)) (leaf 440421933773)) (.fork (leaf 54876693) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4456945) (leaf 945862961526514563876414799934)) (leaf 34636696870935)) (.fork (leaf 58383297) (leaf 123710025097375)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 141304224768221)) (leaf 461765157637)) (.fork (leaf 56351433) (leaf 106115288719541))) (.fork (.fork (.fork (leaf 5014111) (leaf 1163737994057491022557568614486)) (leaf 67623924949019)) (.fork (leaf 46574649350) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 139105067229307)) (leaf 452503003883)) (.fork (leaf 55614063) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4497955) (leaf 1129066605497276867736515969096)) (leaf 62125695688749)) (.fork (leaf 39058595863) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 831958574674898568059919335440)) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 53778831) (leaf 1257824460501553204927940493436)) (leaf 69826438291503)) (.fork (leaf 51809779796) (leaf 137997098901563))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 138001394393243)) (leaf 53689057392)) (.fork (leaf 54155709) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4432411) (leaf 911196409186092210183895384112)) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 122608365592731)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140204578398331)) (leaf 455590388467)) (.fork (leaf 55958169) (leaf 101716973494325))) (.fork (.fork (.fork (leaf 4522465) (leaf 1138976170883411369896696709196)) (leaf 65427989127267)) (.fork (leaf 42951385169) (leaf 130303738617901))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 139103322218701)) (leaf 443509318355)) (.fork (leaf 55089711) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473315) (leaf 1015176725534081272640691126410)) (leaf 48930482233353)) (.fork (leaf 58384719) (leaf 124806046703747)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 693292364427837485998026178580)) (leaf 464852542219)) (.fork (leaf 56695539) (leaf 107212249784323))) (.fork (.fork (.fork (leaf 53002939) (leaf 1198399711211152762293703704676)) (leaf 68725718491165)) (.fork (leaf 48453926946) (leaf 132507191861423))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138004481728683)) (leaf 437468783299)) (.fork (leaf 54729219) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4456905) (leaf 935920755438411884356153589818)) (leaf 31338296188937)) (.fork (leaf 58203051) (leaf 123709622493385)))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 141304224686273)) (leaf 460288582399)) (.fork (leaf 56318661) (leaf 106114751766673))) (.fork (.fork (.fork (leaf 4972718) (leaf 1158785629363652716749034913876)) (leaf 66528440279127)) (.fork (leaf 45636067449) (leaf 132505178546321))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 139105067032699)) (leaf 451026428647)) (.fork (leaf 55450203) (leaf 96211495673871))) (.fork (.fork (.fork (leaf 4489723) (leaf 1109271653573455062323789299776)) (leaf 57731273482311)) (.fork (leaf 58399683) (leaf 125908377215173)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 822053845287203943693542785036)) (leaf 470758843163)) (.fork (leaf 57088803) (leaf 117111747322053))) (.fork (.fork (.fork (leaf 53746059) (leaf 1242968575382764907675556429942)) (leaf 69825498701903)) (.fork (leaf 51272843340) (leaf 134705544077493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 138003542139035)) (leaf 434381398715)) (.fork (leaf 54548973) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4440549) (leaf 931005867666333555936184696888)) (leaf 11545476112387)) (.fork (leaf 58006419) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 140204713140347)) (leaf 457335431929)) (.fork (leaf 56138415) (leaf 102815008776219))) (.fork (.fork (.fork (leaf 4555201) (leaf 1153833264669805403740172337234)) (leaf 66526963769369)) (.fork (leaf 44025258081) (leaf 130307766132963))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 139104396091565)) (leaf 445120127705)) (.fork (leaf 55269957) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489631) (leaf 1084509830362490931464203583542)) (leaf 53331750412365)) (.fork (leaf 58384753) (leaf 124808194449539)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 767577834835439091427274276902)) (leaf 467537224469)) (.fork (leaf 56892171) (leaf 113812943986823))) (.fork (.fork (.fork (leaf 53401953) (leaf 1228113899115946189564484649072)) (leaf 68726792233005)) (.fork (leaf 50064736314) (leaf 133606032564323))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 138005018271867)) (leaf 441898509007)) (.fork (leaf 54909465) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4473219) (leaf 990405230067978467210733617168)) (leaf 40133852209157)) (.fork (leaf 58384669) (leaf 124801751244899)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 141304358904001)) (leaf 463241732871)) (.fork (leaf 56498907) (leaf 106115691307167))) (.fork (.fork (.fork (leaf 5021876) (leaf 1188499817268446144018875940960)) (leaf 67626072629275)) (.fork (leaf 47245819920) (leaf 132506252353737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 140202699579551)) (leaf 452771472107)) (.fork (leaf 55777923) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4506085) (leaf 1129071441495703231432567619656)) (leaf 62128917192783)) (.fork (leaf 39729766433) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 846815668756404478836625424406)) (leaf 473711993635)) (.fork (leaf 57285435) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 53942691) (leaf 2431034422976244434814670925645829369170640906)) (leaf 69826572574823)) (.fork (leaf 52212482138) (leaf 137997233119291))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 3 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 138001260044443)) (leaf 53286355050)) (.fork (leaf 54139323) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4424193) (leaf 911196408632676376074215096368)) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 140204577906811)) (leaf 455456154355)) (.fork (leaf 55827081) (leaf 99517816021045))) (.fork (.fork (.fork (leaf 4522453) (leaf 1138976170883411369896294056012)) (leaf 62129856897103)) (.fork (leaf 42686259806) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 139103053717709)) (leaf 443375084243)) (.fork (leaf 55073325) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4473303) (leaf 990414902064898750246649135120)) (leaf 48929945346057)) (.fork (leaf 58384717) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304358985975)) (leaf 464718308107)) (.fork (leaf 56548065) (leaf 107211444477955))) (.fork (.fork (.fork (leaf 52822711) (leaf 1193447346517305449837751713954)) (leaf 68723570810925)) (.fork (leaf 48185458718) (leaf 132507057823917))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138004481663099)) (leaf 437334549187)) (.fork (leaf 54712833) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456897) (leaf 931005867666333557036501762104)) (leaf 29140078338053)) (.fork (leaf 58186665) (leaf 123709622460617)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 141304224555201)) (leaf 460154348287)) (.fork (leaf 56187573) (leaf 106113677910161))) (.fork (.fork (.fork (leaf 4972590) (leaf 1158785629363652716748094996564)) (leaf 66528440279095)) (.fork (leaf 45501833335) (leaf 132504104607917))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 139105066770555)) (leaf 448073278175)) (.fork (leaf 55433817) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4489697) (leaf 1109271653573446052925511303232)) (leaf 56628540203047)) (.fork (leaf 58384767) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 822053845287203942044074016780)) (leaf 470624609051)) (.fork (leaf 57072417) (leaf 116008879808643))) (.fork (.fork (.fork (leaf 53598585) (leaf 1228113899115955198964373520496)) (leaf 69825498701855)) (.fork (leaf 51004375112) (leaf 134702591025205))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 138003407855771)) (leaf 54628696190)) (.fork (leaf 54532587) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4440533) (leaf 931005867408065628105368862776)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 140204578857083)) (leaf 457201197817)) (.fork (leaf 56007327) (leaf 102814740275227))) (.fork (.fork (.fork (leaf 4538849) (leaf 1143928535577249675705230409806)) (leaf 66526426882073)) (.fork (leaf 43756789853) (leaf 130307497681093))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 139104127590573)) (leaf 444985893593)) (.fork (leaf 55253571) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4489617) (leaf 1059748007188411278803332268172)) (leaf 53328528793625)) (.fork (leaf 58384737) (leaf 124807926014083)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 767577834835439091427274178582)) (leaf 466329117457)) (.fork (leaf 56875785) (leaf 112711552868493))) (.fork (.fork (.fork (leaf 53385567) (leaf 1228109365533442170262822191216)) (leaf 68725987057741)) (.fork (leaf 49796268086) (leaf 133605898084451))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 138004750229731)) (leaf 440556167885)) (.fork (leaf 54893079) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4465183) (leaf 955748349207967563039883952259)) (leaf 37933755179011)) (.fork (leaf 58384665) (leaf 123710025162911)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 141304358772929)) (leaf 463107498759)) (.fork (leaf 56367819) (leaf 106115557138605))) (.fork (.fork (.fork (leaf 5021748) (leaf 1188490447982663666200514658400)) (leaf 67624059232283)) (.fork (leaf 46843117578) (leaf 132506252353681))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140200686117023)) (leaf 452637237995)) (.fork (leaf 55630449) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4506001) (leaf 1129071441200555326253214793800)) (leaf 62128917192781)) (.fork (leaf 39192829977) (leaf 125909316690019)))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 841863304062557166928214392852)) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 118210990497927))) (.fork (.fork (.fork (leaf 53926305) (leaf 1267728283084220674327277469824)) (leaf 69826438291535)) (.fork (leaf 51944013910) (leaf 137997098901595))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 138001528610971)) (leaf 53823291506)) (.fork (leaf 54499815) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4440493) (leaf 911196409186092210184164016176)) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 123705863954577)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 140204578660475)) (leaf 455724622579)) (.fork (leaf 55974555) (leaf 101716973625397))) (.fork (.fork (.fork (leaf 4530727) (leaf 1138976170883411369896697167948)) (leaf 66524279119897)) (.fork (leaf 43085619283) (leaf 130303738880045))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 139103322218709)) (leaf 443643552467)) (.fork (leaf 55220799) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4473317) (leaf 1025081454921766890906921844766)) (leaf 51129505521691)) (.fork (leaf 58384725) (leaf 124806583574659)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 703197093815532109814848192524)) (leaf 466060649233)) (.fork (leaf 56711925) (leaf 107213323526147))) (.fork (.fork (.fork (leaf 53188935) (leaf 1208304440598833875863278518376)) (leaf 68725718556749)) (.fork (leaf 48856629288) (leaf 132507191877839))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138004481728715)) (leaf 437603017411)) (.fork (leaf 54860307) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456929) (leaf 940910596906454227163330347068)) (leaf 33538661785629)) (.fork (leaf 58219437) (leaf 123709890961621)))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 141304224686305)) (leaf 461630923525)) (.fork (leaf 56335047) (leaf 106114751783085))) (.fork (.fork (.fork (leaf 5014110) (leaf 1163737994057491022556762914902)) (leaf 67623924883483)) (.fork (leaf 46173003905) (leaf 132505178579089))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 139105067163771)) (leaf 451160662759)) (.fork (leaf 55597677) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4489725) (leaf 1109271653573455062324326170688)) (leaf 61029942616163)) (.fork (leaf 38118957065) (leaf 125908377247941)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 827006209981051255601953816590)) (leaf 470893077275)) (.fork (leaf 57105189) (leaf 118208171532423))) (.fork (.fork (.fork (leaf 53762445) (leaf 1252872095844639916863203786938)) (leaf 69825498701911)) (.fork (leaf 51407077454) (leaf 134705812644067))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 138003676356763)) (leaf 435857973953)) (.fork (leaf 54680061) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4440573) (leaf 931005867666333557035696324664)) (leaf 13745036271621)) (.fork (leaf 58022805) (leaf 123709085556881)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 141302345490649)) (leaf 458677773053)) (.fork (leaf 56154801) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4555249) (leaf 1158785629216065251710269030484)) (leaf 66528037642343)) (.fork (leaf 44562194537) (leaf 132503030833297))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 139104664330421)) (leaf 445254361817)) (.fork (leaf 55401045) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489665) (leaf 1084509830362490931464203714710)) (leaf 53332555702301)) (.fork (leaf 58384761) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 817101480593356630685620125706)) (leaf 467671458581)) (.fork (leaf 56908557) (leaf 114912724066449))) (.fork (.fork (.fork (leaf 53565813) (leaf 1228113899115955198962762645616)) (leaf 68727060930605)) (.fork (leaf 50467438656) (leaf 133606435217507))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 138005018534011)) (leaf 442032743119)) (.fork (leaf 55040553) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4473289) (leaf 990414902064831194602836918288)) (leaf 44535523156043)) (.fork (leaf 58384693) (leaf 124802288115811)))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 141304358985919)) (leaf 464449839883)) (.fork (leaf 56515293) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 5218380) (leaf 1188499817268455151218130681952)) (leaf 67626206978075)) (.fork (leaf 47380054034) (leaf 132506789388489))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 140202833862815)) (leaf 454113813233)) (.fork (leaf 55794309) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4506097) (leaf 1129071441495734758279226654792)) (leaf 62129722466349)) (.fork (leaf 41743278143) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 871577492225609515379708264480)) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 120406926319643))) (.fork (.fork (.fork (leaf 53959077) (leaf 2832537685053138941085243776625896084418019386)) (leaf 69827109511271)) (.fork (leaf 52615184480) (leaf 137997233119323))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 4 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 137997233135739)) (leaf 52883652708)) (.fork (leaf 54122937) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4424189) (leaf 871577492225609516479488393296)) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 140202833862871)) (leaf 454248047345)) (.fork (leaf 55810695) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 4522433) (leaf 1129071441495734758279360872520)) (leaf 62129856897071)) (.fork (leaf 42548682827) (leaf 129207851573347))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 139100905971885)) (leaf 442166977231)) (.fork (leaf 55056939) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4473301) (leaf 990414902064898750246514917392)) (leaf 47832447000599)) (.fork (leaf 58384695) (leaf 124805644050563)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 141304358985951)) (leaf 464584073995)) (.fork (leaf 56531679) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 5218508) (leaf 1188499817268455153417153937504)) (leaf 67626341195803)) (.fork (leaf 48051224604) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 138004481400955)) (leaf 435992208065)) (.fork (leaf 54696447) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456849) (leaf 931005867666333557036501631032)) (leaf 18143619768329)) (.fork (leaf 58039191) (leaf 123709085556937)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 141303419248833)) (leaf 458812007165)) (.fork (leaf 56171187) (leaf 105014032031887))) (.fork (.fork (.fork (leaf 4563499) (leaf 1158785629363639204299945443412)) (leaf 66528305913909)) (.fork (leaf 45099130993) (leaf 132503030849709))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 139104664461493)) (leaf 445388595929)) (.fork (leaf 55417431) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4489677) (leaf 1109252612881106658073752371264)) (leaf 53332555767837)) (.fork (leaf 58384765) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 822053844696854088489839919116)) (leaf 467805692693)) (.fork (leaf 56924943) (leaf 114912858284177))) (.fork (.fork (.fork (leaf 53582199) (leaf 1228113899115955198964373258352)) (leaf 68727597867061)) (.fork (leaf 50601672770) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 138003407790235)) (leaf 54494462076)) (.fork (leaf 54516201) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4440525) (leaf 911196409186092210184164016208)) (leaf 478410187567)) (.fork (leaf 57826173) (leaf 123708011454609)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 140204578791547)) (leaf 455858856691)) (.fork (leaf 55990941) (leaf 102814739554331))) (.fork (.fork (.fork (leaf 4538769) (leaf 1143928535060736335292688089166)) (leaf 66526426865689)) (.fork (leaf 43488321625) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 139104127393965)) (leaf 443777786579)) (.fork (leaf 55237185) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4473321) (leaf 1054795642494563965795006758954)) (leaf 53328528777241)) (.fork (leaf 58384727) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 762606125262424593148619816980)) (leaf 466194883345)) (.fork (leaf 56728311) (leaf 109411541508227))) (.fork (.fork (.fork (leaf 53205321) (leaf 1223161534422098876556561989742)) (leaf 68725987057693)) (.fork (leaf 49259331630) (leaf 133605897822307)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 138004616012003)) (leaf 440421933773)) (.fork (leaf 54876693) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4456945) (leaf 945862961526514563876414799934)) (leaf 34636696870935)) (.fork (leaf 58383297) (leaf 123710025097375)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 141304224768221)) (leaf 461765157637)) (.fork (leaf 56351433) (leaf 106115288719541))) (.fork (.fork (.fork (leaf 5014111) (leaf 1163737994057491022557568614486)) (leaf 67623924949019)) (.fork (leaf 46574649350) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 139105067229307)) (leaf 452503003883)) (.fork (leaf 55614063) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4497955) (leaf 1129066605497276867736515969096)) (leaf 62125695688749)) (.fork (leaf 39058595863) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 831958574674898568059919335440)) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 53778831) (leaf 1257824460501553204927940493436)) (leaf 69826438291503)) (.fork (leaf 51809779796) (leaf 137997098901563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 138001394393243)) (leaf 53689057392)) (.fork (leaf 54155709) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4432411) (leaf 911196409186092210183895384112)) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 122608365592731)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140204578398331)) (leaf 455590388467)) (.fork (leaf 55958169) (leaf 101716973494325))) (.fork (.fork (.fork (leaf 4522465) (leaf 1138976170883411369896696709196)) (leaf 65427989127267)) (.fork (leaf 42951385169) (leaf 130303738617901))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 139103322218701)) (leaf 443509318355)) (.fork (leaf 55089711) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473315) (leaf 1015176725534081272640691126410)) (leaf 48930482233353)) (.fork (leaf 58384719) (leaf 124806046703747)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 693292364427837485998026178580)) (leaf 464852542219)) (.fork (leaf 56695539) (leaf 107212249784323))) (.fork (.fork (.fork (leaf 53002939) (leaf 1198399711211152762293703704676)) (leaf 68725718491165)) (.fork (leaf 48453926946) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138004481728683)) (leaf 437468783299)) (.fork (leaf 54729219) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4456905) (leaf 935920755438411884356153589818)) (leaf 31338296188937)) (.fork (leaf 58203051) (leaf 123709622493385)))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 141304224686273)) (leaf 460288582399)) (.fork (leaf 56318661) (leaf 106114751766673))) (.fork (.fork (.fork (leaf 4972718) (leaf 1158785629363652716749034913876)) (leaf 66528440279127)) (.fork (leaf 45636067449) (leaf 132505178546321))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 139105067032699)) (leaf 451026428647)) (.fork (leaf 55450203) (leaf 96211495673871))) (.fork (.fork (.fork (leaf 4489723) (leaf 1109271653573455062323789299776)) (leaf 57731273482311)) (.fork (leaf 58399683) (leaf 125908377215173)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 822053845287203943693542785036)) (leaf 470758843163)) (.fork (leaf 57088803) (leaf 117111747322053))) (.fork (.fork (.fork (leaf 53746059) (leaf 1242968575382764907675556429942)) (leaf 69825498701903)) (.fork (leaf 51272843340) (leaf 134705544077493))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 138003542139035)) (leaf 434381398715)) (.fork (leaf 54548973) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4440549) (leaf 931005867666333555936184696888)) (leaf 11545476112387)) (.fork (leaf 58006419) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 140204713140347)) (leaf 457335431929)) (.fork (leaf 56138415) (leaf 102815008776219))) (.fork (.fork (.fork (leaf 4555201) (leaf 1153833264669805403740172337234)) (leaf 66526963769369)) (.fork (leaf 44025258081) (leaf 130307766132963))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 139104396091565)) (leaf 445120127705)) (.fork (leaf 55269957) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489631) (leaf 1084509830362490931464203583542)) (leaf 53331750412365)) (.fork (leaf 58384753) (leaf 124808194449539)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 767577834835439091427274276902)) (leaf 467537224469)) (.fork (leaf 56892171) (leaf 113812943986823))) (.fork (.fork (.fork (leaf 53401953) (leaf 1228113899115946189564484649072)) (leaf 68726792233005)) (.fork (leaf 50064736314) (leaf 133606032564323)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 138005018271867)) (leaf 441898509007)) (.fork (leaf 54909465) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4473219) (leaf 990405230067978467210733617168)) (leaf 40133852209157)) (.fork (leaf 58384669) (leaf 124801751244899)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 141304358904001)) (leaf 463241732871)) (.fork (leaf 56498907) (leaf 106115691307167))) (.fork (.fork (.fork (leaf 5021876) (leaf 1188499817268446144018875940960)) (leaf 67626072629275)) (.fork (leaf 47245819920) (leaf 132506252353737))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 140202699579551)) (leaf 452771472107)) (.fork (leaf 55777923) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4506085) (leaf 1129071441495703231432567619656)) (leaf 62128917192783)) (.fork (leaf 39729766433) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 846815668756404478836625424406)) (leaf 473711993635)) (.fork (leaf 57285435) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 53942691) (leaf 2431034422976244434814670925645829369170640906)) (leaf 69826572574823)) (.fork (leaf 52212482138) (leaf 137997233119291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 138001260044443)) (leaf 53286355050)) (.fork (leaf 54139323) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4424193) (leaf 911196408632676376074215096368)) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 140204577906811)) (leaf 455456154355)) (.fork (leaf 55827081) (leaf 99517816021045))) (.fork (.fork (.fork (leaf 4522453) (leaf 1138976170883411369896294056012)) (leaf 62129856897103)) (.fork (leaf 42686259806) (leaf 129207986053219))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 139103053717709)) (leaf 443375084243)) (.fork (leaf 55073325) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4473303) (leaf 990414902064898750246649135120)) (leaf 48929945346057)) (.fork (leaf 58384717) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304358985975)) (leaf 464718308107)) (.fork (leaf 56548065) (leaf 107211444477955))) (.fork (.fork (.fork (leaf 52822711) (leaf 1193447346517305449837751713954)) (leaf 68723570810925)) (.fork (leaf 48185458718) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138004481663099)) (leaf 437334549187)) (.fork (leaf 54712833) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456897) (leaf 931005867666333557036501762104)) (leaf 29140078338053)) (.fork (leaf 58186665) (leaf 123709622460617)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 141304224555201)) (leaf 460154348287)) (.fork (leaf 56187573) (leaf 106113677910161))) (.fork (.fork (.fork (leaf 4972590) (leaf 1158785629363652716748094996564)) (leaf 66528440279095)) (.fork (leaf 45501833335) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 139105066770555)) (leaf 448073278175)) (.fork (leaf 55433817) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4489697) (leaf 1109271653573446052925511303232)) (leaf 56628540203047)) (.fork (leaf 58384767) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 822053845287203942044074016780)) (leaf 470624609051)) (.fork (leaf 57072417) (leaf 116008879808643))) (.fork (.fork (.fork (leaf 53598585) (leaf 1228113899115955198964373520496)) (leaf 69825498701855)) (.fork (leaf 51004375112) (leaf 134702591025205))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 138003407855771)) (leaf 54628696190)) (.fork (leaf 54532587) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4440533) (leaf 931005867408065628105368862776)) (leaf 7147429601283)) (.fork (leaf 57842559) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 140204578857083)) (leaf 457201197817)) (.fork (leaf 56007327) (leaf 102814740275227))) (.fork (.fork (.fork (leaf 4538849) (leaf 1143928535577249675705230409806)) (leaf 66526426882073)) (.fork (leaf 43756789853) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 139104127590573)) (leaf 444985893593)) (.fork (leaf 55253571) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4489617) (leaf 1059748007188411278803332268172)) (leaf 53328528793625)) (.fork (leaf 58384737) (leaf 124807926014083)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 767577834835439091427274178582)) (leaf 466329117457)) (.fork (leaf 56875785) (leaf 112711552868493))) (.fork (.fork (.fork (leaf 53385567) (leaf 1228109365533442170262822191216)) (leaf 68725987057741)) (.fork (leaf 49796268086) (leaf 133605898084451)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 138004750229731)) (leaf 440556167885)) (.fork (leaf 54893079) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4465183) (leaf 955748349207967563039883952259)) (leaf 37933755179011)) (.fork (leaf 58384665) (leaf 123710025162911)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 141304358772929)) (leaf 463107498759)) (.fork (leaf 56367819) (leaf 106115557138605))) (.fork (.fork (.fork (leaf 5021748) (leaf 1188490447982663666200514658400)) (leaf 67624059232283)) (.fork (leaf 46843117578) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140200686117023)) (leaf 452637237995)) (.fork (leaf 55630449) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4506001) (leaf 1129071441200555326253214793800)) (leaf 62128917192781)) (.fork (leaf 39192829977) (leaf 125909316690019)))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 841863304062557166928214392852)) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 118210990497927))) (.fork (.fork (.fork (leaf 53926305) (leaf 1267728283084220674327277469824)) (leaf 69826438291535)) (.fork (leaf 51944013910) (leaf 137997098901595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 138001528610971)) (leaf 53823291506)) (.fork (leaf 54499815) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4440493) (leaf 911196409186092210184164016176)) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 123705863954577)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 140204578660475)) (leaf 455724622579)) (.fork (leaf 55974555) (leaf 101716973625397))) (.fork (.fork (.fork (leaf 4530727) (leaf 1138976170883411369896697167948)) (leaf 66524279119897)) (.fork (leaf 43085619283) (leaf 130303738880045))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 139103322218709)) (leaf 443643552467)) (.fork (leaf 55220799) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4473317) (leaf 1025081454921766890906921844766)) (leaf 51129505521691)) (.fork (leaf 58384725) (leaf 124806583574659)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 703197093815532109814848192524)) (leaf 466060649233)) (.fork (leaf 56711925) (leaf 107213323526147))) (.fork (.fork (.fork (leaf 53188935) (leaf 1208304440598833875863278518376)) (leaf 68725718556749)) (.fork (leaf 48856629288) (leaf 132507191877839)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138004481728715)) (leaf 437603017411)) (.fork (leaf 54860307) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456929) (leaf 940910596906454227163330347068)) (leaf 33538661785629)) (.fork (leaf 58219437) (leaf 123709890961621)))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 141304224686305)) (leaf 461630923525)) (.fork (leaf 56335047) (leaf 106114751783085))) (.fork (.fork (.fork (leaf 5014110) (leaf 1163737994057491022556762914902)) (leaf 67623924883483)) (.fork (leaf 46173003905) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 139105067163771)) (leaf 451160662759)) (.fork (leaf 55597677) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4489725) (leaf 1109271653573455062324326170688)) (leaf 61029942616163)) (.fork (leaf 38118957065) (leaf 125908377247941)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 827006209981051255601953816590)) (leaf 470893077275)) (.fork (leaf 57105189) (leaf 118208171532423))) (.fork (.fork (.fork (leaf 53762445) (leaf 1252872095844639916863203786938)) (leaf 69825498701911)) (.fork (leaf 51407077454) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 138003676356763)) (leaf 435857973953)) (.fork (leaf 54680061) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4440573) (leaf 931005867666333557035696324664)) (leaf 13745036271621)) (.fork (leaf 58022805) (leaf 123709085556881)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 141302345490649)) (leaf 458677773053)) (.fork (leaf 56154801) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4555249) (leaf 1158785629216065251710269030484)) (leaf 66528037642343)) (.fork (leaf 44562194537) (leaf 132503030833297))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 139104664330421)) (leaf 445254361817)) (.fork (leaf 55401045) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489665) (leaf 1084509830362490931464203714710)) (leaf 53332555702301)) (.fork (leaf 58384761) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 817101480593356630685620125706)) (leaf 467671458581)) (.fork (leaf 56908557) (leaf 114912724066449))) (.fork (.fork (.fork (leaf 53565813) (leaf 1228113899115955198962762645616)) (leaf 68727060930605)) (.fork (leaf 50467438656) (leaf 133606435217507)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 138005018534011)) (leaf 442032743119)) (.fork (leaf 55040553) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4473289) (leaf 990414902064831194602836918288)) (leaf 44535523156043)) (.fork (leaf 58384693) (leaf 124802288115811)))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 141304358985919)) (leaf 464449839883)) (.fork (leaf 56515293) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 5218380) (leaf 1188499817268455151218130681952)) (leaf 67626206978075)) (.fork (leaf 47380054034) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 140202833862815)) (leaf 454113813233)) (.fork (leaf 55794309) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4506097) (leaf 1129071441495734758279226654792)) (leaf 62129722466349)) (.fork (leaf 41743278143) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 871577492225609515379708264480)) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 120406926319643))) (.fork (.fork (.fork (leaf 53959077) (leaf 2832537685053138941085243776625896084418019386)) (leaf 69827109511271)) (.fork (leaf 52615184480) (leaf 137997233119323))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x48c099811b048e044c0a0810b029208bc0a8822702b2140c0b0826303f91446001800f02ce09840b081fd02b20c8c0a881ed029208ec0a082470265143e000800b000e004c18883130206089428181e503fa0ee4197820103be09bc28c816d02620984122815f027e055c0a781468a1700040058009002a001c0098313062a079c21b83c1077e0f0c0f881e50402142c1128121045a046408881088a2b00040058009002a000c007800700260c44189831503ce1404077832b069a0e040ef8515086e0f041df83c303e20794100850b024204640888109045a089407e821903c20c6c18f81ed03fa143c288817b027e09bc0a3816d029e09840af81568a2b00040058003001e001c009830f06260c541ce81db03ce080c13a817b0a2a07c41dd836306ce08040ec81e504de038c0b6820d02ce03a40b0821502b203c40a880f7029203f40a08225027608b409a810902220464090851703da0c8c18d81fd03c2098410d815f01fe055c113814f045e051c085813f022604e408d81330256048a28bc003001e079c11e823b024604cc08d8139022604fc0858147045e053c113815701fe057c10d826103c20c7c0fe45158002002c001800f000e004c18781db03ce141c0b7816902c6056c0a9814b0286092409a851501fa14640988245027e051c0a7815702be145c0fe831f064607840f6823d0246046c089810b045e146c1dc832d0402076413780e302da08340b380e902c208540ac80f102a2086c0a480ff0282040c123822d0266042411d81110242046228dc001001600540038013000a00441878313051e005c019803503b6079c10580e5036e0754283850d01b6037416381e5044a089c11680ff0212086c08880f102320854090823701d2083c11d820d03ba04cc12080e3048e07bc0ec814106b60d4c1aa8327029212740a88073012202ec0ac80850136031c0b0806100e2021c060816702da09a40b9826f02f2080413983ed0762060c13c84f704fa10ac0c684ab03260ccc254828706ba06bc25a84b103ae114c22a835903fe08140f582cd059e0b4c247451783ce141c0b7826304c205840b6815904de054410081490282091c099812b0a2e048c117811b0226042a28cc0010016000c007830f0626076c0f385130456041c0878117023e04a411c812103da046418d811103c204241168103044a03fc0f2821b065a03c40ec821501c603a410645178002002c00480150006003c0038013000a00441878313051a0a3c14e8017004a076c0f3820b01ca06dc28680db01ba0b1c14983ed07760ee41d881e5044a089c11680ff0212044408c8121025208ec098823f03da09140f782db06360b6416b813f04960d6c0f0814703e6086c0a780f102ae095c10a815f01d2083c130820d03ba05b4071835306aa05cc0ec8179064e09cc24e818300e6024405d827d010a026c063818d00c2019c0388087011603040c984f7050e10ac218819f095611a425482d106ba07e425a84b1076a11641a284d309a20df40e384cc8a2b000400580150006003c0038013000a0044187828f002e00cc01a81db03ce082c07281b703aa1404077850702de143406d80dd058e144c1158107021e045c08f80f7043203c40f0821506360c7c074820f03da07f410681dd0472098c071813102c207641228159064e0cb409f8151028e05240a7814102ae091c0af8133047e098411d81ef02da09a411a835b06a60d540b9826f093a05e41008073012202ec13983ed0762021404d80c7030609e40308071010e030413e84f7031a10ac0c984ab050e0ccc25481af06ba12d425881d708a611541ac81ff040a07ac16682cf05a6123a289c0010016000c007830f06220c4c0ed850101de03d407d8101044603f428281e501ee0cac19680f103be076410a80e301d20832288c0010016001c0098313062a079c28080ef01ea03ec1e083bf03e207941228223026208ac11c8107023e045c087450f8002002c00480150006003c003801300220c3c1888313062a0a3c1ce8017003e00cc01a81db03ce082c0728037036e0754144850101de03d407d850702de143406d80dd058e05fc13a8183040609f420c843708260f041df8415031a07f40f881e503260a0c131850b04460a1c1048161024208ac0d081af07f20bc40ac8119020e07b40a881110466043c0a48109022e0504116811f046a091c1128239047e03f428281ef01ee0cac1ad80f103be0854074820f041a0774071835306aa0764193849d012202ec04d80c7010e03042558347096612c40eb81bf06be0d740f581e905a60acc24882a308d5143606c80d68a17000c007820b006e0a240948131048a04fc0a3814f02ae057c28482090506063413e818302fe05ec137816d02ce09840b081fd02b20c8c0a881ed029208ec0a082470265142600480150a0e05bc1fd83f903fa07b4131823b02c204cc0ac824702a205240a04507800e004c1ce839f041600dc1448195031e05d40bd850704060fbc1e18207040209fc1388185030205f2283c00700260e7c1058037051206540c7818b030e09dc13a817d030a09c413f820107da081a282c003001e140407780f501fa087410c81e306320782281c003001e1404077831f064207840f1821f04311406000800b061e0c440ed80e501ce03ac10980e903be083418b80e303b1) (ReplayFast.packedGroup 6 0x61408881890232063409082830a12082228ac0010016002400a8003001e001c0098005061e0c441898315073a076c0f3820b006e0a240ca818f0a0e05bc28680db04fe061428a85050a161014203843308220d2c1c184030406077c13a817b0a06078418c831f052e078c0fe826302c205640a881490282148c0f88247026604ac091811b0226042c117851b03ca0ee4196820103b209bc071816d041a0984074815f042a055c078814f01ee051c10f813f020609141168131021204a408881210231146e000800b000a0044187828f053a005c01a81db03ce082c0728037036e0a24283850d01b603741128227045a087c08480f7022203c408c82150242083c09481dd026208fc12281ef027e092c1aa8147049e07cc0a7815702be09840b6826902e609bc0bc820104e60ec40c1827d031a064c1418287041206740d882f10a3614740ff838d0942024405d809b018e021c06084ab096a0f141e481d7092e0b940fa45238002002c0038013061e0c4c0ed81e707760d8c1b3820103b2079413780e302da083413080e902be08540ab80f1029e03dc0a3821f027e089c09c822f0266042c09581130246046a281c0010016000c007800700260c3c189831503b6079c28181f107760d8c1b3820103b2079413780e302da08340b380e902c208540ac80f102a2086c0a480ff0282089c09d822f026a042c0968113024a046c08e8123022a04ac0868133046204e4114813f0442051c0f1814f0642055c0fe826102bd140e000800b0006003c0038013061e0c4c0ed81e70a0607941dc832d0402076413780e302da08340b380e902c208540ac80f102a2086c0a480ff0282040c123822d0266042409581110246046408d8121022604a40858131045e0914082813f0442051c0f1814f0642055c0fe826102bd140e000800b00120054009800500220c3c147829d002e00a401a81db03ce082c0728037036e0a24283816f0a1a036c06e8225045a04240888119024204a40988245027e051c0a7815702be140c0b6826902e609bc0bc820104e60ec40c1827904fa06340c98283050e08240d781b107f60b8c17881fd04c605840ac815102920504125824703e604cc11f812b03de048c08d8113021608bc11380ff043603c410a820f03ba0d5428b81ff071a0e242508091015602ec04d80b9018e021c04f80c1095612d41e283cd0796075c24b84bf0396113c2904517800e00cc0ea850d01b60b1c18182cd09220b14246450383ce059c130816103fa05642818151044e052411781410216091c0898133023604ac091450b8002002c00480150006003c003801306220c4c18a839d03ce082c01b82890a0203bc283816f02d2058c0ad81530296050c285840d081e10d4209837f0406077c13a851902f604c428b81f10492091409a813f028e053c0ab815f02ca05ac29181ed07f20c6c18e820903c2078c1418219043e063413e818304e605e40b9826d02da08040b383b902c207940ac822702a208bc0a4810b0282044c123811b026604ac09145238002002c0038013000a0c3c189829d03b6079c10580370512143406d823d0246046c089810b045e148c0f283b9065a08040ec826f04da038c0b6826702f208340b3827301d205840c18279042a056413e80f102a206340a481930506050412582870412091c0f9819d035e0b8c1788133047e08ec0f7812102320444084822d020603fc28f821b03c1148e000800b000e0014008830f051e0a7401981db03ce082c072803703aa0a24283816f02d2058c0ad81530296143406d82c7044a089c11680ff0212044408c8121047604cc120824703de0504126814903e605440ac816102ce05b4134817302f209cc0c1827904fa06340c98283050e08240ce81af05c60bc428f81e1043603c410a820f03ba0d542908303059a1244162848c8a430a3c00b8027006600d40db81d50a1a036c16381ff071a0e2425080bb018e031427084db03ae11440e48205059e123228fc0010016000c0078011061e0a3c00b8027006600d40ed80e5036e075428680db058e0c640f1821f01ee03c410a820f03ba0d5428d851d03fe0e3425080bb018e031427084db03ae11440e48205059e123228ec001051a0aa417484668a370004146801d071206f40ff82e908cd145e000800b0006003c0038013061e0c4c0ed81e707760d8c1b3820103b2079413780e302da08340b380e902c208540ac80f102a203dc0a48141027604d40968125023a045408682310452145c0f6823d0246046c089810b045e089c07f821f0436078c18c81e08a2f000c007831b063a07840f182210435142e000800b0006003c0038013061e0c441898315073a076c0f3850b040609d40bd850f03e20eec1b1836506ce08040ec81df03ca09bc071822502da0834116816701d204240b0821502220564078811902a204840a48141027604d40968517024a07b408e831b063a04540f081e3021a086c11882290441143e000800b0006003c00380130626079c28080ef0a0e05bc0b4816302b6054c0a58143049204d4287822d0212044408c8121025204c4122813f028e053c0ab815f0a2205b413782010772079428d81ed06460c6c18e81fd03c2078c131821902c2087c0ac822702a208bc0a4810b0282044c123811b026604ac091451b83ce141c0b7823d0476)) (q (ReplayFast.packedGroup 4 0xe141af835d0a4207ac0f481cb05a60acc233829108d51446000800b00120054001800f000e004c008830f06220c4c18a828f053a0e741cf8017006600d40ed81e70416039401b81b703aa0a240ca818f0316141c0b7850d01b6037416385130456041c0878117023e14541038439083e10741f583e907da0fbc0f881e50402080c282832b03be14640b6826904de05ec13a818504f606240c6819305060a1c10481af07f60fe4178850903fa07b428b8121046a098c11c81ff02320584098811102b209140848151045a05241128141049603f412381f301ee08fc07881ef042a0d6c1c5820f03ba0e341aa84a10176031c06084b50962075c2288359040a07ac16782d309251466000800b00120054001800f000e004c18a839f03ce140407785130456041c0878117023e1454103841f083a0fac0f8851901fa08640f0831b063e07b40fe823904c204c40af824502ae04fc0a781468a3300040058009002a000c007800700260c441898315073e079c28a8207083e10741f583e903e20794282832b03be089428c822d026204241228111027e04640a38121029e14440af81568a0b00040058009002a001c0098313062a0e741cf81e7041600dc1448515040e10e420f841d07d60fa41f781f103ca080c282850f044a05ec11682750212) (ReplayFast.packedGroup 3 0x2002c00480150006003c0038013000a0044187831106260c54146828f053a0e741cf801f0052076c0f3820b01ca00dc1448195031e062c28080ef0a0e05bc28680db058e144c1158107021e045c08f8515040e10e420f841d07d60fa41f683ef03e2079410082030a0a0cac0ef851902da09a4137817b04ea061413d8189031a064c1418287041206740d081af07f60fe417182f10a1207f40f68517024208d4131823902320584098811104660564122810902a208b40a482250282092c07e824703e603dc10c823f01e207840f78215041e07741aa8511037e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000000000000000000001001000140042000090000000010000010002001260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000001001000140042000090000000010000010002001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x516)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x11e401c804500811466002801106760cc41e382eb05ce07fc0fc845107ea0ed427684e50132026c0464517800a00bc0e882cf05720b0418284868a2b002400a8003001e001c009829d073a0e7c1058037051214240b7816902c6056c0a9814b0a1a080c0a0824d029209440f9815104aa07d40ac816102ce098c0b6826902e605e413981830a2a10cc20e8383040e07f413e83fb031a0a0c104451580120054001800f000e004c1ce81e7041600dc144850d040607b411e823b0246090408d81ef0226042c1178227043e14540fe83fb0642078c1a9835d0a2210e41f6820904020a0c137818d02f606240c282748a2b002400a800f000e004c002839d073e00bc1058037051206540c7850d0406103c21a841f0812081c13f827d030a09e40c6827503260a0c0bd8287041209bc0d581ad03620bb417882e3040214540e882cf05720b0418284868a2b0014008828f06760f1c00b8035036e08141ea83df0a2a145c25180c901a2033c27681d708a2125c17581fe8a2f00741c481bd03fe0c0c16682eb055a11fa28ac00500220cec1e381f707ca13ac265807f010a0192285c0010016002400a8003001e001c0098005061e0c54146829b051e0a741ce839f0046082c01b82890a1205bc0b4816302b6054c2868203063e0a5c28581fd086a107c1c18409040e07b411d8133048e05040a4825102a207d40ac816102ce05b40b9817904e6060c13e818d03260a0c1438209033a068c0d882e505da0bc423a847308ce125c0e2829f08de0aa4182803908f20114020450b8002002c0048015000e004c002830f062a0a3414d828f053a0e741cf80210046082c01b82890a1205bc286820304c609840b0816d02b205cc0a881790292093c139814103ea060c1238133047607b4219841d040e09f40c6819305060a1c104819d034606c417282ed05e211d42398467092e071414f81c108de0aa4182803908f2011402045018002002c001800f061e0c4418a81db0a2603bc07e80f7043203c40f083190636140428581f103be0d8c10a81d901d2083407145138002002c187831103b6039407380eb042603a40ef820d062e038c0ec45018002002c001800f061e0c4418981db01ca039c284816f06320c7c28581df0426085407780e901ea083410e80e303c607641c0832d03fa0794131850102c2091c0ac814102a20522285c0010016000c007830f03b60cac18b81e303b2087407180f5041a03bc07580e88a0300040058009002a000c007800700260014008830f05360a3c14e839d0042076c0f3820b01ca039c01b8289032a063c0c5850902de14341018213042a03bc074820f01ea08340ee80fb043a038c1b5822303c60764070822b069a0e04193810703da07f40878263022e058408f815904720544098823f029209140f7813f04960d4c0a3824f03e6053c12981f502ae057c130816d02e605e413981830a1e034c06a835d0a2210e41f6820104de05ec13a818504f606240c6819305060a1c10481a3035a0b94176850108ea11cc102829f038207dc1f2850a8a2300540038013000a0044147839f06760d3c00b820b006e06dc1448195031e1434103827f04fa09e40c68193050e06b4280820507aa128c03980bb010a031c03880c109ee115425a4501800a0044147833b069e005c011802f006a06dc0e882cf057e0ae41608483090e07140eb84a3096a02ec06380c08a1f070c06b450d8002002c00480150006003c0038013061e0c441898315073e076c0f380e501ce106c21b841308220fbc1e083bf0786105c10381f103ca0804286818d04fa060c0bf817b04de05b40b3816102b205440a48141048e04cc09581230236044c085822f044e143c0ef821301de03d407d82230456041c0878117023e140407e821903c20c6c18f81ed03fa08e4130813102be09140ab813f029e051a280c003001e079c1128501045a0c8c08481fd0222098408c815f0242055c094814f0262051c09f82448a1f00040058003001e0c3c0ed832b062e0764071820d01d203ac07780f50a1e078410c80fd0a0e0c74280450f8006003c18c831b03c6140410e450d8002002c00480150006003c187831103b6082c01b82890a1205bc0c98283050e08240d183fb07f207f40f6826302c205640a881490282140412380fd01ee03c428581df06560c5c0ec80e3041a03a407580ef01ea086410e81e10632078a285c0010016000c007800500220c3c14d828f053a0cec00b802303b6079c07280e7036e084c10a80ef01d2083c07a8219041a077407d821d03c2038c1b582230632076411581e3064e041c0878117023e08e4098823f048a07bc09f824b06a6051c12781f304a607d417282ed08e611d414f81c503ee128c1b68073099202140324509800e004c1ce839f041600dc1448195031e05d40bd850904060fbc1e18207040209fc1388185030205f2284c00700260e7c1058037051206540c7818b030e09dc13a817d030a09c413f820107da081a283c0010016000c007831101fe087c10d81e301e20cac10a81de8a0b000400583110626040c11280ff03ca086c19780f1042a077a281c0010016000c007831106960d340ef81e3042a088410d80f08a0300040058009002a001c0098313062a079c20883c1077e07b40f881e5048e0894099822d0476042409081190221) (q (ReplayFast.packedGroup 6 0xc0078311062a079c284816f0a02143c28583fb07f207f42838263063205840f081590a0a086c0a8822d01e205240848215028204440ef811906960d9409081ed03e208ec12381328a0f00040058003001e0c44287850706960d340ef81e3042a087c07b80f08a07002400a8003001e079c28583fb07f2040c28e822d03da04241c1811103fa04642818121026204a2285c0010016002400a8003001e001c0098311073a079c105803705121434101850f0a1610d41bf83810706146410481df03060a0c10a817f04e60634078817b02f2145407b816d0a36059c28e816103da056418d831d02a207840f18149043605041108517020a04cc117812b0216048c08d81128a1700040058009002a000c007800700260c541ce839f03ce082c01b8289032a063c284816f0a1a080c280850f0a16081c13f818504ea05ec28884330a0e0c74190831903da07f40f0851f04c614140f88161045a056408481510222052408c81410242091c099823a8a0f00040058003001e001c0098313062a079c284816f0a0204041158107021e045c08f850703da08e4098851d0a26078418f81fd04c605840ac81510292050428f81f1048e0914099813f0476051c090814f0232055c088815f02120984116816d044a09bc0f283b90401147e000800b000e004c18981e70a020eec1b3820103ca09bc112816d045a0984084815f0222055c08c814f0242051c11d813f027204ca28ec0010016001c0098313062a079c081822d0212044408c8121047604cc28e81f107760d9c10081e504de089c0b6822f02ce042c0b0811302b2046c0a88123029208f40a0813b02691476000800b000e004c18981e70a1205bc0b4816302b6054c0a581430492091c09a8141047a052409181510236056408981610216059c117816d044e09bc0f283b90401141e000800b0006003c003801306260c540f3850902de14042878323063607f40f082630a0a144c0b0822d02b204240a88111029204640a08121025204c428181f107760d9c10081e504de089c0b6822f04c2042c0af811302ae046c0a78123028e04ac09f81390265140e000800b000e004c18981e7048e0914099813f0256051c091814f0236055c089815f02160984117816d044e09bc0f283b904011446000800b0006003c003801306260c541ce81e7041600dc144850d0406140428782090506063413e8515030605b4139816702f205840ac81510292050428b81330256048c08d8113021608bc288832306360c740fe81e104c21414289815f045a089c0ab810903ca053c0888367028e04640f8813f0242091409881288a2300040058003001e001c0098311062a0e741cf81e70a1a1404080822b020e043c08b811f024e04bc287851103e2090c09e8145029a05540ae850301fe141c190831909fe07841a5821b03be03c410a45078002002c001800f000e004c188839d073e1434287851303c20c7c27f834b069a077c0f18215043e03dc07845138a2603bc28785070431140e000800b0006003c00380130626079c0818227045a079408483b90222080408c826d024205ac12f81fd063e0c8428181e08a37000c00780ff043e086c0f1831903c11446000800b0006003c003801306220c4c1ce839f0a1a143c1b2836703be079410a822701e203fc07b821b043e078418c831f03c60d3427f45178002002c0038013062a04e4123813f03e2051c1dd814f0402055c136815f02d60592281c1e70a1e04ac11d812303da046c2818113020a042c117450b8002002c00480150006003c003801306260c541ce81e7041600dc144850d0406140421c841d07d60fa41f6820903e207941008283044a06341168189021206140888275023205ec090826f025205b40988167048a058409f8159028e05440a7814902ae05040af824704c204cc0fe823b064607b2287c0010016002400a8003001e001c0098011061e0c4c18a828f053a0e740ed81e70416039401b82890a1205bc0b4816302b6054c0a581430a1a080c28980ef0a0203a4107820d03ba038c1b581d901c20cb41b1850f03ca07c406980d501b20894124833701b6037411681350212044408c8121025204c4122813f028e053c0ab815f0a160c8c1a483f906360c740f082190a2e05b40b9817904e6060c28c81fd04c605840ac81510292093c0a0824b03ea091c0f98133047e04ac0f781230236044c085822f044e087c0f1835306ba144421c83ed04120804141826f031a05ec0c4818504e914660048015000e004c1cf820b006e0a2421a841f0412081c141818d04f9145e001800f03ce059c130816103fa05641c0815103c6052410f8141044e091c1178133021604ac0898123023514560038013073a0e7c286820302e609bc0bc820104e60fb40c1827d040d142e000800b00120054001800f000e004c002830f062a0a6c147829d073a0e7c01081e7041600dc1448195031e14240b7850d0406144c077850b03c2086428a8247026608fc095823b03de048c0f6811b086610741c1834d0226081c085827f045e06141138275043e05ec0f1832103fa098c130816102da09a40ac825702e609bc0a88179040205241278273049607d40c1827903e609f40c6819305060a1c10481a3035a06c417682f105c6145c10283d507be14642398475092e070414f830308de) (ReplayFast.packedGroup 3 0x2002c0048015000e004c1898315073a0e7c0f3820b006e0a240ca818f0a1205bc28682030a02142c1fd83f90a1e05ec13a818504fe081c20f841d07d60fa40fe81ed03e20794131822502c208b40ac810902a204440a481190282048412381330475143e000800b00120054001800f000e004c189831503ce14240b7850b07f60fe4287851d03da0e0c0fe826302c205640a881490282140c0f883bb06ce08040f2826f044e05b411782610216057c08981570236053c0918147025604fc09c81328a1f00040058003001e0c4428780ff0a0e0dfc1c081df042a03c428d80f68a0f00040058009002a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000000000000000000001001000240042000090000000010000010002001260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000001001000240042000090000000010000010002001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x516)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x5640a88149028214040f6841107060d3410181fd04ea09840bd815f02ae053c0a3813f0a3204041158107021e045c08f8127025e146c100826f04ce097c0ae8155029a051409e8137048604c40f8812906ce04840f28119044a0444084822c8a370004005800700260c4c18a81e707760ee40f881e5048a0894098822d02520424090811902211466000800b0006003c18781db03be0394073821301de03d407e821d0432078c18c81e08a0300040058009002a000c007800700260c3c189831507fe076c0ef81e703fe0394073821301de03d4283813f028e053c0ab815f02ca098413381fd070214040bd826f04020eec1dc81f103ca091c099823b024204640888109045a089407e821d0432078c18c81e08a2f001c009839d0a2a05f40ba827102f6080413a83c3040514560048015000e004c1ce839f080200dc0da8503030e1414103818104ee0614101827f086e063c14282088a27002400a83ff07fa10d421981fd03da0984283815f027e055c0a781468a23036406b450d851e005c0db820508aa0f7c1ea84ed0946033c06880c88a17000c1478017036e0a5415282a70a16128c06480d1019e1434287820508aa13b2287c2ff0066075418682cf091d143617f802d006607540e783df091e0c34102450b80020014145829b004607141ea836f040a07d415f84748a130004002801105160a3414780170036008c0138029036e06ec28480d301aa036417c835d01b60374163829706b610c4232846703920b240e581f9076a142c25181c507aa081418682cf05721212285c0910176026c063808b0182134c1a284b08a130004008828d051e0a7400b801b004e06dc0dd80d701b6070c16380e108ca0dac1b783b303920b2c24e81fb01560dec05c809f0971141e000800b061e0c4c18a81db03be079c09c81330476048408c8111021208b428381e506ce0cb40f881d9048a038c098820d047203a408f8215022e03c408780f7020e03f411581008a0f0004005830f062a076c0ef81e701ca039c10980ef01ea03ec1118225045603f408380f7021e03c408b8215023e03a411c820d0262038c12281d906c607c2282c0010016002400a800700260c3c1898315073a0ffc1fe81db03be079c0ff80e501ce084c07780f501f6140c0c3841f083a0fac1f483ed07de07f40f681f103ca0804101822304ee08ac0be810704e2043c134811704c2047c0af823902ae04c40a78245028e04fa281c009002a001c009839f080200dc0da81970322062c140818f040e0a1421c82088a03002400a800700260e741cf8401006e06d421a841f082608241038203050a09d40c7827f0309) (q (ReplayFast.packedGroup 3 0xe7c20083ff07fa076c0ef81e703fe0394073821301de03d407d8037036a140c28282070a22036c163851502fa05dc1358517030a09ec13f818f032a0a140cc8209033606740d181ad035e10d4219851303fa07b413482630a0e09c40b0813f040205640a383bb077210ac0a8814f03e207940a4824f02ae095c11181410496096c115824703e6041c099810f0476045c090811f023208e4088823f021207bc116822501fa146407b821901e2078410a80e9041e08340ee80e306aa0d4c0ec83270a16143428482a30a1d145e000800b00120054001800f000e004c1898315073a0ffc1fe81e703fe145c134816702c2) (ReplayFast.packedGroup 0 0x40058009002a001c0098011061e0c4c18a828f053a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x100000000000001001004040082000091000000010000010002040260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000001001004040082000091000000010000010002040260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x140406d80dd058e14141038121046e08ec0998247028209340a481f302a2056412c816104ba059c0b6817304de05e410082730762060c13c827d031a0a0c0cc81a9035e06cc2478491059e073c15b82b507e20b4410281f907c60ed4272807d017a0214063806300de030c26a84d106fa0d0c1a284f503f60bdc23e82a1093206e40f581bf09591436000800b0006003c0038013061e0c4c0ed81df03ce0eec1b18367040207640f2826f01c605b4106816701d2058410a815901e2054407b8149028204ec09a823d0246046c089810b045e089c07f821f0436078c18c81e08a1300040058003001e0c3c0ed81df01ca039c10980ef01ea03f410e821903c60c640f045078002002c0038013061e0c4c18a839d03b6077c0f380e501ce084c077826302c205640a881490282141c0f0821901fa1424101827502f614340f283b906ce0cb410081f103b209bc071816d041a0984074815f042a055c078814f0436051c07f813f020609141168131021204a4088812102311436000800b00120054001800f000e004c18a828d059a0e7c17f83fd0616006c01981e70376075428080db058e14141038225045a04240888119024204a4098850d03e2091c1228133027e04ac11d8147024607b40a7811b069a055c089815f02160984117816d044e05cc10f817903c609cc15582f3030609f40c682830332066c0d781b308ca123c14c82b709311436000800b000e004c18781db03be079c1dd83630402076413780e302da083413080e902be08540ab80f1029e086c0a380ff027e089c09c822f0266042c09581130246046a283c0010016000c0078007002600141878313062a0e740ed81df03ce0394073821301de03d428080db06320aa414b850703c60874284820304ea05ec28681f107760d8c1b3820103b2079413780e302da083413080e902be08540ab80f1029e03dc0a3821f027e089c09c822f0266042c09581130246046a286c0010016001c0098011061e0c4c145828d051e0b341cf82ff061600a4016803303b6077c0f380e503aa140406d80dd058e14141038247026604ac091811b0226042c117850d03ca0894113822d043e042407b811101e2046410a8121041e04a40ee8131048a04fc0a3824f029e055c12b815f04c205b40b9826f02f2080413983b1030609e413e818d050606640ce81af08ce123c24881cb05620abc16781cf07e207e40fa8205076e0f5c1f0836b09ca130c05380b901611436000800b000e004c18781db03be079c1dc832d0402076413780e302da083413080e902be08540ab80f1029e03dc0a3821f027e040c122822d02620424094811102420462285c0010016001c009831303ce08e411d81310242091408c813f0222051c084814f045a055c112815f03ca09841dc816d04de0802284c0010016002400a800700260c4c18a83fd03ce10441e083bf03da07c40f28247044a04cc116823b0212048408c81108a0f00040058009002a000c0078007002600441878313062a0a2c146828f059a0e7c17f83fd0616005c014803303b6077c0f380e501ce084c07780f501f606dc0ea850101b60b1c2828207069a0e040f6850708320f041df83c3082e07c40f28201048e088c099822b0476041c090810f0232045c088811f021208e41168131047e089412281ef01fa04fc07b8147049e03c40a7821502ae03a4107815f041a077413080e306a60d540b681d904de0c9c0bd817f030609e413e818d050606640ce81af08ce123c0e582af059e07d410283d706d61314251808901360242283c001001600540038013061e0c4c1ce81db03be079c282820309ee09d403880b502f6021405c807300ea020c04e80a50a0e0eec1b18367040207640f2826f01c605b4106826101d2057c10a815701e2053c07b814701fa04fc1128139045a04cc084823b0222048408c45078002002c003801300220c3c1898315051e0a741858017006600340ed81df03ce0394073821301de03d407d81b703aa140406e81f1048e04cc11d812102320444084822d0a0e0ee40f2849b0446089411580fd020e03dc08780f1022e085408f820f04720774098823f064e09140f7824b06b60d4c1aa81f309460f541b784fb01c212d40e1835d01a9141e000800b000e004c18783bd03b6077c0f385050402138c137832d02da076413080e302be08340ab80e9029e08540a380f1027e03dc12280fd0262040411c822b023e041c08b810e8a0b00040058009002a000c007800700260014008830f06260c54145828d051e0a74166839d05fe10041ff83fd0616005c014803303b6077c0f380e501ce084c07780f501f606dc0ea850101b60b1c28181870872107c20e83eb07d20fb41f7820903fa07b40f881e50402080c1118277045605f40838271021e05bc08b8263023e058411c8159026205441228149027e05041258147049e091c0f9814f026608fc0ab8257047607bc0af812104c204640b6811104de04240bd822d04ea08940c2827b01fa08740c480f70432063407881e10506085418c82a9052e0664074820f03c606740d7820d03ba119c24780e306a60d540e582b1055e0b3c0ec81f903ea081419383d907c20dd41b584a30986024404d80888a07002400a800700260e7c2008037036a065c0c8818b0502063c103828508720822280c0d901ad) (ReplayFast.packedGroup 6 0x5bc131816102b205440a481410a1a04fc1258147049e07cc0a7815702be09840b6826f04020eec1dc81f103ca091c11181330456041c0878117023e08e4285823f01fa14240f780f701e20854074820f041a0774071835306aa0764193850501be07d428881c306de116406a84a306ba02ec25a80c701811416000800b001200540038013000a0c3c189831505160a34166839d073e0ffc1fe830b03b6077c0f380e501ce084c07780f501f6140406d8505040e141c21b84350866080c0fe81ed0a0609d40bd817502de098c0b0815902a205240a0850d027e051c0a7815702be09840b6817304de05e4100827307760ee40f881e5048e088c099822b020e043c08b811f0a1603f410c81e105520a5c28782af08ce011c0ce80530332013c0ca847f031e0aec13f827904091446000800b00120054003801300220c3c1898315051e0a741ce83ff07fa005c0ed81df03ce0394073821301de03d407d81b70a0e10dc21a8433040607f40f6850304ea05ec0ba816f04c605840ac815102920504286813f0496051c12781f3029e055c0af826102da09bc10083bb077210ac0f881e5048e088c099822b020e043c08b811f0472142c11f80fd0a1207bc07b80f1042a03a4107820d03ba038c1a9835503b20c9c0fa836f06d60ecc25184c30122026c044450f8002002c0048015000e004c008830f06260c54147829d073a0ffc1fe8017005e076c0ef81e701ca039c10980ef01ea03ec0db8507086e10d4219820303fa07b4281827502f605d40b7826302c205640a881490282143409f824b028e07cc0a7815702be09840b6826f04020eec1dc842b03e207941238223026608ac083810f022e047c11c850b047e03f428481ef01ee03c410a80e9041e08340ee80e306a60d540ec832703a20f7c22a83d509da128c06780d101911436000800b001200541878313062a0ff40ed81df03ce141c21981ed027204cc11d812102320444084822d0a1a07941b3832d03e2076412280e30262083411c80e9023e085408b80f1021e03dc08380fd04560402286c0010016002400a830f062a0ff40ed81df03ce0394073821301de03d407d8507086607b41118225045603f408380f7021e03c408b8215023e03a411c820d0262038c12281d906c607c2281c0010016002400a8007002600441878313062a0a2c146828f053a0b341ce839f05fe0ffc1fe830b002e00a4016803303b6077c0f381b703aa140406d80dd058e140c0c38505040e141c21b84350866080c0fe81ed04ee05f40c2827b04fe063c0ca8199033a06ac0d7848f09220b3c0e783f1067e0b44102842d0a1a0804138816f04c605840ac81510292050409d8135047a048c08d8113021608bc2878139048e04fc12581f1049e07cc1d483ab075a0d8c1b381d903ca038c113820d01fe03a407c821501e603c410b821b042207840ee82a907aa119c25d81cb055e02540fa84c701360222287c0010016002400a8003001e0044187831305160a34147840107fa00a40ed81df03ce140406e8507086610840f681330476048408c8111021208b408180ff01f203cc10b850f03ca0cb40ec80e3041a03a4108821503ba03c41e780f7043603f410f81e102020c64154822b03c6119c08381cb055e043c06f81170386047c06a8239047e07bc22a835306ba13e425a808f0136024a287c0010016002400a800700260044187828b051a0ef420083fd0052076c0ef81e701ca039c10980ef01ea03ec28080dd0a0a141c21b8433084207b41118225045603f408380f70432043c07881e1022e0854154811f01d2119c11c820d039608fc07181ef03b21154196836309f2138c040808500d51436000800b00120054003801300220c3c189831505160a34147839d08020ffc1fe802903b6077c0f380e501ce084c07780f501f6140406e8503030e141c21b84350866108410181fd03da09dc0be817702e209940b1815b02a6052c0a183bb07720ec40f881e50492088c1158107021e045c08f82390a1a08ec090811902220424116822501fa142407b821901e2078410a82a901d2083c233820d03ba072c15780e3079e037c0ec81c3064e03542878247047e07bc22a835306ba13e425a808f0136024a287c009002a001c0098011051e0a741ce83ff002e06dc28181870a0e10dc21a820303fa09dc0be817702e209940b1815b02a6052c0a0824d04a207cc0fa83d507660dac24f84e50122026c046450d80120054003801300220a74166839d08020ffc18580230052140406e8503030e141c21b84350842080c0fe827702fa05dc0b8826502c6056c0a9814b0266090412381ef0282093422a83d3029207cc0a8825504b207e41da84e5011a029c04d80b9013202dc27884ed09f20f9c0e281cb03ee0bd42404507801200540038013073a0e7c2008037036a14141038209050a063c13f8185030205f4283816f02ea09c40bd820104ea0f0c10145078002002c00480150006003c0038013061e0c4c18a839d07fe0ff40ed81df03ce05a40b1815b02a6052c0a1850703fa103420983810706102c10181ed04ea05ec284850d03e2092409a823d0a1e04640888109045a040c11280ff03ca0cb40ec80e3041a03a410a80f101ee086c10f81e10632078a287c0070026004414e82cd073e0ef417f830b0032007c016803303aa)) (q (ReplayFast.packedGroup 1 0xc4c18a828f053a0e741ff83fd002e076c0ef81e701ca039c10980ef01ea03ec0db850101ba141c21b84350866108410181fd03da140c13a817b02ea) (ReplayFast.packedGroup 0 0x40058009002a001c0098011061e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x4000000100000000000001001004040082000092000000010000010002040260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000100000000000001001004040082000092000000010000010002040260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xe741cf840107fe0ff40ed81df03ce06140c0817d0a1205bc0b4816302b6054c0a581430a2a07f4206840f086a107c20983810706102c1048207040614640f682750a2205ec116810902220464090823b0266143c0ec80e3041a03a410a80f10a2e1474100826f02da059c0b0815902a205240a0813b026a140a28ec0010016001c0098313062a079c1dd83b903e207941248227026a08bc11e810b0246046c089451781fe145a287c001001600441878313062a0a3c14e82ff004e00cc0ed81df03ce03940ea851301b60374163832d06c607940f88249048e04d41208141049a08f40f7814903e6048c0a8811b02b2096408981610216059c117816d044e05cc13780ff0a2e05e410080f104e608540c18279041e09f40ee818d071a0e241aa8283033206bc287830d059e123c24981c905920fc426d81f9012e0ed404d808b09a9143e008820508a20f8c1ef84e109da031406380be8a2b00040058009002a000c0078007002600441878313051e0a741ce840107fa005c0ed81df03ce0394073821301de03d407d81b70a260374131816102b205440a481410a2a07b4280812102320444084822d0a1e1474101827502f6148409f824b028e07cc0a7815702be09840b6826f04020fb41dc81e50446089411580fd0a32041c07b8381021e03c408b8215023e03a41078239041a077411f80e3071a0e1c0f781d906b60d5419384a300e6024405d80850136031c038808f018213dc229842b086212d427c835d084a035407081c28a430004005830f06260c540ed81df03ce147c0ec80e3041a03a410a80f101ee03f40808225045607940838367021e07c408b8245023e04c411c451f8002002c1878313062a076c0ef81e701ca039c10980ef01ea03ec196836303ca07c41118245045604c40838239021e047c08b451d8002002c0048015000e004c008830f06260c54147829d073e100400b81db03be079c07280e7042603bc07a80fb036e106420d843707de0f041df83c30412081c0f881e50402088c112822b01fa146408380f7021e03c408b8215023e03a41078239041a0774098823f01c60e1c12281ef03b204fc1258355064e051c0f9814f071a055c251815f04b602ac0648261017203440b6809f0152033c137817b02fe060c13c827d031a0a0c0cc81af0a36081422884ee8a37001c009829d077a0bfc00b8027005e00cc0db81d50a26036c163830d03a20b3c24784e703920b2c260837b03f5143e000800b000e004c18a839d048e143c0f8817b078209d41014501800e004c1ce85010476080c099827502f6143a28ac0010016002400a8003001e001c009830f06260c541ce839f0802076c0ef81e7080a101c219841d08220d341048207040609d40bd850f026604ac091811b0226042c11785190a2a0804137816d04c2057c0ab814f028e04fc288822d0212044408c8121025204c412281f106c60d9c0ec81e501c6089c10680ff0a2e03a407882148a230004005830f0626076c0ef8103044a03fc28b81e501e20cb410a81d901d2083407145158002002c0038013061e0c4c18a828f03b6077c0f380e507760ee40f881e5044e089407f8517045a03c40848215022203a41078119041a077409080e30252076428a85108a3300040058003001e0c3c0ed81df01ca039c10980ef01ea03f410e821903c60c640f0451180220a74098823f048a07bc09f824b07120d540a381f3029e0e340ab851102be09e4130827302da05e40b94515861a0b3c28a45178006003c07b821b043e078418c81e28a2b00040058003001e0014008830f05160a34147829d05fe005c01380290066076c0ef81e701ca039c10980ef01ea06dc0ea851301b60374163851503c20c6414b81e3043a087c11280f7045a03c408482150222083c08c81dd024204a4098823f048a07bc09f824b07120d540a381f3029e0e340ab825702be096c130816d02e605e4139818304fa06341418199033a06bc249848f07e20b440e482a5059607e423381fb076a072c1bd84b9012a027c04d80b9011602bc269834509611456000800b00220c3c147829d05fe005c013803303b6077c0f380e501ce084c07781b703aa144c06d82c70432086c07e80f1044a0854116820f021207740888119024204a4098823f048a07bc09f824b07120d540a381f3029e0e340ab825702be096c130816d02e605e4139818304fa06341418199035e124c24782d103920b2c0fc81fb076a0dec25c809f017202ac25084a306d60cdc07080d50385144e06c80d68a230044102845107c60f7c25a84ed0182031c05f450f8002002c0038013062a04e4123813f03e2051c1dd814f0402055c137815f02da0982286c00700260e741cf818b04fe061c10383ed07de0804101827104ee05f2285c009002a001c009839f080200dc0da8435083e08241038285031e09fa284c00700260e740ba827102f6080413a83c30405141e000800b001200540038013062a0ffc20f83eb03fa07c4131824702c205040ac8151029114160048015000e004c1cf8401006e06d4219841d0412081c142818f04fd140e000800b06260c540f3823b047a04cc0918247023607c408983670216079411782268a0300040058009002a001c009831507fe0ff42098411078207f40f681f104c608ec0b0813302b2091c0a881490281) (ReplayFast.packedGroup 6 0x441878313062a0a3c14e839d073e10041ff83fd0046076c0ef81e701ca00dc0da81970322144c06e85150a0a142c0f681fd0a1a0f0c1f683bb0772080c10381f103ca0a0413f8187031e09dc142817d041205dc210842b086205c4132816302b6054c0a581430492147c28081c50a1207cc1c8838d01c207740e1820f01aa085407880f701fa0894116810902220464090823b0266090412381ef0282114c1ae8357029212d40a8809304b2026c28e808f09f11426000800b001200540038013000a0c3c1898315051e0e741cf83ff07fa076c0ef81e701ca039c10980ef01ea03ec01b81b5032e064428a85050a1607b40fe850d07860fb41dd83b90406081c0f881e5050209fc1118187031e08ac13b8195020e05f40cc810f02ee06b408b8171023e099411c81630262056c12281530296092c126814904a2091c0a8813302b208ec0b0812104c604640b781110a12042413d822d044a03f407b80f1042a083c0ee83db071e08140fa830d059e0bf415f84888a0300040058009002a001c0098315053a0e741cf83ff006e06d40cb81910a2a142c0fe850d07860fb41dd8203040e07c4140818704ee05f40bb817104ca058c0ad8153029614041238141049a05240f9815104aa056412c816104ba1474131851702de09ec284451f8002002c0048015000e004c1878313062a0a3c1ce839f07fe0ff40ed81df03ce039401b81b5032e064428a85050a1607b40fe850d07860fb41dd83b90406081c0f881e50502061c13b817d02ee05c4132816302b6054c0a5814304920e2c1c381ef03ba0904107823b042a0484078811901ee044407e8109045a089228bc009002a001c0098011073e0ef417f8401004e00b4019803703aa06d428980db01ba0b1c28a850d07860fb4103827f031e06541428199041206bc210842b0862145c27c8081011e021404d806d012e026426e84e103920e541cc81f903ee0b4417d848b059e073c10284ed09e60f4427445178016002400a800700260a741cf82ff0802005c0138033006a003401b81b703aa06d428980db058e145428683ed07760ee4103827f031e06541428199041206bc0eb8457040a0b3c249848f05a2072416581f903f60ed41cd84db00f602cc04280b900b6027c24d837b097114760008009002a001c009828d05360e7c2008029006e06d428980db0a2a14341f6820704fe063c0ca8285033208240d38427039607e416482d108f51406000800b00120054003801300220c3c189828f073e10041fe81db03be079c07280e7042603bc07a80fb006e06d428980dd0a2a14140f6850d07da0ee410381e504fe088c0c7822b050a041c104810f084210ac2188117023e08e4099823f047607bc0908453071604640888109045a089407e80f701e2085410781dd06aa140428e80d50136070c04780e1084a13e2286c0010016002400a800f000e004c008830f06260c54146829b051e0a741ce839f05fe10041ff83fd002e007c013802903b6077c0f380e501ce084c07780f501f600dc0db81b50a26036c06e82c70a2a0624282850b031a07b40fe82010a1a05bc131816102b205440a48141027604d411e81230236044c085822f0a2e083407181d9065a0d8c28f81e503e204fc1258223048e051c0f9822b0266053c083823b02ae095c087812102be096c08b811904c2047c11a8111046605b411c810904de08fc116817b03de08941ad80fd0a3203dc1c580f1042a083c0ee8355071a0c9c2518073015602ec04280b9018e01ac04f80a9018203142888209050a0a0c0c78199031609fc0d081a7035e081c28d83ef040609d413d820508a2140425984b503d20d840df838503d6137c27082b3072e07240e5846d03f20cf423d4511801200540038013077a10e421b84e28a2f00040058009002a001c009801106260c54147829d073e10041fe81df03ce00dc0da851301ba145428281ed01d2085407880f701fa04041158107021e045c08f82390262145c0f283a1074a0fa41b3820703e209fc1238245031e04cc11f824b050a08ec0f781f3041204841ad845302320444084822d0206144407f838b01f203cc10b821103ba0d541c6851d0136021c28080d5038603841b58429095514061478017036e0d7419c84b50946030406380ba8a2f00040058009002a001c009800500220c54146829b051e0a741cf840107fe0ff401481df03ce00dc0da81970322144c06d80dd0a2a141428581ed03fa0894113822d01fe145c08480f90436044407981e10232085c14b8121042208ec28081dd026609041c381390a0e091c0f7813f0496081c0f8835b06aa051c0f9828104fe0ea41d583af029e0e3413d818f04ae06541428199041206740d381af08a6143c102842d0a3a026c047850309f2109c0e581f905920b4423d4503853a0bfc00b802d006606dc0ea851301b6037416383f107e610bc25981f9015e0b2405c848b013e073c25d451d801e0a3c00b81b70122024c25183510969143e000828b051a0a7417f8017004e00a401981b703aa144c06d80dd058e0c34167848f0926072415282c907e212e423381f9012a072c26a809b011514360048015000e004c1ce839f080200dc0da8197032214542868271031e05f41428209087210dc10382030502061c13b45158002002c00480150006003c0038013061e)) (q (ReplayFast.packedGroup 2 0x141428581ed03fa14341e183ed07760ee4101820703e20794140827f030e063c13b828502fa08240bb8421085610c40b8826502c6056c0a9814b0286092428f8519094a089402e822d010a042404081110232048411d81330482091c0f7814108a6052427c815104b2147228fc0010016002400a80070026) (ReplayFast.packedGroup 1 0x800b001200540078007002600441898315073a0e7c20083ff07fa079c01b81b5032e064428980dd0a2a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x4000000200000000000001001004040082000091000000010000010002040260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000200000000000001001004040082000091000000010000010002040260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2b0399)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x200000000000000000000000000000002000000000000000000000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83110015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x80020 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0xd941a5837f005200bc0f281e703da07c40fe8037036a14040be817702e209940b1815b02a6052c0a182490a0a036c06e8507044a08b408481110232048411d81330482091c0f78141049a0d6c0a481f302a2056412c816104c605bc0ba827102f608041e183ed0762080c1038275030a09fc0c78195050a066410481a7085610c40e883d307be115428180e10386034c06a82f90a12026404d808d011e139427c83b5039607e416482d108f51426000800b00120054001800f000e004c0088313062a0a741ce839f05fe10041ff83fd065e0d941a5837f004600cc0f281e703da07c40fe803703aa06d4280817d02ee05c4132816302b6054c0a5850501b60b1c2838225045a04240888119024208ec0998247028209340a481f302a209540ac816104c605bc135817504e205ec10083c307da080c1038275030a09fc0c78195050a066410481a5035e06cc21584f109da0f941ee81c503ee07fc17a830b059a12642478335056a11da283c0010016000c007830f062e0cac0ec81db01c6083407480eb01de03d407e821d0432078c18c81e08a0700040058009002a000c0078011061e0c4c18a828d05360a7417f840107fe0ff418b832f06ca0d2c1bf8029006607640ed81e503ce07b40f881fd01c6083407480eb01de03d407d82230456041c0878117023e08e4098824503aa14040be817702e209940b1815b02a6052c28280db01ba0b1c21883b10a06026404d808d011e141c0f9824b049a05241238151047e056412c81ef02c2115413184f904d610940e5842303fe07e418582cd05a211ec248804b00a60142283c3b307be1392281c0010016002400a8003001e0c3c1898315051e0a741ff83fd062e0cbc1b2832b06960dfc0ec81db03ca079c0f681f103fa038c10680e901d603bc07a850102fa05dc0b8826502c6056c0a9814b0286092409a823d0246046c089810b045e089c28181e10632078c10e821f044a03dc11680f1021203b408882110232077409083d7047604cc120824703de093422a81f307be13b2282c0d901ad140e000800b00120054001800f061e0c4c18a828f053a0ffc1fe8317065e0d941a5837f03b2076c0f281e703da07c40fe80e3041a03a407580ef0a0205f40bb817104ca058c0ad81530296050c1248135047a048c08d8113021608bc11380ff0432086c07e80f1044a03b411682110212077408883d70232048411d81330482091c0f7824d08aa07cc1ef84ec8a03002400a800700260e741cf8401006e06d40cb819103020614280818f050a082421c8437040e080c140818704ed14060038013073a0e7c0c5827f030e081c13b83ef0405) (q (ReplayFast.packedGroup 3 0x441898315053a0e741cf82ff08020ffc1fe832f06ca0c941b9834b06fe009c01981e503ce07b40f881fd006e07540da8197032214040be817702e209940b1815b02a6052c0a182490a0a036c06e82c70a0e0894116810902220464090823b0266090412381ef028209341ad814903e605440ac825902c2098c0b7826b02ea09c40bd820107860fb4101820704ea0a040c2827b04fe063c0ca8285033208240d7842b0862140c102830d059e124c24782d1059a07240fc81ff076a114c21384cf09f2028405c80b68a0700040058009002a000c0078007002600441898315051a0a6c14e839d073e10041ff83fd065e) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x4000000000000000000001001008040082000090000000010000010002000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000001001008040082000090000000010000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83110015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x80020 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa341ce839f0896112401a81db03ce080c1038037036a065c0c88281030e09dc0be850f0246046c089810b045e144c06d80dd058e0a4c28a81f1030a09ec13f818f032a06640ce819f0346069c0d78469068214740eb830506060c2418382050a3e091c28281330a3603fc11d81e501f204841dc832d065e142c0798119040207640ef81e1022209c40718319021205bc106822d04c603a40b0821502b203c40a880f7029203f428b810104d208ac130810702be043c0ab8117029e047c0a38239027e0914098451f80120054003801300220a741ce839f0896112400b8203040e00dc0db81b5032e0644140818704ee05f40bb850d02c6056c0a9814b0a2603740a0824d029207cc0a8815904b20584131816f04d609c40ff820107ba0ec41f183df0a3e0fd41da84bf09ca025404d808c8a3f0004146829b08f607e228dc0010016000c007831103ce04cc11d812102320444084822d044a03f407b80f10a3603ac10a80ef03be086428c831903c1146e000800b0006003c008830f06220c54145828d05360a3c14e8017003a008c0ed81e701ca039c0db850d02c6056c0a9851301ba14540f880e9041e08340ee80e3079e076418b81df042603bc07a821901f608740f082230632119c11581e3037a041c193810f022e047c11c8131047e09140f7843b06b612d428d80c103e6031c12580bb04a2128c0e283d708ea07d228ec0070066075428980db058e1244162848c8a370a3c00b8035036e075c18284b5040a03041ea80c70176128a28cc0010016000c007830f0626076c195832f062e078c0f281d9044a038c10e820d01ea03a407780ea8a2f0004005801300220c3c18a828f053a00cc01a81db03ce039407381d50a26036c06e82c70a2a07c4109821701de03d407d851707460cb40ec80e3041a03a4108821503ba03c407b80fd043e04040f1822b020e043c08b811f046a08e4098823f048a07bc09f824b06aa0d4c21d835b028e07cc0a7815704b6146424881d7060a0c0c25a820503fe03341ea843f01a2032c26f4519800e00c4019803503aa144c06d80dd058e074c16a82d3058a07ec0f5848d06b20de425781d7096e018c04280748a2f00040058009002a001c0098011061e0c4c14783bd08961124019803503b6079c07281d50a26036c06e82c70a2a07942718225044601ac07e821d0456021407b81e3020e01d4078810f042a045c107811f046a077411c823f03de0d541a9843b06b612d425881d706b2124416981ea8a2b00040058009002a000c007800700260044187831106260a3c14e839d073e11342258449088e11140188033006a076c0f38203040e00dc0ea81b5032e0644140818704ee05f428781230236044c085822f0a26036c06e82c707520eac1d783bb06c60d941b3820103b2077c0f2827101c6089c0b7820d01fe03a407c821501e603c410b80f70436084407e821f03c20774112831906360c7c11681e303da07f408482630222058408c8159024208dc0a8823b029204cc0a08139027604fc1258241028e07cc0f7814f06aa0d4c21d835b02ae057c12d826102da09bc0bd8275030a09fc0c78195050a066410481af05e214540e982d505a60b140fd81eb091a10f41ac81d709b212dc034808500e9145614e8017005a00cc01a81b703aa144c06d82c70922122c0eb81cf096a12f405780b9013d144e06c80d68a1f00040058009002a001c0098315073a0e7c226844b0892111c2228203040e00dc0da819703220a040c3827702fa14340b1815b02a6052c0a1812b026604e409f8147029e055c0af850f03fa09840b6851102f609d40c2827f031e0a1410483f903da08f409a813b049205040f8814907760544100815904e205840b782628a230004005800700260c540ba826f02de080413183bb02c207c40ac824702a205240a0450f8002002c00480150006003c0038013062a0e741cf844d089611242228203040e00dc0da850d02c6056c0a9814b02860fec191820903da0a1411e818f026a09fc09d8249030a05040f8827502920eec0bd815104020564137816102da059a286c009002a001c009839d073e11342258449088e080c1038037036a065c0c88281030e09dc0be817702e205a4132816f03fa05d41fd817b041209d41428185031e09fa285c0010016002400a800700260c3c1888315073a0e7c226844b0892111c22281db03ce080c1038037036a065c0c88281030e09dc0be83b906ce0cb4197820103e207640ef827101c605bc10680e9042a03c410d80ff020608b40848111023204840948131048a04fc0a3814f02ae057c28481ed047604cc1238141029205440ac816102ce098c0b681fd04de0fec0bd820904ea0a140c2818f04fd142600480150006003c0038013073a0e7c226844b0892111c1018207006e06d419183f903fa0824130828502da063c137827f02f6061413a45078002002c187831503b6079c113822501fe08b410d810901e2044410a811901d20484106812901c604c40ec824506c607c2282c00100160c4c18a81e70206089c11681e502120d9c08881f10232091c09081330475140e000800b061e0c4c0ed8221043e086c11380f103ca085419680e903b2083407145018002002c001800f061e0c4c0ed832b065e0c5c0f181e503b2089c071821f041a086407480ef01d5) (ReplayFast.packedGroup 6 0x8140fb82bf039e0c0416184888a3700040058009002a000c007800700260044187831106260a3c1ce839f089a112c2248447088a00cc01a81db03ce080c10380e5006e07540da850f0246046c089810b045e041428980db01ba0b1c29080ef0a2a07b419183f906360c740fe820903c21404142850b0432077c0c781e501fa140c13f82270a0e08940f1818501fe04fc11682750436051c084817b01e2053c0888175042a055c08c816f01d2083c0af8121046e098c10681dd04c204a412d80e302da07640b98511064e05e411f827303de060c13c835b08760d541a9827d031a0a0c0cc81af03ae118422e8205059e123c16a82d303f607ac1bb8359094e12c402f808500e91456000800b00120054001800f000e004c187831106260c541ce839f089a112c224844703b6079c1018207006e06d40cb81910502061c13b817d0a1e048c08d8113021608bc28980db0a2a07c428d81e5074e0ee4196832f0a1608040ec81df03c209c40718319063e05bc10681fd04c603a40b0821502b203c40a880f7029203f40a08101048e1414115813301fe041c11d80f9021e048407981170232047c0888239021204c41168245027e051c0a7815702be09840b6826904de05ec13a818504f609fc0c78195050a066410481af05e2145a28dc0010016002400a80070026001418a839d073e11342258449088e00d40f38203040e143c091811b0226042c117851301b614540f8852101de03d407d8227044603fc1158107021e045c08f82390262091409f8147029e055c0af851b03ae118422f850d07f60b8c17881fd0a3e1474130827500a206bc0b6817b00a606640b9851102ea01340ca8179026608fc134818f04e608ec0f7827f04f2048422e845b040a04640ff82ef0222125c08482e9045a078411280fd04311436000800b00120054001800f000e004c0028011061e0c44145828d051e0a741ce839f089a112c22484470032006c01481db03ce080c10380e5006e06ec0da851301b60b1c29080ef01ea0824142818f04fe061413a817b02ea05bc2868133047e08ec0f7812108b604640888109045a089407e821d01ee086407881e106320c6c18f82970a32078c0fe849503be0984131803b042a05b41348161008a03a4107826f03fe056412b803d007e010c10681dd04020aa40a8851d01c60d4c23384650292093c16881d903960abc0dc824b03f20c9c0fa84a703e60ed41b5836f0792017c261808500f11436000800b00120054001800f000e004c008830f06220c54147829d073a0e7c2258449088e005c01181db03ce080c10380e5036e14340b1815b02a6052c0a1850f0246046c089810b045e144c06d851503e2092429080ef048e0504126814903e6054412a815904b205840b3826302da09a40fe817304de148c16f82e1064205e410081e10a0209cc10c821b03be060c13c80fd043e03c410a827d044a078c074820f031a08b410681dd050604240718199022207640d581af02320c9c28e812105a208ec0fc8241076a07bc22e845b06aa0d4c10281ff09020af40e281f709460db405584b90172027a28dc0010016002400a8003001e001c0098011061e0c4418a828b05360a3c1ce839f089a112c2248447002e008c0ed81e70406081c0728037036e06d4286816302b6054c0a581430a1e048c08d8113021608bc28980dd0a2a07c4124852101de146c116810902220464090823b0266090412381ef02820d6c0a4825102a205640b0816702da05cc0bc8273030609f40c6852303c2086410d821f01e2149410482850506063c0cc827f0346061413a817b0a2207f416f832105ba14040f181df08760854074820f041a0774071835506a6076425a83270182031c05d849d09460dac0e2847103e914960048015000e004c002839d0892111c101851301b60fec17182f103fa147c288827502f5148e00480150006003c0038013000a0e741cf844d089611242238203040e00dc0da851301b60c7c14b81fd0a2205ec13a818504fe063c142820905e2147a28dc0010016002400a8003001e001c009800500220c3c188828b051a0a3c14e839d073e11342258449088e005c0ed8203040e039401b81b7036a144c06d80dd0a4203bc07a822501fa087407b821901e2078418c831f052e14640f181fd03be098410a816d01d2083c0b9820d03ba05e4071827303b2060c193827d031a146c10482850506063c0cc827f033a061413a817b02ea14440b78269047e098c0f7816106b610ec1aa835302b212d40a880c10292093c063824b017607cc24e84a306d60e340fa81ff055e0aa4233451b801200540038013073a1124101851301b60bc428f827502f605d4288816f04c605840ac81510292146a290c00100160c3c18881db01ca039c075821301d2077c106831701c6076228dc00100160014008830f06220c54145829b051e0a7400b802303b6079c07280e7036e144c06e851503e214640ef8213042a03bc074820f01ea086410681dd01f608740f080e30446078c0ec822b064e041c0878117023e08e4098823f048a07bc09f824b06b610ec1aa8353028e093c0f984b5029e03040ab80c702be02ec130849d094609a41b581c5071a07d40ff82af05da0c0c23a851d0092014c028451f8002002c00480150006003c0038013000a0c3c1888313062a)) (q (ReplayFast.packedGroup 3 0x39401b81b7036a143c091811b0226042c11781050a26036c06e82c705261484077851503da0c8c16d83f906360c7416c81fd0412078428082850a1608640ef818f03ca03f4281827f044e141c11281e3030a03fc09f822d04ea086c0a3810902f603c40a7811102ea08540ab811902de03a4107815f0242098c10681dd0a120984094816101c608040b6826902b2095c0ec83b102e614440a88253064e05e411f8149049e09cc0f7824b030609e41ad843b06aa0d4c0f9827d031a0a0c0cc819f035a11a41f882d103f20ed428d84b50126030404d80c7011a02ec24e84a306d60f1c0e2838d07aa0dc40fa84e503fe) (ReplayFast.packedGroup 1 0x10016002400a8003001e001c009800500220c3c1888313051a0a3c14e839d073e11342258449088e111400b8023005a076c0f38203040e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x8000000001000000000001001000040042000090010000010000010002000260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000001000000000001001000040042000090010000010000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x80c1038037036a065c0c88281030e09dc0be817702e205a4132816f03fa05d41fd817b041209d41428185031e09fa280c0010016002400a800f000e004c1878313051e0a7416582c9059a0e741cf844d089611242238445002e076c1018207006e06dc0da819703220a040c3827702fa05dc0b8851502de09ac0ba827103fe05ec1008275077206140f2827f044e063c07f82850436082407883fb07f203b40fe81ed04ca08ec0b181330482056c12381ef02a6050422d814b029209340a881f302b2096412e81f903f60ed42208501064a0dcc18b81d901c6083410881dd07120e3426f80970166026c05c808b013e133c1fb84be8a0300040058009002a000c007830f06220a3c1668447088a076c07280e703be084c10a80ef041e08640ee850d07120e3419484df094a01ec042805c8a2b00040058009002a000c007800700260c3c189828f053a0b2c166839d073e11342258449088e11140ed8203040e039401b81b502d2058c0ad81530296144c1048285031e09fc0c2827502f605d428a81fd06420c8c0f6823b0a0204cc12081e5048e07bc1138141049a03fc0a481f30436054407881590a06058412e80e9041e059c0fd820d03ba09a407181ff03b2110422d8389071a0c5c28584df094a01ec042805c8a2b00040058009002a000c007800700260c3c189828f053a0b2c1668447088a076c072826304c2058412d816d04d205640fd826f03fe0544100844102920ee40a0824b03ca091c0f98227026608fc07f823b03de086c0f6845b01e20c7428180e9041e08340ee80e307120e340ec84df062e142c03d84a5010a0172289c009002a111c22283fb07f207f40f68263047605840998159048e05440a481408a230004005830f06220c4c0ed80e501ce040c07f821b01e21444074820d01c6076418b832d03be0794109822501de03f410c45118002002c188831301d6085407781df04320cbc07e822503c9141e000800b061e0c4418981db06c60d941b381d903be07940718227041a03fc074821b01e20852287c0010016002400a800700260c541ce839f089a112c22484450406081c01b81b5032e0644140818704ee05f409581330a1e07c41dd820104e205bc0b4816302b6054c0a581430a0a04d4283823d02f607b413a83f9030a082413f8285031d14160048015000e004c1ce839f089a112c22484470406081c01b81b5027614140a0817b029209d40a8818502b209fc0b0818f04c60a140fe83fb0411143e0048015000e004c1ce839f089a112c2248447088a080c1038037036a065c0c88281030e09dc0be817702e2091c0a0814902a205640b0850f02de05d40bd8275030a09fc0c7828504120fec1fc81fd03da099411e8163026a056c12481530296050a287c009002a000c0078447088a05a4131816303fa056c191815303da052c11e8143049204d2286c0010016002400a8003001e001c009830f062a0a3c1ce839f089a112c2248447088a076c0f38203040e039401b81b501d2083c10681dd01c607641b181f1048a04fc0a3814f02ae057c28581e3043e089c117810b0226046c091812b0266091c0a0814902a205640b0850d04120a140c7827f030a09d40bd817502de05a4131816303fa056c191815303da052c11e8143049204d2286c0010016002400a830f0622111c22283fb07f213f2285c009002a001c009839d073e11342258449088e11141018207006e06d40cb81910502061c13b817d064e142c0f6823b0266091c0a0814902a205640b0816702da1434100826f04e205ec0b7827504c606140fe827f07f6063c14282088a1b002400a800700260a7416582c9059a0e741cf844d0896112422380170406081c01b81b7036a065c0c88281030e09dc0be817702e214340ba817b04ea061413f818f050a08241fd81fd04ca098c0b1825d04d6056c12c81fb03fe054c0fc844106ee0e1c0a58143049a09240f98241071a0dec1da81ef097210ec03b84a7010a017a286c29d05960b241668017036e05bc134816903fe058c12e843f070e056c12c81fb02a607e41bb814b0286093412481f304820e341bd83b503de12e421d8077094e021402f450b80120054001800f000e004c14e82cb05920b341ce839f089a112c2248447002e080c1038037036e06d419183f903fa0824130828502da063c13f818504ea05ec0ba826f02de09a4100826303fe058412d843f070e056412b81fb02a207e41bb81490282092c12381f3047e0e341bd83b503de12e421d8077094e021402f45098002002c18783110626076c07280e7020603fc10d80f10a0603a410680e303b20c5c19681df03ca084c11280ef01fa0862283c0010016002400a8003001e001c009830f06220c4c223844503b6079c1dd836306ca0d9c10081d903be079413780e302da0834074821501e2086c07f8227045e042c089811b024604ac11e813303da04e4191813f03fa051c130814f02be055a282c0010016001c0098315027609240a081f102920eec0a8820102b209bc0b0816d02cd140e000800b0006003c18880eb042a03bc0ef82190656087c0f145018002002c0038013061e0c4418a81db03ce0ee41b3832d065e08040f881d903be09bc071816d041a059c0748161042a056407881510436052407f81410206091c1168133021208ec08881210231) (ReplayFast.packedGroup 6 0x53c08881570232057c090851503c20c6c0f6823d0a02048c117811b0226042a28ac1e70a16058c0ad81530296050c28185050a1e1454091822f0236044c08545178002002c00480150006003c0038013061e0c44166839d073e11342258449088e11140ed81e70406081c07280e7006e06d428181df042603bc07a80fb0a2e07fc286822b020e043c08b811f0a3a14240988245027e051c0a7815702be1444116810902220464090851304120a140c7827f030a09d40bd817504d2059c130816103fa0564191815103da052411d8141048e04ca288c009002a000c00784470a0614440f0831f03fa098c0b0815902a205240a082470a31142600480150006003c22281e7025208e409081ed02320c6c08881e1021208b4288450d8002002c187831303b6040411180fd03ca03dc19680f103b2085407180e904191466000800b00120054003801300220c3c189828f053a0b2c1ce839f089611240ed8203040e039401b81b5032e0644140818704ee05f4098823f048a07bc09f824b028e07cc0a7815702be096c13081fb04d209c410083b903ca089407e821d01ee078c078843b087a0854074820f041a0774071835506a607641bb832706f6129c02f80ad010a02e428c80a308c6135a28bc0010016002400a8003001e001c009800500220c3c189828f053a0b342238445002e076c0f381b70a16058c0ad81530296050c2818505026a145c0f283b9065a08040ec80e3041a03a410a80f101ee03f4080822b020e043c08b811f0a3a14340f6823d0472048c098811b048a044c09f810b028e08bc0a7815702be140409081190222042411681030a1203fc10f81e101f2078c18f80f3087e07f410b8263042205840ee8159070e05440a481410496091c0f9823f071a07bc22d843b06aa137c06280cb018e034405d80cd09420d3c25a450d80120054001800f000e004c1ce839f089a112c224844703ce080c1038037036a0c8c1fc831b03fa08240f082850a22063c116827f021206140888275023205ec090826f025205b40988261048a057c09f8157029e051a28bc009002a000c007844503ce088c1158107021e045c08f851d0a2e07b418d81e10a1e144410c8123045a046c08481130222042c08c822f0242089c09480ff0262086c28680f10429145e000800b00120054001800f000e004c187828f053a0b341de844b0892111c0ed81e701ca142c0b1815b02a6052c0a185030a0a04d411e8239024604c408d8245022604fc0858147045e053c0ab815f0a02048408c8111021208b4284822503c203f410e831f01ee078c0fe80f1087e098c10a816101d2083c28b8159041a07740a880e3070e05240ec814104960cb41b1824703e6138c11f838d00d607bc042845b00f6137a280c009002a000c00784470a16058c0ad81530296050c28185050476145409981e1048e0c7c0a081fd0292098c0a8816102b1147600480150006003c22281e70a16058c0ad81530296050c2818505026a0c7418c81ed03c208f411c8511024604c4116811b048a0424089813f0222042c0a38119045e053c09081570a2a057a281c0010016002400a800700260c3c1888313062a0b341ce839f089a112c224844503b6079c101820701ca039c01b81b5032e0644140818704ee05f40bb850b02c6056c0a9814b028605bc135817504e207fc0bd820104ea0eec1dc818504f607c40f2827f0492063c09a8195050a066410481a307f207b411e81230236044c085822f044e03fc28181df042603bc07a80fb044608ac083810f022e047c11c8131048a04fc0a3814f02ae057c28e81e10a021444090822d02320444084451d8016000c007829d05960b24166800d03ce142c0b1815b02a6052c18c8517042a03c407b80fd043e08940f1822d087e04240888119024208ec0998241048e07bc0a0824d08b60e2c0a4825103e605440ac825904ba07e40fd83b50a3a137c28d807b06f6021402d849a8a3b0004002828b0536008c0e283dd072208140fa82ef05ca11d228dc29d059a005c0db84df097202cc05c809e8a2f00040058011061e0a3c14e82cb05920b3400b81db03ce03940db850b01d2083c10681dd01c6076428b8247026608fc11d81ef0242116c1aa838902320444084822d044a08740f18327087e10ec28c808500be129c1bb836903f609740ac825702a207e40a4824b03e60e341da84b909be027c05c80b28a330014008828f002e06dc0398075093a0d3c25a451780120054007829d05960b241668447088a005c0db850b02c6056c0a9814b028209340a481f302a20e340ac825904ba07e40fd83b508820dec25c8077013e021405c805d00be02cc2528327070e0ddc253845f09bd140e000800b0006003c009830f051e0a7416582c9059a005c0ed81e7036e142c0b1815b02a6052c192837306560c5c0ec80e3041a03a407580ef01ea03ec111822b020e043c08b811f047204c4122813f028e053c0ab815f0a06078418c81e3043e087407b822501e208b40768109042204440ee8119024208ec0998241048e07bc0a0824d08b60e240a481f302a20e340ac825904ba07e40fd83b50882137c04b80b3013602e4045809f099e0fdc25f45038006003c0f38511043608b407881090a06044418c81190a020482285c009002a001c009839d073e11342258449088e)) (q (ReplayFast.packedGroup 3 0x50c2818505026a145c0f883a907560eec1b1836506ce08040ec81df03ca09c4071820d01d2085407880f701fa0894116810902220464090831906360c7c0f681fd047a08ec1318123026609040b0811b027207bc0ac8113027e05440858147029208bc0a7824b044e055c0f980ff043e057c12d80f903c609840fd80f3087a09a410b81ff0422116c1c581dd071a146a28bc0010016002400a8003001e0c3c189844503b6079c285816302b6054c0a581430a06141409a851706560cbc18b81e503b2038c10680e901d603bc07a80fb044608ac083810f022e047c28e850903c604c410e8245044a04fc11681470212) (ReplayFast.packedGroup 2 0x800b062a079c28b81f10a1607842878507024608bc08d81130215142e000800b00120054001800f000e004c187831106260c54147829d05960b341ce839f08961124223844503b6079c1018207006e06d40cb81910502061c13b817d0a16058c0ad81530296)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x8000000001000000000001001000040002000090020000010000010002000260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000001000000000001001000040002000090020000010000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc007800700260c4c18a8447088a079c28a81f10a3608ac083810f022e047c0f682390262091409f8147029e055c0af850103ca0ee4284820103c209bc18f816d04c207f2280c0010016002400a8007002600441878311051e0a741ce839f0892111c00b803503b6079c10180e501ce06dc28681230236044c085822f0a22037429081df042603bc07a822701fe14040fe849504c2098c01d816d04d2058412d804502e609bc287815904ae010c0bc8201026608fc0a88273076208ec0f7814904f204841ad824b023207cc0888109045a089407e851d01ee10ec078821501d2083c10681dd01c60d541a981d9064e148c0eb84b50182031c05d84a307260f540ff83010409148e008802d0066075428880db01ba0b1c28b83f105a207e41be83b503f60b5424782cf039e081422e83d507c613b4272809901360232280c0010016002400a8003001e001c0098011061e0c4418a828f053a0e741cf844b0892005c019803503b6079c101820701ca039c0db81d50a16058c0ad81530296050c28681230236044c085822f020a144406d80dd058e14540f882490a42077c10980ef05be0c7c19082dd03c2086410d850301fa03c40f18225042a08b4074820f021208340ee811101c604640ec8121046e0c9c11d81330482091c0f78141049a0d6c21d835506a6052412881f302a205640b0816702da05cc0bc8273030609e413e818d050606640d181af0a02128c05d80c7018212c425a835903ae11740f5820505a60b3c247450180020a2c14d8023038a0dbc23881f48a4300040058009002a000c007800700260c3c1898315073a0e7c226844b0892111c22281db03ce080c1038037036a1434091811b0226042c117851503e20cac197831703ca0764071820d01d203ac07780f50a3a089411681090222046409081290262091409f8147029e055c0af851f04120a140c7827f030a09d40bd817502de14840f6823b0266091c0a0814902a205640b0826303fa0c7c190850103c11486001800f03ce1434091811b0226042c117831b063a14040f0451f8002002c0048015000e004c18a829d073a0e7c2258449088e11141018207006e06d40cb81910502061c13b817d02ee142c0b1815b02a6052c28880db0a2a07c41fd83f905e207f40f68261047605b409982470a1e0504126817b029207cc13a8151030a056412c827f02c2063c131819504d606640d381af0a26145a28ec003001e03f410e821903c60c640f0451b8002002c18783110626076c08080fd01ee03c428d81df065e0c5c0f281d90446038c07d820d01ea03a407780ea8a370004005830f0626076c07280e70426085407780e901ea083407d80e30446076419681e48a330a7409f824b028e07cc0a7815704ae057c289826904c1145e003803303aa144406d82c709220b1424645158002002c00480150006003c0038013061e0c44189829d073a0e7c226844b0892111c222803303b6079c1018207006e07540da819703220a040c3827702fa1434091811b0226042c117851101b60b1c1dd836306ca0d9c10081d903be079413880e3044e05bc10680ff01d2085407880f7043603f40f0822506360c7c11681ed03fa0424131811102c204640ac812102a208ec0a48133027204fc125814703e6053c0ab825702be09840b6826904de05ec13a818504fe063c0ca8285033208240d381af05e2144c24882c50919144e0008009051a0a6c181830703fe0e5423d81f88a23036406b450d8002002c0048015000e004c18a839d073e11342258449088e11141018207006e06d40cb81910502061c13b817d0a16058c0ad81530296050c0958133027204fc0a3814f02ae057c28681fd04c205b4287817b04ea061413f818f050a08241fc81ed047a04d409d8249028207c40a483bb02a208040ac827102c205bc131450f8002002c0038013062a05d4137816f0402098c1dd816103e20564123815102920502286c0010016002400a8003001e001c0098315073a0e7c226844b089211141018207006e06d4285816302b6054c0a5814307f60c8c10481ed050a08f40c7813504fe04ec1248185028207c413a8149077605ec0a8820102b209bc0b0816d02cd142e0048015000e004c1ce839f089a112c22484470406081c01b81b5032e0644140818704ee05f40bb817102d209940b781fd02ea0fec0bd820904ea0a140c2818f04fd1426000800b001200540038013061e0c4418a839d073e11342258449088e11140ed81e70406081c01b81b5032e0644140818704ee05f41dc8367065a0cbc10081f103b2077c13880e302de0834074821501e2086c07f8103045a04240888119024204a40988245027e051c0a7815702be141c0f6823b0266091c0a0814902a205640b0816704c605b40fe826f07f605ec1048275050a06140c7827e8a0f002400a8003001e001c009839d073e11342258449088e080c1038037036a0c8c1fc81fd04120984142816d031e09bc13f817b030a09d2282c00100160c3c18a81db03ce089c11280ff045a086c08480f10222085408c80e90242083409480e302620764122836303e1140e000800b061e0c4c0ed8221043e086c11380f103ca085419680e903b2083407145018002002c001800f061e0c4c0ed832b065e0c5c0f181e503b2089c071821f041a086407480ef01d5) (ReplayFast.packedGroup 5 0x80c10380e501ce00dc0db81b5032e0644140818704ee05f40bb850b02c6056c0a9814b0a22036c06e851503e2146c1158107021e045c08f852103be084c07780f50a1a0fec1fc82e305e207f40f682390262091407e851d01ee086419480f103c20854074820f041a077407181d9064e143c13f818f032a06640ce81a7035e145c0eb830506060c1c23381bd0a2607cc125824d0292091c0a8823f02b207bc0b0835b08760d5413184b502de09ac060817503fe031c0bd80bb04ea128c13d83db0409144e000800b00120054003801300220c54147839d073e112c2248447088a005c0f38203040e00dc0db81b5032e0644140818704ee05f428a81f10a3608ac083810f022e047c28683fb07f207f40f682390262091409f8147029e055c0af82610a2609a40ba827102f6080413a827b040a0f3c1ea83e307be128c27680c901a2033a289c0010016002400a8011062a0a3c222801703ce06dc28581630a22036c06e851503e2146c1158107021e045c08f850d07f20bc40f6823903fe144c1c9825902a205240a08247047e07bc1ad843b06aa12d425180c1018e02ea287c0010016002400a80070026004418a828f053a0e742248447088a005c01a81e7040606dc28880dd0a2a07c428d822b020e043c08b811f0a1a0fec1fc81fd03da08e40988245027e051c0a7815702be09840b6817302f209cc0c2827904ea05ec0ba826f0a1e05bc1348201047e098c1d881ef02c2096c1ad843b06aa0d4c0ac825702a20524127824b03e6140429181d7060a12d410280c107aa031c05d84a28a03000400a828d051e005c00c801b036e06ec28880db058e014402b805300b2012402a8501094601cc05d8085018e017c06084b508c2116c25381ff03720aa4232450180020014145829b004614341c981c506de07fc0fa82e905da11d2286c0010016002400a8003001e001c009800500220c3c1888313062a0a34147829d073a0e7c226844b0892111c00b803503b6079c101820701ca039c01b81b7036a1434091811b0226042c11781050a22036c06e82c7052614540f8852103be084c0778209050a063c13f818504ea05ec0ba816f0a020c8c16d831b063a0b640fe81e104c6142410c850302c2079407e81e302b2089c282822502a203fc09f822d0292086c0a381090282092c078814f0222091c0f9821502ae095c08c80e9041e057c12d8121041a077428382610252038c100816d04d208fc0ec83b102e607bc193817906b610ec1aa835304e6060c13c827d031a0a0c0cc819f035e11a429182d103ae07e425a8395018207fc0638301017608141ea84a28a0300040058009002a)) (q (ReplayFast.packedGroup 2 0x53c0ab815f04c2147c0b6812102320444084822d0a1608940f283b9040209c4137816f02f6098c13a8161030a056413f8151031e05240ca8199034e06bc28c85168a1700040058009002a000c007800700260014008830f06220c54145828d051e0a741ce839f089611242238445002e007401a81db03ce) (q (ReplayFast.packedGroup 1 0x79c1018207006e06d40cb81910502061c13b817d0a22036c28a81f10a3608ac083810f022e047c28683fb07f20bc40fe81ed047204c4122813f028e) (ReplayFast.packedGroup 0 0x10016002400a800700260c4c18a839d073e112c2248447088a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x8000000002000000000001001000040042000090010000010000010002000260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000002000000000001001000040042000090010000010000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x270391)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x2000000000000000000000000000000020000000000000000000000 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484430029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have c0 := Reuse27.link hp orient incl fit
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  by_cases h_127 : (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1)
  ·
    have b127 : plus l z d 127 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 62 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_127)
    by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
    ·
      have b63 : plus l z d 63 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_63)
      exact peel_all [127,255] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_108 : (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1)
      ·
        have b108 : plus l z d 108 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 108 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 43 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_108)
        by_cases h_44 : (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1)
        ·
          have b44 : plus l z d 44 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_44)
          exact peel_all [89,217] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b44,b108]) rfl
        ·
          have b44 : plus l z d 44 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_44) (eq.mp a))
          exact peel_all [5,6,9,25,40,64,88,100,103,121,126,138,156,168,217,255] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b32,b44,b50,b51,b60,b63,b69,b78,b84,b108,b127]) rfl
      ·
        have b108 : plus l z d 108 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 108 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 43 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_108) (eq.mp a))
        by_cases h_44 : (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1)
        ·
          have b44 : plus l z d 44 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_44)
          exact peel_all [5,6,9,25,40,64,89,100,103,121,138,156,168,216,255] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b32,b44,b50,b51,b60,b69,b78,b84,b108,b127]) rfl
        ·
          have b44 : plus l z d 44 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 43 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_44) (eq.mp a))
          exact peel_all [5,6,9,25,40,64,88,100,103,121,126,138,156,168,216,255] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b32,b44,b50,b51,b60,b63,b69,b78,b84,b108,b127]) rfl
  ·
    have b127 : plus l z d 127 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 62 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_127) (eq.mp a))
    by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
    ·
      have b63 : plus l z d 63 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_63)
      by_cases h_73 : (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1)
      ·
        have b73 : plus l z d 73 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 8 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_73)
        by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
        ·
          have b9 : plus l z d 9 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_9)
          exact peel_all [5,19] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
        ·
          have b9 : plus l z d 9 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
          exact peel_all [5,6,9,25,40,64,100,103,121,127,138,147,156,168,254] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b32,b50,b51,b60,b63,b69,b73,b78,b84,b127]) rfl
      ·
        have b73 : plus l z d 73 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 8 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_73) (eq.mp a))
        by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
        ·
          have b9 : plus l z d 9 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_9)
          exact peel_all [5,19] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
        ·
          have b9 : plus l z d 9 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 8 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
          by_cases h_112 : (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1)
          ·
            have b112 : plus l z d 112 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 47 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_112)
            by_cases h_48 : (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1)
            ·
              have b48 : plus l z d 48 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_48)
              exact peel_all [97,225] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b48,b112]) rfl
            ·
              have b48 : plus l z d 48 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_48) (eq.mp a))
              exact peel_all [5,6,9,18,25,40,64,96,100,103,121,127,138,146,156,168,225,254] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b9,b12,b20,b32,b48,b50,b51,b60,b63,b69,b73,b78,b84,b112,b127]) rfl
          ·
            have b112 : plus l z d 112 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 47 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_112) (eq.mp a))
            by_cases h_48 : (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1)
            ·
              have b48 : plus l z d 48 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_48)
              exact peel_all [5,6,9,18,25,40,64,97,100,103,121,127,138,146,156,168,224,254] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b9,b12,b20,b32,b48,b50,b51,b60,b63,b69,b73,b78,b84,b112,b127]) rfl
            ·
              have b48 : plus l z d 48 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_48) (eq.mp a))
              exact peel_all [5,6,9,18,25,40,64,96,100,103,121,127,138,146,156,168,224] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b9,b12,b20,b32,b48,b50,b51,b60,b63,b69,b73,b78,b84,b112]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
      ·
        have b70 : plus l z d 70 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_70)
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,25,40,64,100,103,121,126,138,141,156,168,254] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b20,b32,b50,b51,b60,b63,b69,b70,b78,b84,b127]) rfl
      ·
        have b70 : plus l z d 70 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,25,40,64,100,103,121,126,138,140,156,168,254] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b20,b32,b50,b51,b60,b63,b69,b70,b78,b84,b127]) rfl
