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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 70926889590849))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 44562194537))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 1030024147065341137164166103072))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480)))) (.fork (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 1228109365533442170262822191216) (leaf 4210995))) (.fork (.fork (leaf 107211444477955) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 140200551768223))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 125908377247941) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724)) (.fork (leaf 41206341687) (leaf 434381398715))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 66526963769369) (leaf 87421576536091))) (.fork (.fork (leaf 141303956250857) (leaf 56318661)) (.fork (leaf 4391265) (leaf 689)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)) (.fork (leaf 70926621122665) (leaf 124806583574659))) (.fork (.fork (leaf 4588029) (leaf 96211495673895)) (.fork (leaf 55794309) (leaf 43219853397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (.fork (leaf 66528440279127) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 4391291))) (.fork (.fork (leaf 124807926014083) (leaf 57731273482311)) (.fork (leaf 130307766132963) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 67627146567755) (leaf 460020114175)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985))) (.fork (.fork (leaf 4522401) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 96211495673899))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 69827243663423) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 88520954880137)))) (.fork (.fork (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 97318390046765) (leaf 4374829)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 4325757) (leaf 4374807))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 4587983))) (.fork (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 96214717030447))))) :=
  ⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 43756789853))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 4440523) (leaf 4538779)) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 137996964618299) (leaf 841863304062557166928214507540))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799)))) (.fork (.fork (.fork (leaf 4342109) (leaf 138003407790235)) (.fork (leaf 109411004637315) (leaf 112706183635021))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 15940131898786537499))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 4424097) (leaf 4440533))) (.fork (.fork (leaf 69827243728991) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 53565813)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 4276601) (leaf 58384665)))) (.fork (.fork (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)) (.fork (leaf 4292909) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 42334217707533) (leaf 866625127531762202371785605150))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(endC h 11 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 623) (.fork (leaf 53205321) (leaf 53330676293661))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 123709622509781)) (.fork (leaf 16516610251866202171) (leaf 461496689413)))) (.fork (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 58203051) (leaf 4391295)) (.fork (leaf 4276505) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981))) (.fork (.fork (leaf 57662313) (leaf 4473267)) (.fork (leaf 68725718556701) (leaf 575)))) (.fork (.fork (.fork (leaf 4530727) (leaf 1134023806189555049689116655690)) (.fork (leaf 140203907735727) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 141300197695649)) (.fork (leaf 48051224604) (leaf 54430859288579))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 4292907) (leaf 137997233119323))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 53330676293663))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 66526426865689))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 85218258542619) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 53332555767837)) (.fork (leaf 4432411) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 120406926319643) (leaf 464449839883))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 4325697) (leaf 129207986053219))) (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 4309329)))) (.fork (.fork (.fork (leaf 58384693) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 631) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 70927023611969) (leaf 85214097530891)) (.fork (leaf 458543538941) (leaf 655))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 473577759523) (leaf 861672762837928402911926845516)) (.fork (leaf 583) (leaf 83022322917507)))) (.fork (.fork (.fork (leaf 4538827) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 123709085196433)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4506001)) (.fork (leaf 593) (leaf 4276533)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 70926889525345) (leaf 16079778123998781467))) (.fork (.fork (leaf 458812007165) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 4391263)))) (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 51129237069845))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (.fork (leaf 4309265) (leaf 792339658304644129070137081888)) (.fork (leaf 54532587) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 4227449) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4424165) (leaf 55401045)) (.fork (leaf 615) (leaf 35736342732817))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 66526426767385) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (leaf 96217938911367)))) (.fork (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 70926621122649) (leaf 58186665))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (.fork (leaf 99509627953173) (leaf 4497955)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 57731273482279) (leaf 134705812644067)) (.fork (leaf 55253571) (leaf 134702322458677)))) (.fork (.fork (.fork (leaf 40669405231) (leaf 139103322218701)) (.fork (leaf 965653078595662189055595044870) (leaf 52822711))) (.fork (.fork (leaf 57088803) (leaf 66526426865737)) (.fork (leaf 123710025179351) (leaf 70926620958785))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 69827243532351) (leaf 639))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 4260161))) (.fork (.fork (leaf 4588001) (leaf 448073278175)) (.fork (leaf 114912724066449) (leaf 4391289))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 130304007577645) (leaf 4358525))) (.fork (.fork (leaf 121510330736837) (leaf 51944013910)) (.fork (leaf 53330676293649) (leaf 122608365592731)))) (.fork (.fork (.fork (leaf 4456879) (leaf 123709622509769)) (.fork (leaf 16228362279233740827) (leaf 138004616012003))) (.fork (.fork (leaf 461765157637) (leaf 124802288115811)) (.fork (leaf 4358463) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(endC h 21 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 62128917192777) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 67624193450011) (leaf 4456927))))) :=
  ⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 1030033819615609697566438064160))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384743) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 15935627749403353115))))) :=
  ⟨⟨⟨(endC h 50 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 4456865)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 87421577486363))) (.fork (.fork (leaf 463241732871) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 56630151028807)))) (.fork (.fork (.fork (leaf 4506085) (leaf 4522389)) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 110510650499207) (leaf 435857973953))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 4391281) (leaf 57269049))) (.fork (.fork (leaf 35737416605713) (leaf 4243739)) (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 55827081) (leaf 43488321625))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 52228882915351) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 137997233119291) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(incC true 6 13 5 (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 69825498701855) (leaf 139103053717709)) (.fork (leaf 4473223) (leaf 53002939)))) (.fork (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 460288582399) (leaf 138001260044443))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759))) (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 4424141) (leaf 69827109511255)) (.fork (leaf 40133315338245) (leaf 68725987057741))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 53401953))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 70926889590897) (leaf 85216110813211)))) (.fork (.fork (.fork (leaf 16084264681195659291) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 1030033819615609698666218192928))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 39192829977) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 466194883345)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 4276531))))) :=
  ⟨⟨⟨(monoC true 28 9 (by decide)),⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 463107498759)) (.fork (leaf 792339658304644129070137147424) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4505999) (leaf 132506252353743)) (.fork (leaf 4260217) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)) (.fork (leaf 51272843340) (leaf 4440549))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 69825364353055) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935)))) (.fork (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 16512123694669062235) (leaf 56335047)) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (.fork (leaf 4260121) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 65428391780451) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 38 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 70926084087873) (leaf 16404006515675783203)))) (.fork (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571553)) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 118210990497927) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 13745036271621))) (.fork (.fork (leaf 4407683) (leaf 4342045)) (.fork (leaf 4424137) (leaf 16476112489837125755))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 29139004497941))) (.fork (.fork (leaf 4292929) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 53332555735117))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 7147429601283) (leaf 70927023743041))) (.fork (.fork (leaf 85214097530899) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297))))) :=
  ⟨⟨⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43891023967) (.fork (leaf 67623924949019) (leaf 441898509007))) (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)))) (.fork (.fork (.fork (leaf 466060649233) (leaf 133605898084451)) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 58384753) (leaf 139105067032699)) (.fork (leaf 4358523) (leaf 688339999733990172990103502854))))) :=
  ⟨⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 139103322218709) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889)) (.fork (leaf 85216110796819) (leaf 56154801))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 70926621139061) (leaf 62127843434573)) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 67626072694811))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (.fork (leaf 4243741) (leaf 61029808201775)) (.fork (leaf 14844950634499) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 46574649350) (leaf 4538849)) (.fork (leaf 123709085556937) (leaf 4555237))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4292891) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 985462537371051437238592258062)) (.fork (leaf 445120127705) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 58219437) (leaf 96211495673871)) (.fork (leaf 70927023808609) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4407755))) (.fork (.fork (leaf 112706183602251) (leaf 4522395)) (.fork (leaf 56875785) (leaf 133606435217507)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 58384737))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 35736342732825))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 88521357615247) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4555261) (leaf 66528037642313)) (.fork (leaf 643) (leaf 66524279119897))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 58384705))) (.fork (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 99517815234611) (leaf 89619258433539)) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (.fork (leaf 458677773053) (leaf 871577492225609516479219892256)) (.fork (leaf 657) (leaf 33538661785629))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 4243805))) (.fork (.fork (leaf 585) (leaf 4227381)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 47832447000599)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 58384767))))) :=
  ⟨⟨⟨(monoC true 7 5 (by decide)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 70926889590849))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 44562194537))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 1030024147065341137164166103072))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480)))) (.fork (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 1228109365533442170262822191216) (leaf 4210995))) (.fork (.fork (leaf 107211444477955) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 140200551768223)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 125908377247941) (leaf 51004375112))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724)) (.fork (leaf 41206341687) (leaf 434381398715))))) (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 66526963769369) (leaf 87421576536091))) (.fork (.fork (leaf 141303956250857) (leaf 56318661)) (.fork (leaf 4391265) (leaf 689)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)) (.fork (leaf 70926621122665) (leaf 124806583574659))) (.fork (.fork (leaf 4588029) (leaf 96211495673895)) (.fork (leaf 55794309) (leaf 43219853397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (.fork (leaf 66528440279127) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693)) (.fork (leaf 38118957065) (leaf 4473219))) (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 4391291))) (.fork (.fork (leaf 124807926014083) (leaf 57731273482311)) (.fork (leaf 130307766132963) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 911196409186092210184163819568) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 67627146567755) (leaf 460020114175)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985))) (.fork (.fork (leaf 4522401) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 96211495673899))))) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 69827243663423) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 88520954880137)))) (.fork (.fork (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 97318390046765) (leaf 4374829)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 4325757) (leaf 4374807))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 122606218076303) (leaf 57285435)) (.fork (leaf 4407727) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 4587983))) (.fork (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 43756789853))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 4440523) (leaf 4538779)) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 137996964618299) (leaf 841863304062557166928214507540))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799)))) (.fork (.fork (.fork (leaf 4342109) (leaf 138003407790235)) (.fork (leaf 109411004637315) (leaf 112706183635021))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 15940131898786537499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 4424097) (leaf 4440533))) (.fork (.fork (leaf 69827243728991) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 53565813)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 130307497500845) (leaf 56548065))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 4276601) (leaf 58384665)))) (.fork (.fork (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)) (.fork (leaf 4292909) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 42334217707533) (leaf 866625127531762202371785605150)))))) (.fork (.fork (.fork (.fork (leaf 623) (.fork (leaf 53205321) (leaf 53330676293661))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 123709622509781)) (.fork (leaf 16516610251866202171) (leaf 461496689413)))) (.fork (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 58203051) (leaf 4391295)) (.fork (leaf 4276505) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981))) (.fork (.fork (leaf 57662313) (leaf 4473267)) (.fork (leaf 68725718556701) (leaf 575)))) (.fork (.fork (.fork (leaf 4530727) (leaf 1134023806189555049689116655690)) (.fork (leaf 140203907735727) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 141300197695649)) (.fork (leaf 48051224604) (leaf 54430859288579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 4292907) (leaf 137997233119323))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 66526426865689))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 85218258542619) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 53332555767837)) (.fork (leaf 4432411) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 120406926319643) (leaf 464449839883))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 4325697) (leaf 129207986053219))) (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 4309329)))) (.fork (.fork (.fork (leaf 58384693) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 631) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 70927023611969) (leaf 85214097530891)) (.fork (leaf 458543538941) (leaf 655))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 473577759523) (leaf 861672762837928402911926845516)) (.fork (leaf 583) (leaf 83022322917507)))) (.fork (.fork (.fork (leaf 4538827) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 123709085196433)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4506001)) (.fork (leaf 593) (leaf 4276533)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 70926889525345) (leaf 16079778123998781467))) (.fork (.fork (leaf 458812007165) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 4391263)))) (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 51129237069845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 56531679))) (.fork (.fork (leaf 4309265) (leaf 792339658304644129070137081888)) (.fork (leaf 54532587) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 4227449) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4424165) (leaf 55401045)) (.fork (leaf 615) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 66526426767385) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (leaf 96217938911367)))) (.fork (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 70926621122649) (leaf 58186665))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (.fork (leaf 99509627953173) (leaf 4497955)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 57731273482279) (leaf 134705812644067)) (.fork (leaf 55253571) (leaf 134702322458677)))) (.fork (.fork (.fork (leaf 40669405231) (leaf 139103322218701)) (.fork (leaf 965653078595662189055595044870) (leaf 52822711))) (.fork (.fork (leaf 57088803) (leaf 66526426865737)) (.fork (leaf 123710025179351) (leaf 70926620958785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 69827243532351) (leaf 639))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 4260161))) (.fork (.fork (leaf 4588001) (leaf 448073278175)) (.fork (leaf 114912724066449) (leaf 4391289)))))) (.fork (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 130304007577645) (leaf 4358525))) (.fork (.fork (leaf 121510330736837) (leaf 51944013910)) (.fork (leaf 53330676293649) (leaf 122608365592731)))) (.fork (.fork (.fork (leaf 4456879) (leaf 123709622509769)) (.fork (leaf 16228362279233740827) (leaf 138004616012003))) (.fork (.fork (leaf 461765157637) (leaf 124802288115811)) (.fork (leaf 4358463) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 62128917192777) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 67624193450011) (leaf 4456927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 1030033819615609697566438064160))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 58384743) (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 452368769771)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))))) (.fork (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 69823350956087) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 4456865)))) (.fork (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 87421577486363))) (.fork (.fork (leaf 463241732871) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 56630151028807)))) (.fork (.fork (.fork (leaf 4506085) (leaf 4522389)) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 110510650499207) (leaf 435857973953))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 4391281) (leaf 57269049))) (.fork (.fork (leaf 35737416605713) (leaf 4243739)) (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 55827081) (leaf 43488321625)))))) (.fork (.fork (.fork (.fork (leaf 440690401997) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 52228882915351) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 137997233119291) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 69825498701855) (leaf 139103053717709)) (.fork (leaf 4473223) (leaf 53002939)))) (.fork (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 460288582399) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759))) (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 4424141) (leaf 69827109511255)) (.fork (leaf 40133315338245) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 16223910910703919227) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 53401953)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 70926889590897) (leaf 85216110813211)))) (.fork (.fork (.fork (leaf 16084264681195659291) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 1030033819615609698666218192928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 39192829977) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 466194883345)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 4276531))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 463107498759)) (.fork (leaf 792339658304644129070137147424) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4505999) (leaf 132506252353743)) (.fork (leaf 4260217) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)) (.fork (leaf 51272843340) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 69825364353055) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935)))) (.fork (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 16512123694669062235) (leaf 56335047)) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (.fork (leaf 4260121) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 65428391780451) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))))) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 70926084087873) (leaf 16404006515675783203)))) (.fork (.fork (.fork (leaf 460154348287) (leaf 679)) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571553)) (.fork (leaf 4571565) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 118210990497927) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 13745036271621))) (.fork (.fork (leaf 4407683) (leaf 4342045)) (.fork (leaf 4424137) (leaf 16476112489837125755))))) (.fork (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 29139004497941))) (.fork (.fork (leaf 4292929) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 53332555735117))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 7147429601283) (leaf 70927023743041))) (.fork (.fork (leaf 85214097530899) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 43891023967) (.fork (leaf 67623924949019) (leaf 441898509007))) (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403)))) (.fork (.fork (.fork (leaf 466060649233) (leaf 133605898084451)) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 58384753) (leaf 139105067032699)) (.fork (leaf 4358523) (leaf 688339999733990172990103502854)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 139103322218709) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821)) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889)) (.fork (leaf 85216110796819) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 70926621139061) (leaf 62127843434573)) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (.fork (leaf 4243741) (leaf 61029808201775)) (.fork (leaf 14844950634499) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 46574649350) (leaf 4538849)) (.fork (leaf 123709085556937) (leaf 4555237))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4292891) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 985462537371051437238592258062)) (.fork (leaf 445120127705) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 58219437) (leaf 96211495673871)) (.fork (leaf 70927023808609) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4407755))) (.fork (.fork (leaf 112706183602251) (leaf 4522395)) (.fork (leaf 56875785) (leaf 133606435217507)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 58384737))) (.fork (.fork (leaf 138005018534011) (leaf 97318389293101)) (.fork (leaf 125908377215173) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 88521357615247) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4555261) (leaf 66528037642313)) (.fork (leaf 643) (leaf 66524279119897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 58384705))) (.fork (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 633)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 99517815234611) (leaf 89619258433539)) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (.fork (leaf 458677773053) (leaf 871577492225609516479219892256)) (.fork (leaf 657) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 53975463) (.fork (leaf 473711993635) (leaf 4243805))) (.fork (.fork (leaf 585) (leaf 4227381)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 47832447000599)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,212692057483930019773614647058216423456,868114404279976009485094950,15575365796859947,35850991769249508761496364968252053112590406,127596536662731886667,64095750325580225478420028559439,3961659608259595000986059673681,64313627772494452406802274422866,14383355602767959,127596536630518583391,8451416384296620163173814370,2520761214370643857659362973193361171401255171199098,8451416384296690531917992060,4586521565243456971681755225444324577436,35851022341493411814561441755814439560515748,126803903128046244014,8212023098997335974059544759,3822993396831870252159535780024,4001278522268382470115626193081,36775956666,38386766011,38923702460,40534511805,41071448254,43219194047,49125494976,51273240769,51810177218,53420986563,53957923012,54494859461,55568732358,56105668807,56642605256,57179541705,57716478154,58253414603,59327287500,59864223949,60401160398,62548906191,64159715536,64696651985,66307461330,66844397779,68992143572,170744811733,64987767122505551956998258528470,65205646987271418114638853804247,1901354979544,1907260625113,69233787912823995730330083496173,127989809984170758383,70363060031578063471875343061241,15624128417435913,15575371702440202,1038482444534174224814349,8507328170868614942659023144,125935917858995441971,4647530085390916138509706900419436974421,303476245283290184458277210,64095780549316011654508101865819,35966588746435643856104636097036085297779042,2414432684999603164378172125193110536571791408730481,1761687081330,65232436786385990002377797505399,122688147833,146312696186,125911208315,170726461820,150605435261,123761889663,145238757760,124298760577,146312434050,37322139533397152902651340084777350,11285402223239670384301947193794464793963794826,64095819234942239322641692463499,162678575500,54766539149,265865153430275551564107400766810493326,1742373333691410145766646057126061950341521,149533659538,37971087502987729356439623719227798,121467850038112489879,35846829956394706189898303148346315353723290,118260847290719539612,121467608145554379170,117432083801528930737,2406394425977938345304257532861988193926823144427958,121503834853592469945,244597424051107799771622916636940865991,4586566354429101257452281882572462297562,252573684006177816238196290913606439387,300707184747099823988638490391571450239865950709,8153984033592630577723019768,1044975734498907775701499,8560440773122258826367439357,1045270900416286077850111]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 29191926415456166026141863873705679197354707771958150964895648757642367190204340925923691878589682126686880198569280457144931906403171275164822043434176943460817255031227864058216647821099065980664918495195235695058138207154585275077963438399754389699290828867156134450040413958270418827475743632436318778912636434391049137649385373513087991949191420697785451797166709867077087901353755159460874214202636878626571316726280652856107197402755171541389496935760722290881854568591282100551852284105270733259901785406735065949888803610111258004521317945644988791565586015980196152550215242514172286574148450907462940709218747570683164569921374053502075244171015564096170809576723588683442366448263253716519606377533453341688362753263228940882787255464592250175869570207508085783662457130985834945874585243425236342839144385877016760885834235349660060913163414354281054372733621035240856802595181443081817381041287387947434110194853362549922723712365292549344999179881061851370434418343342514960975845210812469577799068637144168578803882985884670325919715004373914709234852187285760806573069710849421126214289617851487686749617370438006759445026953216825357585826050861682043670171502055987238321152531246860502341080126846349418268764936069150157690940594584329436451518691117588092765774865563619115258283693977576131223772438090726189185797422287036511846495680421934891299979421116715571791365816001248000831623592043424063672755690971722713715374626653475806451291152128401050166682161267552469226508218993155164948295820623613810327332643374755813994826913768446276587685634502546872029896945601386355125061927617545706062537894113956597405755074496917689659878670702189826779664116147890180639212963406936095907512441909437863516357034731596481786368171034459591051301473049391531132676566118973754901349575969602684621096916726804622465758500202019764683785226687635911188468202079047995408753396200585242857009632709378626705596370820418257753596296236632041386320737749970099030016272547509438561433413078134800009013550970268235206905483282886822599015897160417235508899054477413442326531710872648287966844997710442095790553726473363342201246649618708161803218221114043546626467300121917120522847237280995900106523705807355914338141724817284382495753608392838189464384636480646111105378953609195794934290314217883104381768244781153960774497333715291194715442727148822918384484014769798592341517522423752845526299245795401235927458267247974954709275288723855889900735050301793527353741945431410328992642636355493115186861220066189086429916016354857965062985250859098948440887729648782052750732932561212461528652151394839170008575267725838126153409709322918195589520015000025630575325289738311329910101304553588078437045025925046504744830143352365725097887175153397376061840974378342957246251964970565520885593463327933124328800033100731402060544923392389240024649508267680048677399187943977478656269798750483672791863597780351978758121099654032920265130421772731463845427541717143634619268007629279602766046200518217281585625973425490473722087213807379987461797781010848562070050483743807855551755523716142596612471624871887059805757279370821401789130677157589966219273701674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4646865466015383120349840967733432128020,106551312390378294973000,265865153430275555696232120871325012575,148461097568,91719977986751634469926901208583196203020626432616,5239587539930167132432590491331664907070892988697188278796307759748281483778953879,1840079803032,15324652449206951,1797660381866,133426549421,15320253865824942,1798198039226,1798735696576,311057201673539447808240220712296157890,148997968587,133427401421,1846523040462,121503641340619854545,1834710438610,306806014093868873628156406454549713856738530005,15223485031092958,14634074856264415,1786386158305,14682447462109923,145239020260,337644682622688423273093138116352283365,121467801659600868070,15421421283807976,148459786990,123125328636371276527,15131114779874035,119089606531404501750,126764729727234609911,38682501290526603175637321275183071092642557,4721985020816235739213540194724495856385,88066000847858773580431274631656733483131696583426,3268289863133344097525284803331,147924620036,70581075010332554258768285504264,1051739546661867618931468,567179788214572678761046820105851668,147386045205,3693336544184603415,4615343940339763719919879951128,123954087878666982171,15025548778312476,5070913132336882697309108835111,300614932836298089887436073851996260116149146428,147386438461,1393964740100260887103775631151765384991555,122296565148254540615,127161046494980150089,1051739115552189626389322,8615850366254026133736362827,8398524109233535368553403212,8345329897430965788102202189,36097637999235374611208903791129432730735438,126372767029025149775,8371927150906203168004215632,36696546928068188371147299234472887305999185,305740289611161949215212099532488086355,38682441475266792854423040603865357403099997,4692738435204877347167925724912043529059,1051738754028333201691501,128386126751916299120,8451413137669663190292730739,125911339893,45110495644783211040979675639321463,38944454999495923014058473184826235,121503834854666343293,126764681347112178558,123918058929422537600,8451413137669733559036908418,244591987909763624186192053007472300931,127161042247548441476,3367337155829698736964179202949,68800059097207241285036877648775,69235813985132034476676201386898,20402606998,8533844405090736984523903895,1870148244376,41945271053836209382297112546186138,15122317612913563,69235813985132070505473220350877,70581075010332608579074835452833,225985960004830868458990729612585735074,15623750214063013,14981562944295853,35536663516926800410117125085893550,120674974606304744368,69235813991036703948119510979509,4736615763168766612058005986942802564024,4391827956366858865457600303313956475834,14730843690865595,69235815202176403069772645077949,69235818830280045900932190639040,4498792517521652513444419078441591968715,14590089022247884,337644682622688421649509443652269511631,4736713942984869075854294350433337349072,54762345425,329669233399475295934678516137870136279,25962128096455789640779783696323545,25962682735907564155162430087795678,46710264799,285804709538530755002259443106014761962,148457952235,300614894724007001471140751551941628800907973618,14827588903343091,127596536656289436664,249914985150582943811691784691282252794,293781157887029609001015637731268368973300863999]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 359523990062260438475700411411143862153227904870554691035321754252184124936326801298879362720114725559377800020486024240434770758083001376892769661029695252934590018328698435952458761070139494898262188420386568875081644085424180939883316220773145149179220003669632068363722986783352744183177060987936264668591723147082509386886042844144562321133992332530682536128362097194384870965498102416274267648031425740721629527216832085715714488708741939187969112200758962744057153358927857790198360464708086552351624622386264091115826540815778153645510852121757818803144903328236294612029726357639861260104361597812900136947129540396052275216884748527463093522075485913806429316140453859253406769374056133259154755554014556707232944404734045628602790869118595491655545326490445112407994420721593768751578658940332352900532115349920033807244781016047309909793082607718014120859265388431733381934810476864808547451850797698346965269192860465618505545053274429701269201067016357198431201544778735604238934496825845402840465868555410685760425805087381536558093189813655249115724966225444974143623673071425230027276944316685915660988166234966856497852082696415854782763397018314219958976334260799264603187872546310613770434161851121142913854267935204260985871524431198173393305351540205388214969995873994295468971543995847789867394392956302175713682441945463898650131016459690072265050248190315429315485740230734405273538047167406511967555502694562006383364662820914736480694645873375288469454194909110779553521638246089135295014518465113369582873039915523533712499260384634285339386578719083719751971273020733300478428759427422223490685167810442388018963091885192911424903671516044743092835182334471769542880904729014597827874044773511553488178938696585506429355896827153829628026704551621838236125777814503242750254100424702810440186268432780765771283173175800545440493781791793734390079265936770483426471758003090696128294415792133158057477811454902941000957576352902001080254859135790698924902098531174113651504144908828214425826088107857989181924212494668071553263898839878032368395835901842089656540567950349635415013029284832295043848617498924357654971806493108544144813230307509081828614127350662568905776016309424165216405708160723974637232033522734506731540567185120602660665314177498884988816942728375452626989526997259523584099624803549997001686769794014030908573012094633579562682277826858234088298973426896465629447766445253222814634359422069364085092140193428391309550417383416012126064389388526556205668317376964728383766030998497783614347788013881603917501695142370664791300111040618602783817963755529980720404651659221982202005437033784317799451906946027066643286610553603070681205965423331283739022985472291142353856885669689607676311654976875348819428398101615654843617019182124942921354723578813378312338557331229041281756922088748535228468273545825184776815363641860439175727524907640916448663700664677425139063434854272311768199078003041613205778683489309691203779987141001337441979674684332488428197088279082972547603505092598300290222088515574434340824863873709787417759974684901122540401587408124426411710152961974642739541402242615145957338862043841027372881019417448154181773307447613437120578320896191236291445351549292675706766266448020786400444576842641341811593)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1038482426519775446144015,69699441631523972782483849450520,36997412994932236559293698757727265,1798197318690,1785849222187,142011307052,576495316749756603471949587488773184,1845984662618,1845986104411,1857798706268,44136821175417624548523131210404960,305742804907268296669350351100885472356,1031694024579704590013543,133425566824,1393956765705762571727413052665206011335790,301819652241779611036573086726954787327768106110,35977519652940279118522205458513078832436362,30506011840789485154589468643824781,532374232392669169241374953329235089,8451637450077511537241461909,14836409692427414,35977503702204329699531730612828355468301474,64551381169399259263804570178727,36707069096882821765197205771162066513663144,128386078372599272625,36957490998909505801869606911960789901481148,66819355034349912225277434500311,4510083247457024735214614449519883031770,4524704755410658809816556327182966822107,4539326263364292884418498204846050612444,4553947771317926959020440082509134402781,4583190787225195108224323837835301983455,15276268031677670,762066608474096902595106303873200714153064833683383272256460212477238547690,747269264306577933834846187304478771583009656047049963482191760541412857068,68364304203378066808351541531892,68146426756463839879969295668469,67928549309549612951587049805046,67710671862635386023204803941623,67492794415721159094822558078200,14735224557114619,5358039045545741793034449818879,124314375698778887426,3169205088571114717585278276868,123161357585078850821,4586521565243390470135991539815485871373,305741993333568655955527711118776997134,749588251079109807791698559550508559295903334259168700919354347995162318109,3961699507091521129016755229984,4393114347893753828373966620584115803429,274454940333379726998607148,123918058931033347383,15543226270400883356054631669313390272984706708564611472328199999436932267230946760013,4912455596463784758257938601294,303472702211391326654403923,303467979844908465599124824,69235813991036703948121926899033,8451637449356935600889206106,38682441475266792854423040459743572257477979,29857420400348812579478538015905116,30506536735829361033118351235913053,32778473654423031971094801163097439,37970849813664483375029323816408416,29857420399141067405525622757692769,38433018477612088785329318810347419252430178,25962752096817538778953089885312356,25962742118342495460176383590798693,3961659608259324778411347678566,4912437462133768681051288769895,4516285764802221305012859180392,321692972949234104031969997296585807209,3307908780684086572792722691434,2693854246634682870958395889004,3644650234838908665829292250477,3248480404358026903089244673390,3486193907448872446047302980975,3644650234838872628229737813360,3644650234838908665822849799537,3307908780684086572791647114610,3723878398533908756916214699379,3367337155829698736967937299828,3486193907448908483642562450805,3486193907448908483642564023670,2773092081736095763897082582391,3486193907448908474844321944952,288462110706147077643479683010251003257,3723878398533908756920509666683,4516285765982939033117445461372,4516266421989107470946063881597,4516285765982939033116906624382,4654922961124831598195174479231,4753961791930654664802058638720,4753999269073784576075503768961,4753999269073820604872522732930,4753999269073820613670763238787,4635142516864261006841076127108,3723878398533872701730916668805,4338039321449963725853593113990,4120096588261364548656664417671,4120135278462438790265752262024,3327718239459457803827758503305,3961659608259595000986596545930,3961659608259595000986596677003,3961659605898141536976525071756,198068764628744099781425390340964423053,4120135278462438794664872777102,4575694797429831507103957063055,4575714140242945341170752361872,4753999269073820613668615755153,4753999269073820613670764811666,5070913132336882697304813868435,4912455596463820795857493038484,4912455596463820787054957565333,4912455596463820795857494087062,4912455596463820795851050587543,203386325649000752713786837833012024728,3367337155829644687171580990873,27585315112239720600590357585597850,4753961791930654664802059720091,29856945013239396743135804331038108,30506011840787713942804651959948701,1367954215628293306848358864592994739488123484989822374,8451637450077511537240413610,36217417392391544950348011652945415141168555,14735242274248108,1762224018861,1774036620718,1810011362735,1810548299184,1834173502897,1881960846770,1894310385075,5486784809631421341623958738356,44785719597174923942692205560665525,44947978874004137306083783570953654,45435113311025921607346067968169399,42512821916204311943080085215843768,4736716620114328340358944851130610750905,352258076017783333585737262795894166970,578212002633638396551788109022762427,42513000181990477314493308056507836,578212081861802091551879200240178621,41864042302837318861018087232771518,4736722380576216223084564762222084167103,43486734183713736334517103643923904,38803245693227757678421519636638503999542721,2874872264247390952104575085562689161172418,2918428407213271075427887035313955492238787,4736724327786593931330864671223300691396,356253467677403672176368504069425141189,146312369606,146312959431,5397653126802873961831221794249,44217990394058842542234905365321163,44218049870799285927118155486926285,4331965884616523138721411773764789704144,7883151592712914041070687699,139865724372,139865789909,139866314198,346276550036751212157670131024632616408,2836760639152245844196677129530331121489370,42269433000960491897992718200411612,42269690494910352269497032258491870,42269789607494636109080268566762976,138791065057,145238627810,145238889955,145240069604,43893293574614250444038526504080870,43893650181148394655126076870432232,150606681577,150605960682,5556109451831402637018309694956,45515886342906384077954306606962158,45516064608692549449367529447626224,142549751281,2891205817859595998350817066719414035322355,43081085991640702926038158618203637,144158987766,144160364023,356910374003030539140900587506875373049,43567685481380364176538565123380731,5437267208060006130627993769469,44542132587345121000604190248211967]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 953010085373611962840821801032600214654213898671367749811481312925489791749563591834380288649383814589885295538656273799523291420243178524018342276423194542990389257859292862177278938894507918155830072300389911448728856094237641072558175012414541534981551171296081449965984024821848574333911627721963248537407361859940950270384663801511977714014788665684422744960929795329669447519752642239744259863000063347243580613551440649701457000000322705004503302795562894679439607707844281838105702138923766833925635201936713653123538343947862101533260654095984866443167189783351762228315290630820872379313481986650940894548494495323889109786226986684792879372767218490849568851503135485467876688170769067546896975926212117964426770591618736752393838450658229582553576240857694421838076893776642035076352178455088276218660862445917697225556774322487390348523284846926756710967379076691209952983116269031747281394371699604018181942666993805298402778578505763253072078415029697963474890986890087713316213759975434569207322234556363177803025889678596006004487746656437557831439184271283067417515473091542144203516739489148735036267416777646656919897286852286207026443752055243763732774263836446672436974541940938164932959907626676237488623063111963799343452670337052139637762486158484400994772419394200986140007058703740363290566849243951430472305057003390811895907652842071006799232936512502123558966790179983011881250826470124060093766849929468806948225629373929023328109617419392874811023150936616985393740916696620050290627461816319016753674362555461496789043075001601864478537704448868703237979614487538166500762833662972249308904081613194217935477117557237405109658132432924105283562576806279902228379875797828560982779446893727032097498783988813980631197896243465725817828680184051766989172238422869593837645553441268455910574002735939413476650248042193587890936429154606572949362360415652290816529318193540230453281313855507832370227222584920575164428080092863421228423760142288818527247169968700915701806764058360954589390807835076681115718856258909351996073931050294836893460404763282976464696709540259156871639753030618444733269948176533352226562659868245613332501420011803562859958904856332369892001659594186228933870792798565796935093887238424281683746156480408164087528713594990209435729988036241094150496075803972323836201217059414107214975923647702088405046315985147724144373748573892702683986639385928246507332274767000976494751665226678512704885616387312176774635544624866690816993730051439795750464516284426880144983187427073569653658974803068567734589007363913804368857239831070574360348044869203020254952663183213427278244505899685072176972455189159892392860566272956383627358924192140749983981743798292134825138060730759696727785304863412757470348960257297809382293093871732545505258684949158363114945188198699646170498739393388157033367071440506689764756787973474185305319483327274857505619137356475851763591220871107268065415218216864863483509979966360387246437034352226517509968862121439810250962667979294598827884255944159530456589332690087748228788523648073277477694389621282380505507056446739146194464316869025163283681187021852514439641050133959117824832066275580389520727523805925338536990540544291403776192483902580920877943479828940683743544700010964947871864648571837904616252481100129119287903556824248567490688600823262265669149270678541552419842395140227741535762506755610309892816873002761475214584073204255469222551086263122016413360362095250647942781978564978695296458124894511440782691168040458892509804307195475136634878912595926192665611961121661067254799279460048523834865670681529512)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [148459918848,148457887233,148458935810,5476881289317138299424765744644,44867027501375695995801217406473734,44867086978116139380684467528078856,148998493705,45029286778204909359192795416761867,45029366006368604359283886634178060,45029465118952888198867122942449166,140937827855,140940973584,42594209048568778996280188279068178,142014453267,142013404692,42918648374063510722972253082228246,125539552712201344536,126332283006326478361,69235813992955435547764557420060,304718471399988941741049022677611119596116481566,304718493178060424681110684923881805587987666464,123125328637445150242,302800885030518285453318558890430754346619901477,4571900057289818050750850008240311965223,8615846824533484254498002472,118693294010553800233,119053577582696928811,123125280256248845869,301819652241782613457116206974009190088104285745,301819652241782937975669865400735973245198603829,306680969644566860987596659255010204396449535543,4542657041382540230140409335880746473017,4542657041382547483695327023655794906683,304763350607989629386302140837575629668492973632,124710789224084608579,125539504332078913093,4586521565243464228630873813984763254344,125539552713275217482,4601143073207005451210001295472451393101,4586521565253371375722615702271308928592,127125013299914675797,127989761602974455382,118296880485785015898,119053577583770801756,119089610778836276830,120710959421247788639,35977481770104490156926902895025645265458784,7991968198422224904444122722,298652494481416748726058009337285277331520329317,120711007801370220136,120674974607915554410,120711007802981029484,20048218138908333832868152266624945802548060107583886959,8100778310805555430850565746,298786750894781312776087301023988765483144517240,372203636789060907202314665587238901369,358911356831211748473276594984435455610,362234426820674038155536112635136317052,364892882812243869901343726755697006206,367551338803813701647151340876257695360,368880566799598617520055147936538039938,366884128112706469727761943774568814212,304413576891686010984105447355374999175,304413576891686011279253352534727825034,3961699507091521096030601090700,3941850149484205748954369037965,40080557174451183692190109838808719,25962128096456232452716146101065361,25962752021863695240988312292726419,25962752021863695186934120842270357,25962752021862809743218582783792791,25962752021863695240988311486994073,22554891247294107817265478655645339,38620203875945421084130078857467549,25800473008111698387069222691640991,28234342353514140914939070883141281,28234342353514140914939057998239395,26773998937976510772478590708946596,38782482959815115313539482408294054,25962603507745050052967617268782760,40729594281769365617581106337093290,1393964742615279677956582763721224544425644,4912454387537766925862673225390,3723878398533656487157964773039,3005544026357473576047363135114132470994609,3049100169323353699370675084865398802060979,2853042352466778826667104043907208446285493,2967432401262328468139465179081774431311544,2814930727371633718759206087874850406602427,2814936044283696096257799260093623957001918,2923821084786334027067485962253016234268353,2923826401698396404566079134471789784667844,3021877579969678622293605116270857345144519,2858492187249576219581111209844890288068298,1366734175297402195261932015607700364072652,212681753306747125441132805437084669647,10750206123858064890678817683408032476820674256,7991961705168306560635377364,220668399459952862018772237913366632151,20051239430799757416204888411770572072635878150556980956,19721992341941682805469672339438365969410200414858614499,4331965722297816708465720133166712329960,754667936390335409542420921850995315415421818412002154578734193483458909945,576495772311708179106422151288788730,69691375927705657841269740214011,4660958333155991651464060905344822941436,166461458640625633173708463292381294205863655839275161851650,35977477782177113886943875799771513436083983,1051738321682768973371159,314843668570594935678570379348850577868122920733,311810407884748741370513237499567616751556400929,64551342483773031595670979581730,8151553195445514046972729124,4601143073197098295116248301415473092389,8615847119681389467405227816,529029348137634969220248439609628457,559878120757249813249022404762638124,20182235281423712301387323309351078811790600273989310261,23684758059905810418489893410295223799673427766,7965372125988961606546855735,29856974733472189069246165476153145,764164739363521233986486469655332929890609970810960546469637673345689425725,565232676908339335781865885956937561,36711272118320581806446543124420628326750049,7965365632212632336587396965,2414407931172433460730649658735224484056150956939112,2414409046231471458744746797182794091349859421493097,1051739150345117590460267,7965365337064727123680171884,8534839054684247048303482736,7989543853420790799844022130,1051739150345100408493940,4736713131391332170481079675160967386997,536331471165347983835383557687187319,547040583436076065819227706366203769,28558900526089675608296515823441786,572681550304903623136524536368699267,35977481769942230880097689495605270236206980,294762136014954526401035604585319332560603551623,770189748149241345013522113320034469276991262725966089420784965517,2415138681991098910810478206194674275027181342136206,162077288181225239088250290631444525340301574111832641214351,70580908382810644895949970020242,51297048954964800904618445798227438197731029317946227522614422406374792503803090841,4722649634814009722271933780220228704155,40242836246231324307301269732038556,40242687687381390667784776989448094,1048517509072986083399583,4586521565253371361702729918281860061092,35977477780797840629455698809803182216157099,32535322462355480378041288624576428,2989207147565264664949718650439538203858864,212686864563100137711684613937781184433,2415138681991098912189751501159994340863590478747573,4586521565401924166416975551269754967990,8425041082045989695397926839,565394975812547989158280073147684794,362230369605804542058156902399869818811,367551338764195991251539216343724332989,69451851452853045021351550752704,1038482426519775445096387,13756431343044607233144216942736403666215912178257931704264,764164739363526657696627986960811011165203052920584990714876250777320527821,6446390438482316131860586023181320905166699791096697549658777707996733279147986,51800976127325924550892866011972550453331305993307820946523483512944074709499221973,11391564077434019859710293668678783240843276061582166880680121833430,6261846796260381300848203677204007993911504417320256629500245313455078647109596,4601143073197098299838614784285118306269,8153984328740476376199305182,529029348126754341461529853155186655,4333299087964590370321682623699070588897,120674877847670691812,124710547331526498278,744839849592507655381669153240957258623746865688845987414774552014635505643,739981020164370714380156811055332329272460483274172118747218760255188080621,308777484743723761585354457613269256992110712818,70581019603985004606715928287221,4645012186074787019535572801526,2504638410930206119524807686988434405169145,1404269138629398546026129464838516809584324742681545375445161983]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 67545371105525044989731109432702727774769409423741828081428981555929990191546771136594332458112544222313090964579412358667248493820500702853255631513074134202220894769300562305799935387863716332610622614801730471674138008919509284900727910709384671504142873493422484050243088056675977493939200806267099777968105485513423026795666278395411926448417934026360763147145568754709009049952441388833899205759195455044816559303148579206548436194546739656928725777505347773693522560391100630117133082953622154957241151681505314932461640604840698911811543214886727487852970599865616416892653555876824182280640735411477723816482053451986806595821977514019248949187881382123655351356226737168655526976523122289654154286685444231196057856238112932993314495274261965572396779564737079140948747991866229368895429834937064591345052552950173082019461285156091641217722801386639808653742553718286720251422120473310358787632286453606105587396743168235790716819389790881215387732909555038196859783538844053766500904910970701817131047512329733983304655240702754952970178304629579203182321730077606847867343091527633832150417669320038031210080502509651328090965025079810235677875622241916153666837192131970418800653436185649774901804209525667334244145414263224359571577095523398795149716940364428801755995657126366055735719460915009583485630398331602386762052331423557054362694784831236068352087796225593324488372474155747432450050110258901378903408646919271790877119254583813899079182924846345490706453189042633781463359663382612878298150421919827856275439599479844603440045995978411740699084374840478384353373482920230342974531643459945556551117074429311904127565422452915566534682418458653131608775993743020593872386913379257074690329681142859470809890250942042349090140424813314292232526030077883048585640485614210177479378423600685430005534118723624700497781764982282206201739992240056040602089752251593682202833305351379944583404005987692041122813637661410104489800488574492322104043444041023578065608326774722882841502305946883389362037349158211951502791972592550185332575522355433942796891844811249683103950250534691025653904635469901301043113103514568492936359618074591002135276338445039560798706079412495946743511947536844913694837308783799065869554862922495957606486732641037842611418006641787877742944192321983682685120101276555299169995355189783710428122899441783720253375679474252305870752379959900999191920765654514091199523982683457863676302399231476749356169389955374477067966798100231282860648232761647442092373397567727171348179468927954878112852281037012537271786838391347539188559001264871820477098233512220720263837259687038370276858694189923318557014881882038213022208048635891776120119419532785237082498952428435828754832124875878823128053520998933086833601807145871247189687757658133296198115813733566073100378259419417497577586332875823545150654574641804269834855187190599442693873343294118374333834974163255611749981267787066004182977896021144462454688873101929637762716774252467028063264237784890695062286217181251480876584108816936051246920727674762409042127772162697415458920198958705573716042620332034995256885307005711271389778466952949235201262998981245444603966620886018846375738664818690315446848820408716689287064607204263818181617517948044328762617462679141863859997815781081735430454827193461902897253898736275516748617086589162481700529854782087244958881636035228672872065553296402098196480853965074491638688014210440359016934881987038992188084135403908596742326732300484698)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [68632568481774136734253319898160278461406582130843358274910190493946135018728619292508787246889015298,1041729107541934894618627,8533844848983537246489581573,25962752021862366913267822138202119,4736716620163874957330856627724289185801,1048517509358860717889546,2415424210763712664900197061250953437433021163739148,19784839833922954950223865961004195368626522708307449872,576495772315336434556851234006439953,8507248038050211569595914260,165382180722250952782516611217998242064680360006034920413207,65252272841234244872074148288537,38803245693227757678421519348375142498998298,4736716620114357355759441416728324380701,8507248038050141200851736620,38803245693227757678420338630653635521321036,554507184524500572511243687988435080,8140246550457207870181496359237269368138230226314820447144874579861085963712991953935049270453963884866819950500747415,4736716620441173526130781809301693175960,50824982347034607838030043618581395100705086374059902039595222,52814989878483836185801756441754497301036423270806588830125082222912020074809366774,4646863663891627600460940204167673256191,174235018351640168589523038835867598441484093300602265671958,37731153479965211989526218901331126578039733027164851512049154086552094804106935648226238170804157386947427408164,92095934792685215306162181218862147245230875017603811753862132249237799,37403100767231881279788628933220667,69909257002873137187027163322684,8533844848983537250784549181,727613090710923831878373519914191884369021979803970623518735522488079456574,37402942344762236603158800780400959,1834172782937,8369173125208409307160058205,21268923138627950267276329494016416511377334763762227554,169752217435575359617532972573745760913107407673063134239084,1892800473958166767860207991965669646900720406758245214331820092265648450818144780783552298660644624757,4736716620163874957330856627724289350014,4646878104967265400450282054610588899714,27585225986601521151303505958017413,4736716620045032713559460121333972998544,68632568363612621650961807426009974549798423750228067913984934922976052676548651881119688136501336475,329669314529093158654852810641228863900,69909253366503371418209307629982,305741993521735540893473452034923829666,25962752021862366913267822138005924,10750195229504924530900638385629647667116218795,1053707610185804012563748554764037539658892220419643821,307071221517524085315119916800511416752,6262751421957509978181016414144104926305654424791033194656088985750153113737656,960849641933432878876581883946120675727643201126767039,1390409297949766596364104724734173960942546163507962905477880261,4605853704487473361416773354157134697476815165159157041366873445688866900572980533491596533391580494930483673,309095714189227546533949752857867861778849319427265083463529296758039282903439245570711713574254387797774827083897332,572696613559300467160225759556049397,1418091704338563554079099746400257923148487445085242292039555583]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 123571942522262402450296287265599745842916450605409714318068849788490141725361067017508483571194569149404009468775370630121163088907966130742551107499279176892012369166184778114825953021221887064533437247303305494364831779382588927136279995744707464917618432946701783409268249829081699676328741653321437158855528316464486771040682161670332968663649968307412811052722735815486441815938409615887014824291708019341363761438060038704687811825445824065597850116997094414643575156587795973400468701774972124336534613520735190720205943828605216605452703339415588146658251028781975054207687762982454684435925812934575245984350223247852591213947741210787991146523472487722056953737388752973360482201606029902400867228880529341755496216956640734279280133962611047518724905043100231075964645118469163120413224637378644180886333208651300055874385294680361984644293271314903734593691837078606443667669849450082345275644166489735005153797440599808458710430895267215520048150455250636948548738324609458311009480945029710117848998177122877997972517376695011324258942506910281273254615786814769409251338279463464954968041350175785674787146193807605599627667144910078846444736862797468063374867768797785780968188277898659451570213090088951310271780237347485782638110497841377282131318343793853311309433018506723662029235806001650888953516926896456888514444151577599311993010545450281863936073230748405946468584692907220528702235360903169630045945976792736191757625454838514780519477752164081803922568544921649760895636463620500366785022653592745872575540714909351072281977963614817879406650148853453471698472626042878628519626641200138291995217547099791449932684682154943327593157237474348635543305117734987715642979419327796952004132529991230576927174690790950552285459941353693146446805984665738764195606157940579892850079862178534627342272057487412702706452185225387577175968334390402107157992834980338019558925101847509255498079477008511916343041412584421488234474076100348660438956502576923104321292747618476591351063379551270029119294805827810563715396466664819449774338664577773690574184400633325877886631388951282764154901578355774494679653603711459331376696546950555209512893453087981630375883701227773159676729036087981963739223934519259380616859217661773632761828643126219165256977423065361747296013219287038667639355491303254034449384370918188818589158233296360698864101764705328072217711197320442374958638454351375420083405703545806743870908307892766252871988315192979335875404485585554436604305937747672341875459720886370638586513244728858763658365210327093007319341108010667042305509087474822811813722629895501973892948271489026016686717240991559589349152425042807563502726898630143512395889597097051763772890961724078261812320650079212248956344175638797737530556207750534617012746792398098324162062800176452579011268042550674149382465829303034380363679290103335982002738215338290846720557574364671476526611516581207674050507315258711117920795705237333)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37731153479965211989526218901331126578039733027164851512049154077782549718677286719102425306163120704309843565324,6262559056806904247738774988758064681110321110781566102708272508366392710503184,8533844848983537250785598226,37731410423485862583012377653420514738095059106312159524965115097339890390762188680492666832124051118988411902923,174235018351640168589523038835867598441041281364240129367013,1040578065088464120763364637192913364290685776675755144338433917276472552740730997985824494335891614273303826504691,68633002366377448040192413763673753339552864229896762737685524881381318131833402322913595202675514359,11539973884060006465251489756010982292960190357601496619018647018492,15239587895257816547083412151887275752140375081997898903467213997566847807243834989565,414761490916706221388356004229775398343455887602447516803121074756028604259342376606719]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8971557284386536580232725220537783438434418759194331085152122826555455131988872106215414274198190022659118278502185664597554325975711347374274691786880707983826088073269133991843754256267838951614794499928455305988330357010134488551901971960337758961345425746117355731219504750274157657923529703434350167257356215012499231276306099717523958848004592634501267668114628676027659258511257594591095570802176019268954144508002163839481183320838793540682637921502218123204142516004957298864194548639094024226656997736025842510275245429101176457228400895563429807362464994584823049324480656879151804693349311546103387735238615888313228597762150049653104806500096215993588920569469216440166609972474539915388817189265085525596010929581696382261920791639614695507073392291189487167246957488738504985730622674709879580297068600557737043831904088714375982850943147043582659151297434784306198878937317705389825784582023895262902171631455330582024700364258142812554145730683342096894834683693882407443526266353903679539699949926816058832346156312449904063900659698541050382196572029409154142711209578915517678428857184481119980369495143995794113630255132248411631800453259456714696288556362367743034509087042470445386240431596098323496329789864222045215705444055356129898163512035813078627161943258996860602336197136150010691314185524318652291431321867944984121027376556752191711887897723250155187199687503978553393728085446100214406747901494754206074427490226038707474253072711644981041273547809994613329302542552509278118661027144647980240725646603302591921715662015681142412202477654965367633823299598633874225910929299038125076654252535989370801229594367219462791262281993467789561570836917185521898956783570002007800647380751553827495109681997531822867870249345388522112819078292408611932977170939963098895901375618709390860922211490859524031826299697201317999913023013441998321816265598004107619858249685763716037089922961405005950496187647568277419228126790629888805709292662538338191964005690136840091658136474061458324219930982220343389705849615016451971798161278914872144317049428979829104530372316968168396766947698065763331629337016043684151151902971646850902354033726253791171712515921715662306908902031407682181711987144423147916611030299343527142725089815572101599248856708594541590441773695032067226392730186754278689384391536178947246822477689373191861963015615499309850435644877983618153932312571565174151746959392515350239799399041769086670751077724745661921656557440536486280882764301944354403046328405530873706058511429721895957830469949737885497359852876981789638639896449758900168692721683160172583609566232569023623572251660873089796954586882664692049647786412567464874733206301397975237968955594885953799296054379029691217987633404129759810593521034924)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38803245692984348953718776250015560152554549,578212478032840907416926284342533313,766340221607808317678741907752102808027208518245129411,570911811031784087796875900380323012,38803245692984348953718776664379711219473651,4736724327756878534389210805982197095684,22068054025910384210657657361931525,2513356830423470856670441986678469306934499838926097,570911751599765191739505286534176097,8533845291507447745933614445,562238000034767567955348140219660254390509645433412071569634817018279437447196460864873888322263802027386,70581019604872646338391249362300,25962128096455789640779783964761469,751348133574294689969554751514665679442608265607683458,3971621166606895749334604193155,2918428407213271075427886747050593991695748,38944762043685252480997029288189318,69691377136631531492494957649287,49644464257369635466946044879838969636170753052666575411282256059843206965620743561,175401517386083552689561918865833988542398756396427,110286863767395481951131259870591673875404556661211986279439756,38803182552382542878616891758654970504027533,300704261041003239285356780396527449012812488082,528804409460182703634081064673189267,166460791146155593078983749959572881442858035789282691620269,7880733741073656191928868270,4391781955663798900387971214564325957042,51428172642808909596696980413588117559384033987852841654263228,1048517509090578805071293,311810386090721330184174050541118525898697514435,291119349386708020956235820473979608517,25962128087993308903481781278219718,8615847119681118952646286791,165313915770378732311850554071699309484798998977262714461645,20317609429012212009515594583560974406203393728799940050,368880566759980905943779345092555447764,70580908382810644902549455969755,32453885830527166342785341260570076,20182235281423723191089058050540309674631933357904207329,8589250751613568313783786978,78564857406532506959308940685073756191307979759078,92410168423583638778480181546275187202305370010009252756069865,94017303240874187623720959104145949752459698901946896305790443,302755973163386471598849292107411820013393386996,578199039156478248738738522048011765,578199039156478248756772711766793726,3971572804703540149990449225215]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1298649626597009807064248637398590052194896927820758062437425388987861717859656555915496387306490329689164249061021654682316910865569006043670089396920168060456510074604873636050013256291450673265324647149190260768116898219671467955176321534499335965648809561623420439590725818002172235384880690515321786090761468613095849507664999962649942977657605009970041227774463103595777672382507712778340339608821644042325830585165165486710311911285131027673419981911438357711552105150447491341587035556901441359415576067742338436811873799713731089217186091877561394094208452187589844148652776036473133708159635177165823950614350018203878932645935069943689928917997095345210338330122454734756677807434347649599150707608712652583313314124154912656351515163171345227582956229847561843485083945821379673093074569466522928665773270151063644414646246586530065723190900629017408603732168264757911404541056232021684530175049542102861989287378899121180394489980490587383323933308749122991692498330373107739924710763798518052689765787590683123027636799075678780701420011493964130090138504969732688113191467832887697604894102831518053968901740682849580856271519947596120856323795468946235314616571087795021768951500577768038385534191272003948662363009434255134928979236273673693787493676916544262890161076229135793110073527344697457715046611324011108378399848115446878492269443616326569857310008616710196706485669465791357898448120472543816986430301423102516953318526716088673002395315599096169899771913867025852083498662008272063360961460470141216082136659930638271275522907899001665790816558654241336152191780233250763062866231522585742659576776162983526626331268236794404369783933268903731137737037051771462244935659454718835069682471777745610783987441479651392561925651516753621720755287597713158977614447895205650694737948804632223177432684563499914975415062923083803926838897962017472975423812246583738180264994707901240286746817349863735126336292247431619287731313000741974297870218634770791388025737709086868663060618391460388472542566589640087370490740402251234885445288406942893941443106374645319845121903377849301715923798995368576882991451317610819616036083840261883985878112103740567988381004733752047119661533960628038082457535825467380169294755867323275169610607491017529315029590149570575591353848415249034309398727436878288882531281371198072776821266177436584020199566700253500586445893532203131019218314486362115616978023780207152443493579827226119837193508493446315590452623670132429585902517063718778741100526689962794456235459805575990826166784193956319008310950116693523275407680102972671613228031140186456602304875214320143927744852268698807183053146001639472674645739620668902014935060129626020451480856965909796120613006186362625865482620100840483904873821443734233147096025430437842875604769650388929323303482864739228708528605218128650351214515657750656767434043881092362132184431513214748813370112332497241783187344958699834377834914204953712466020272683326013687177599704080186652594912364595128)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8615833542823565050775150086,19787138409151207054983714967593072980998935442826042898,9590436695133930672463180956031398466312936981,2967430405310508553880243159746167185710636,86238410063006605020699875495496520459366093430317,8451637450077722649916710461,19784816082871082277359438089110864750470946622378450495,69909260629505039908664060517953,21128776455212704678148909593861314314544739547270782534,764385595246623754870570366774619433234419945762369127809267228703377694282,4736714104946993145761260024629029117537,7871414958709310950802923951620280750800782463153710898791,37484091780545179706202213289533032,32453915510864520979688439368883820,32453915510864815857366645963202157,40729594281769365617587703406861934,528804429267223776993679060678844015,166629028515148159204817131240990416390738273214065,22068044119972070678404813124148851,38433064346607223394665960183425022976597622,37484091779335958738682413620371065,10876822690042651923340872751966688133109593141961920656035603914362,3169205088866370713557492833915,302790409756201268643422857827027735958943538818,362235156987419769615671374736182615683,20182234916851195130689138282868541493313708541050199688,13364845814587690340936718302864637510997961252926511750798,32453885830526723620927572768202384,25962752021862662169265993644678803,40242836246231324739686423089127060,294727536105215314671862297583694779465353764503,174774662607041611271186391873590573101154119727354380852896,265862232723678548598811133839222775463,319035490404372013899692321789979369128,32454083905769155516305810110488235,2595941752738825519873451147594081671926546766929583,70581019603985004606722370739890,4736724327786591513478630894235364531891,1377623209902819603802937617893691905810104,50825570873217902228428568798736677046106248763074430834417350,578198365717096877491838188718497479,8615837084598515163938791112,771894695271926665600055896165110216881218881373607576532055131207468424906,776974380583164520547607876479746107614222897577124981036654749036184706765,559878120757253355600389289494290138,90329714375533093075599985975819608484524082638234260714175753024020198,88819957362172657247098633130946509166800402550571988655233950850064120,88523397948834000209357295964989293229390393961924042357941811137322745,94521986082275017563670706821851161054274658595939319734987364417773317,20317609429012212009515675881567711888977273455303040777,4601143073355558255924246928460346302218,570896480361783624690214555511234317,29856945022911246220119567628672793,300738741192617592160517623338928032891162173212,244591987919657471765626490882205589300,786912895322553176754145719253702712942758931580666151409673278997468913498,5980295741405584177516595977084593259727018855635337699707300234002374890463071,309093609748305152891623865303616664388789817052556049642647175389204931716364217147691194777958678033457853912686516,2504645057800341886315318076258040196669376,38433064346607223394665960183422823953342401,2532102240136896584176159087122451623283551863329442381527307723488358613129948474436390785010366876632296433273115090907,2532101009124853106860878969949876308127273842675835818970625305398045477986203174382469775340795360179714380125131874284,235593717807554920206569136316579379548756121025351380092350743525151526262370853518903460008927216,8377999079761749856302616320336496657040630423763377143876304547267561830250684147838317026713594,15707398509962056898471655948259128117532354468948611147714562823915655864414550690237252531727802705223679]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 77288757428437271153584797869268859912106566380160559845331936554228609228954267300911135312029721495508585651975336771702507036801483871583927437987263983576665205537484089649446128889438364871558166745107892353370385751320247404403205123767043370791287352611986063507758732190150492439137824838488351410963687971839605009027238539049024991697317002881854351540286038906415794165687345900796311635613739909723692451918653929002293386749522714267144838644399990965343466812334035397539270720808882369074278931430640048648751586707342374761991953709357442881172811067347770900689498549340830389786992074009846003425881227043317680291797399833136532227976381791780381467346173435757391927143866025954322919813876854056915502321683966871616055069956577324423063884144686634530787022697053428920776423423969208781400390517991391420928515032306402446682137791491644308661121287185954937383108744626467338152740164198335388821814386815829225243399609829678271978215226909661390717614625130835569616591587175689780313853958600441555484772756036278338612232781367905801870341102255790784340767211278232642664809510332480337551356489770163730057089773160266023288366305765941630309969126327212579371812753781994635530409165603811002645819244082954355999734116017545523503206291689145932379639260127597826699687546814354128474076347748082614897352144870981801164612039464553222287874135443850688744896087554586816249202110236196150709887259088909446902446608356027543738043010047120859762459108764678409798517037778848021203974775140351111605224832041251013515159936536683732906250561539020909331006798658225584199375551895568894608675436699675510569007623187193428117553330183221480782220697110752616883843069104575128848651139777006080776264315932753541882398318290785723707394898348835720165732122080896002339336056988475566384174121535521238519371899058778081926891904817710099754451113252735608260661908840345421871530483208288386421201793009132975677109426632914906944753711043241694134068643842922934671605984448874244972482144847388199084865410996772017076018146279227755212568782235610792625796110088940388289170490720994736663889325574855422304417561177397691320808643627960925056740710842016725798941138645525324467966156698195495612852677634036189498822218448718815369914039956520743070049382264424175344720050336774499944393802947475129083205919627971396473975796378517686786656575582319679664626309480909923071405456181981987652715114043255936149715991245481946663293266485114753397800123855144574609174572488715627809761289751956876541317009301277179310277124735053924761461703507134698594028799394163647836511582411226081054092858418868502578858022194341143977392766092552783227359415247500998725586025257303708063966637934848340390213905565291024262398490127583656851632925893896248612003091798409362823576696953247538636821312628752647394531177469971375019696128375140201000467728331502226062362710796071840786461374244516853023930750692554022122423044392287291011843396355583102829415551693805130873794562533129666469286903049681336177049919446668347583754951062)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962752060549764136457824438624310,32453915510862602248077800548442275,1048517509090578806644921,69909257002873137182631265870010,1929983736279489906635845308346725769978498952655888203838950974596942629721775644059141696595932848331,309095563882524652198445924751858750623938066182918903619972085516843037847429371709159479629632324312576245486428484,69909253371225737901083247812934,8262800934413441773003252052,235593717807554920206569136316579379549961373652280823037031719165477669923025216633153561794027865,3367343201196612512266693288283,1831557453664254372406947597102510435536321081210121981977991941710399889607737242736346790355854795157,309093609748305147696235812433260819342407767818139856417890796622777364210883384843539841749741072753401597526122927,309093609748305147696235812433260819342407767818139856417890796622777365102913192784764767411169803659336057765339634,176292149417365846061640984598642292342630657722872142122080335310407645456678540168200394788620128214768855937154834426184698226334142730607259656703]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16095848186042331742221941140091710056525299679633373453704442065415721172468393136744585524294424162001256559514746955145334066400550293418174181795967953042624353769433433895214498608126765337788885384571844894920671500553921538642161588670511912219331685624947368153406517943933565678541665591327715914316242984642332309288369636109260773481635600316306286423918131249720751260907163733633028610344755094578572893438049745631032451430482214569770275469841620295605803421643100712659157297640080543792878812418494997091777269709957298374142154965287820861312770081004815124725305175918192499977344923992422787272003241845134691900000563196571131445267673962908507728198201057149061005612372980804400071155480219181410992449342990158365331688426265068361766171544860796613011549353586216361735467377576994205338859166083816213805794005060935138553206974741996241273893226924131015568083457032660318889766941073769673331880763920849964608476812271217397072589579425232947585769706426029256359511193346991201381384266634576769189010176563514504602080305740293474603485638070810485569466878727151285518168476825269232691274822711863677287572300370090703883796167005699654330485145029164141890355282489247015786001186360684032815202685706765343050997330795336842900623105832150762507664216273953270023762644676174269803552461557340345902239440267217401246246576885194101444114214433812818475348431758811791765186286858664959626110297899345089034851976291906146999224818144211663094483559618337289694304287481232929901084237435380316395093608680316804105872868908073006364409001690735646371969887312975326176487353616129527433712046779551782623080304144565076337843390675777297092465525107586070354438007524827039400876424218591493421127493974468701726284542015368406550503347272649999237463869886663783383900961376741760940915858897477946596242647950012445200737178773634883514104585429466657679436355102326365670967420362946496479723903814020420373728764363138655719580811022908214169379268667185358489999600999127355744909239244004188601190910358045877436118484831327626956178457894839917471915721465010281444860807503809816379772756910411922134639391289757463259491998438423278083975922276517894954635199206736133839030710659871645636895504067071968241934520304030540617204921144897849617904881033138417023486813070831717624898159237096988423454736655278871605319938259022002738028558682330810023401960248610929142348582993268077330925631614657551862651110543293950508049476912223738168943691709624064263711155079002705663497056269556699746759222569549678597436091001554030259463598227837596445598757003342514324042598982265389674754139469144832375434980905256833292114431256197602470632022255754770008433780467969695656015975160108205013415825116717572729345508432491104968526679982457964702241131384)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [38803245692984348953718776574292325509276549,249909548939921379580945111863378224006,4736724327756878534389499069343697642442,2534390026435480052631784547493106780075477235995940071931094191573559755145826806518188459534998744600818982423274162268302865441748,6384875891277244159191278014448807026286146488008889714888038518309998399955925,5980508204441517196240358392858542896560475132807929689612058624672585704645590,5978698953047184130686865096217782148000267789297529055798942099922462061994967,127864243396848883676668758555184238434673567080515516438047622461900444239549360203085449944580065489022198744,720103990685610274767502988230556399402162091132564350639611956166102459353,5457333041481934336442048033152549915731989472825935556041471514454899297944543543943111810180850143053146733671174218714,89116516775511314284839970296903725104210411139219934952526090562806747,5938895422371846813473996087561054905433158272539231955087400354498398975534044,82973918217927804433730879847044883126764685547151812073212286957326871951704837491643700807766610215170671223773,84326678745605532372995220670795541254533078695323004318739686556929424350170851955078791430836236988117065769950,786912895322542932229871424977398005781888825983235349481272967816506614751,6364974125912620491435701111605771777036844749492849813605343269770474440205280,126620033829854377114693992281565595776993937878374345222499204161743553868593969402974931385515181549767730145,126620033829580870649703806998358920731961758509949827041863067139359350217599726089223792046858240414363788261,11630811632750454588916190781682866656687664488263192519638049505307509652853268987034241165225104533203517021543594889614935587681313766,720103990685610274816545844905312309217357997474416261132616419657390334951,1057684739227219692666702951907850465747826686657514460281271622758328915727032041959629888231982818866524982453224,68632568363619087885174333522907745897279009452320809517777687624301689141497429302134960521872516073,29856974723800044570451415052887018,25962752089563983969351706162406379,3169280052007283877461758485485,1892527067617561929147982635814934599571396346959888190881725802225717168439954598205201818818491556846,1904556946603868494732031398064081517080838778829800859282067540560971909935551165782931141292118352879,21522537744096309177084352187837054867309880969767021591643627258774318342064170777372019153483969983712491059571954713738257907070545477654127613,3644646609242095474844290687998,2447291985643100558089372824774725901449574148580351]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 540411045969300244689778259624410892666109335338960564990565903245636983449346344077041703356117348830737716161831743814199554857322206039073626835546223447598628942766656432888569294443339134680367608593998828722681148910668874881856814599952226909905409153601335275498865442355896284521235949810641218119356257751831818133616694703952808196134318336288705577838832078824881779987589859684287133362341617423182667368431372728545142077805599844895344264233263712337019133408461168780847431028356304567407741703278513478850585240595265715382371202771944700785796989190950078129314426310202566275056393203874940864785754001931144876664660010219820720214090274187678994512719816639699572316163511265603428881881860493240392766236658764967143783284181243519529907962290499761964884795809826583151284583868679259777636645352399217464056482849811966607353803531407221839846488456420391130963171480043730969376879374586382126058890338214260733428042316842955359971044861119725813130614974443242075337141945139964337580479018820485366556592344062763292315868920475753767429310954293067384338037724237703236326043613488119081465541515775466409150427000750519755314585741958034136692897699731847317522350586671659741716222403158369699820410523313198897923412544812969385059194819293567445777428943835847048283024062082452301244711243755320066176187382378682723460620450876714488502272269107160459213505428061109275915651594078686654116682491132535913297411569028063140399984044922339137420678774460035823841241553784972438167610924607825470365864036414531703208498219039625212395347191125573238346066505646651639299847132666790625127988030240167558080964285009886263560444759738219289222243315558543730776542065450014778474464668454250378809643725915012343679790953996171400562029267451187330443804868725662572862009448846811478056283222152440417433976800398079079773973857886643231242367281286082035265260532605767496358092151457552490898905470355655688175656336679964744347525745269797515011139571855905182039203626926310256017546875379288906562087820886408811373201508283466945170859012378666487954781818121173234214565680534882885187872471236484151357203426490404145942800462605382068773029844988441940887453236803444230102091504152429925553367718233829993804628497470512974689073487526661573799702368336000976163982059028230637321755574084659722870016396935842093561257710437080346639474996530034074711760261618104165051255887000806555329902251159929832084289482564055986318330706736644340584786665926252547678637300469661405755026118268833196305643662179344525151417900409616150174716138893398240069073635069050882803880975528666204360806491912839855317024563989209340322698011479487298087749058472482287286346897211686336824912410844383981191421424727989120297893391301799745982015074052485435481352133033421993904641262258089473446327476794373393541130852447928430476279719003660)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [409419329326064485062472993666472088802655071406713762904806882438669239693517003006984,20179914781753025256308332945905457617776395473771406348,1037271335533670114314234774499973695474904083882443663803733534370966004865846023901782582381085361237791229453338,2341312180540010392155246969108659447473182,1038482426398829167846431,35977479111486407678588081892397740281930785,36711272116292281423747021041899271211820066,15239491502863121111292500221740181512878864121652635120703394385403271611004980667427,3169281252668782003083959247908,91717301461705894771674126523603128642096358925349,291119349386706811735268300665452078118,2693853041988778158984962548775,4736716620163884628737413544757686576168,29856974733472189069246165207655465,1419776810638483226186058445029646808677693418977379762484010172334229004669479441660778894438367641327771778787697906361272287470634,126764632968600560683,69017936546041208619382311560236,37159860451945310204281440874636333,37159860451945015056376261521810478,26773998929514030035090420015408176,2814936044283696150659608752770706909013042,2858492187249576273982920702521973240079412,2923821084786264702425285980942224156894264,2923826401698247851761364888823406310564922,2415422169053172931736415312792341086496497919435835,4912455596463262281318677259325,20771574463036098654976681659606079,960859507292541320435064824582874571039708229999109185,3010980567886529650049082850984933853373507,220575340084136998734341998720729150609573491529842572568321258986074873250328705574845699487540292,27585225975720745908779091045033030,28558900521253972311823613499909192,1631361387278190900835409656916045075069307894232097867,32453915541088109462127916481750092,92136368135488820409825533218536740046412969916752688217921130179896400,8533844848983805534306935890,8497326630073184467162234962197954677051760679283390466769476176070977903602592469936254734956539327837655889210352725,15960489665327339382533991977831906872425694555731272564822695548462361010123031073768019850473804274967638,52808832283949230041581725099809682539363848354693180101383962741141478541195584601,129515864765901929168596974854509617772024640294858805794554092949020681707133479572158965989030224625250968671,15960489665594525173312818033073155727435995306831210265778616327319026089685504540339200074316060177835108,15960489665327339382533991977831906872425694555731370653517143917003036806812542943894119895700619707655272,40242836246231619959664596085023852,532374113550425397628695780899529837,1345414787388496902030562971907641225853042656110867276021998702,41524357311828503497881665786438613883130658471508303560895097418179847282,12848960475441717924639210000659377071296364965872558777459,37731392075493106706653162159188863792845077080580879026388919453432588218162299606304391224956549696863374255223,162077213350149110595974664905742448052316297066318015865983,51645351560826575219864991122557228648789476350865751384677847350438102690273797255,48102757978029819707285083801337764965068232821481454666058635637052162099725313707729150411630665441549203121306,1071090385423837476666612911244325197098147889222885391202054774536582827587220616148115858251584379288228429145244,130748333584669593847148839733122576741835194412495530998857969244754543744558883447311794787589325252229964958,1057562725062771719807218997397800596576242418455998719395500139795239796634699894674538723542304575828835635930271,69610099754762219599950530102199807156296466180843635569059496778582002444764738591219250300907619912368719516016861881506,4333296491816161102907868358450905982122,48984912517073639738798860386143144450030158404145255114390952474584431275970503853,129130254632875436713286656665905969719349168960524972885244594662009099447520155168154885710965806837377639598,4605855944779996142511292547115442407366104288350834862084038184225731042479297156197061261217208642694128815,2414410741082662029201439871600964210905422770578608,38032207356218686186980096293432556893547933731405098659636908680841418633433359432017467422093725048914372043959,368955170392996299937499033574327808962445126436353807102772125172092880387692532346694850993447402679261069520296373979063624893,779403795321929218651279054498145388950944723756288331025153933385039717566,11098628148012979026815316525580181339385036751966778609909079581888,294727530651391387395050776667907719039335638211,69691375927707477293315879183560,1041729053478947349439692,4605889544505511361739154078515079319738887529487565929491355077609684477397233787887027589821443682812929232,15962307818293497810955180196148202676738333157571316379205558441622364765071643953020539757150201113060561,84326678745604165074273478454586993224562050077612012258093921445649671433992182980215813409593673090853874279635,130762972556304467975469043175868372093637037933967475623462591742660950347904329454898381476278389585148486875,10876817668214141042706222734625646123872700350712013738110682768607,265862232723677339672991519210048070881,372202663164052316589805480618272892147,2047259024915835941527102356404585546687747,294762136014954526401039241988102762904829404420,265865153628345961982145173031391307227,471367084538312063691971962194904585228525490448994454994144802625742956504542,329669233399483757972621903179025917409,362235156947802058039395571892200023523,2967424424514961720572660952206643135915492,265862232723677339672991519210048038373,32535322501045829548710212323911143,15960489665327339382533991977831906872425694555731272564822696039111422485021150280046305811051207154836968,8774382507924269787671082633354234719609694063366286411099542618176625684592580173817089082528173929409375176312858100,44136910331282511389182649236366837,1071090330355228579426891509909604908297182590961224955172462381332412050042045324772027363842469316886740080895481,2967432401262328468137103725624361966478842,124561251510153916606883908390068903425730570276124628545238980333834887249336825703241538572370426234172188155,4605882821715667408656677460281424606773562475780547210014807260469287449600557736376592671606990604024784380,1017130215942051536847819052296717806782775519309975172407463838987693329914219355571383462690875610115285964662269,15606609996096808525990892612481386032380480555733464832131659152653789298183483828461763870220384775284222,83274531668521487788178991147043237608816239732567083302989474753456045019367635919627768160594536553160890230271]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7759613959340715958485482889128014978926805292336242506288510200086544698793204648279852802279449796471986934938411856211746240834713266428067800597512256568802193756403975357637671669329845843787579118756363666475381413176517309831881700698819122929167452852200331831589443870955808206467703887872105394928565039512529225902241223469334746509509612674085158420737655612458266868933529599519689702764481243789055294089389937813155425525507533146633525866174832959879873208961743794383642405361864897582468899423628450165976071185940039313228929405267563645883797674971163215232601091686537192927182601908884350917969572461403291480918426996261993041686262047316179692892903396508672560149382357280527391515215557715327431870717265883340925910018505350625815035610842465646671026573940711929875761067037240777762513765736488717066988865409021288782784341458261126133543400579070454042558187788277248538341041459616626062273870704243680192899136176183889959557644805241603322572648421921928685792834806068845972251252653494691356949062240867465617831303677220003543457962930876841130079940902139152798752614508853331203381923753066799578627337028233131869938826444040257806034846492413871241945138295460187518975502477960499842490327394106691065672905288760729163360312760739546991245382333898648067113035997659019079538913536114153502180830563421212833578807825293209903099523241849348946000083275401484700202015665033356357197572912556290481346868400795432930345519175059167980966937413632643477466849478488426778974427890780071255712007891488530105527709919767308652270502882277328267889185870200235768411473622129487767671479052272081667206344204680748382086295524072648850606736273183481459453149641559226732524827805625458449758761892350935056981956255614189680330505391360781092269587445102336897221151437340689425759966134684499053835432196321957949725267297091345553291250743907968998792024620149210334719154038946064272643744097197484680762937992384043274116583132984556089278751727301349691729351614976736952997963072761222612697256368985513374972438875603544225759077057926207630239925205278174173903112568236337612974642787874202160720805528415544085731292446111016038305847276982314024593740929278393029598549949428593306378385073204463042396589805482596726369283636198510629316030474920599575596849307444849314663827539826177145420529631786047117205031592213078986846375939705573103307544744763804413985370907172580609918201977608166314841180601163668782412326133308209773015559612020203384046875506407010627118214476424108871551679265384166932367167446803239443008348708871789156794495888455361875941756173164193931427398455094613525406130954277145492076328767338615730285842619892267159700266880438588460111316305247341243366184518185804708008632296646577192167202586300413890826440518670098040667353513064241628399798706649882109575602801134252570979480054924809540557989050558201830030726290334566553415963589111518608482114862823723202231318629842818779020182437533089213364014044706067231181133562586612331120864802410938781981752396045693795305055564402899734695987750002174560332833381389944795239054469758921976335860)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [125405312754712075190457743858154805062606381111630489630363250626467697998742296436473994540974791005395068416,4605853704213599794028630615496023624767810229914192776549764502212122582041188342307835425859106722925356545,127849349087751548979927206998240839332228717344144025724186414757270740879183153946349321991325267782357067266,1017130215942052630473181443802679993033889078120657848992179285595373044436853463466086747211553504891530408732163,81320544239653658542574943290514509202039671851875361170561008665141247110472281694665970593938408992238320330244,1020401662421661030802350753184687262262938040701035581820698503791216077652741083593321010975380186982833639761416,4605889540951128809574450908749650934030276113033293381827061684062245499357364858611241974379607716800865802,1071090330323857934104317643017412453162281727784866152047508665301139993576688975663341447192307514736749521774111,130748933836260497498677269127653769084901731006906369479769737923317162200866540428876959516158232076184823373,1071090330323857934104317643017412453162281838212807702705275382369588310998090076414311958727663302926606369138279,8774382357617544490145756048427476525092124311322603280966869952091679591505773447632528264187903681348076226673223289,40242836246231619887554211526125366,71879655309418858055127614518056081951173941810293315111600891050112193004293716876480514111531539891295218774225046316972,177966257299072566148388316828302427868580837491222515368390485111431423775352722173405478192303862518924329604631800892025218059506614937166953949147,177965787748513144170987853489398205928906228901454044246951130775905337777268158670019722653131911300304723924189366671867450307435243856682847152127]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 261009703910747735532095785399694020292993842613388851594246132657353777959900825299035835930914389993540040154466615306758734556296965363376454712862311652080891677040873754539151286132877256478023986068326256856222132268059755482521812614745544406110891138072995332351683893978924092640699887185156056305318328057010686809276717060689965314196657101870896044636908748141163093445893698752556190442175651773534351881755176951367345617678925932048568369141472923937391655423454671585550889298055098673435311938599224935456361599864604027285671279218461651551661473051203533039188800217108717662732975786787998255487806220463689873867383754205960015200268695606662211808509431132675743837109762804013543617199600722268243208305048570563214067952286763946968774470095129134759566498137682483241743837552435804760193419143332229681227566562501367880276917451012923929873699024203753083903414108562042748456550539048858176197827017437529223395907996103653576602926228650977063521167240939379242435448618006722086586518825600510497284667609968464412512815064201288160817279115333916266838621168201640640764879556386148410355283916576785212950527450974108425030173945901313264431300404670474036629521214218186541354633285790084230914196342242416496937557950300214729102279217963889750404574415423883456138358862970854535206225376534921916911477718215557867041445974619005539571888594022425027130474250113589973898940316301046944791995405366571751327099595484758525367546954011096554147018506495374503337181843009843591660797608714415922260424394799157411827336196901355517492060675034409020967565343293733082277683648216865762557055501818323292881519163020264010579009406858458893838196418714669984301606002600631642819470452622620010084904275044138536336188788104650104821238885834918658876274257180291650375956870030134653915731570888959431508681597482192015580543020652544391372999618838955507245631228910579471235644058479211332547674564718817316968484923881361873283568163220678926661178752858676237588304751710780977038124114185308760644809493808289397287177625598360441882458502954903081962881352135780965089446889443340858634870135497852284942063282184917067955161280141687966195647103376615701303050077709724605246251467869248051517325406036890968959144955151836699970618721131224004425483323123328545846013379218080971520603426539350716621323258094069311402295905241655336045400348219589666812711667017395522862567344772443179438683266693284981271805720866904337302066117152349569651451083845877138341889832743673925555008852447588976091767180980170125125770136817854562857512307191027171451114985723231545478025453477396560204827062907361214403942007925007911232730572790607379104357974459112380285286051294741282940898223615108127532962521377288673693122616090841581359084500812331014561890693175478)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15960489665327339382533991977831906872425694555731272564822695548429689915214633626527917176739173685635157,68934276542226326585961198701523666813568330454995139250532935445011835130721764094779342806380511142339251014149169326168,45434895405768105052433501834586201,38803215118143841835697760604183143280683098,4605853692456860129564123280251109218000060786397585367510032839115690941787385454045778745250374425398847580,15456547098370895643883543979683300265746330307418743313293359882889215242814413045121245078171187098527846,126620040555651157005005418780585784167961189028150095832958991253844442077647204402284633240584817367035521135,162028362063821177297879331993942854524239632037140899145841,38433018477612088785329318810347419251943540,15456547098871517605427507280244633478129819084278752185720700375845553119647745793351082707082818837653621,249905005610832218566351839765571741815,37971087498152025915750356237789305,4736716620441197704647174095287043139709,309093609050985252301941128493605574374735629967602801884408777762996574858874049275261444550516716817706694024996996,1057562725078452393659529007760117611605227035726886260191752441403530699333378648969923949457884344734061036677254,69610243819699897052365579257509765753802796992366359259127103411103599093637346847809485820612921941286465184807453304971,2223851021933590152478692781573051579795678179987300045645234260134512577966573046639205831919437672278823599254567623070710742755475,2414407931161543758995938268316889323717594374580373,290802512384164065991721669342482283170977917078,212686864563100137416446630164515629208,2967424424514961720572661024264237173844121,4452120747922708850937690708215692994714,130748338064433285725904896392129540661395006008653001855686651164740903254606477056810666636183043602833844379,1345413218101088606535087256696967413843933927614895304868997276,1929710329938873131862315173675934162782400227285072802300963902534686369426343988900001542827883473054,562241555385188858310180338609052654994205788978649336374349714886155706408518169440890017586271913879775,1860289490095595838780822780974143251083845710664177809955829969687908912096979168,4362539507723429252111752113777073563873,562237999567504107559838435682821589984614232682341847713147017119479045489079207499781277354705784252689,66654636537960971716707345119792797768134199398723552145124567158709618589082111900291762824262594419711235220206281402656,28558900526089675536214732529707303,25962752089563983807204523095140697,4605853692456860129567604846581406334239990003092512268013369359732973276697087509642846486868560782477601121,4679299414619313371494859734429756066052902732932967871363647708101068963637068989059556556196940905806145986,121244073073698707877603220917263022745097521742421687704202862881102037217958220874410179499465968799258356200,60076251493647043638433126993784255100542153386502888317795414722911611373,178011068398991618014671431263975441137511671678756063322140084520233168973066573244086661257714334626602775550141135606841693250226780500658292369919]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 9562037767106307183407601095587498130616926886171726468118640023250318174289551377443497929639227588491249430086079883080283653083321701757257871350222454800377707085497977557115104816990060685171237085975585223275594712731502942593660427685135333328530302108901805537136337010927764593377938307567792274336094131240994721093064674577046875178752245049214113498815804207575477285609789438790203256243804056412596762123779931309527674159402159521736984696856341032074177432967265797427567148408286416973689980353747563433303205574505997626917508749247878474818704778713406129859093321541553227782576542625944742200410461677037498178620340638562647671521557380034822397925851031746709545929176064054278218393824433306453086079158273646963496723019665288683954537872879810118569338829534748380260879543726709740622945235377862897069645947920781714004088393920857625523679696551231395264126234615617963642193022372882605960043626518974041066287350245161309509903781333534623251466595407455264203577040053361259079606151752061297914534322149838721853410588679930110477714713762661239965787136297381675143798673207703432231213317278271085057825186549199718334453088837656633390198777840238850420173304827985857790796642267580682581695355518213532561531459225074026112618241304070065622374000632798615647891245319758255406440224441619268114741181397819627184395658479672898258333913921853765954117693575053496572763042722966913673974870374058859440781502213131216828003959609682439248407504542815666730630157988572799429419277487286764157655480662352899101553392658714813980342730753953983430011781429816855853550908670927353326767150777437022645283847820900157842469122518387710670364721067420453224366714299655650197606991064417681044323820412719326943980376321726238693366041039030824668065480007378439013502781195735464353521638884196304004165777782104973068817807825326823881684610074556076908978530389489793064409126631791785911583691057824840599264769869110428661576060858392248763446654142555145628913261943524193778452096300368577717289484650863853356040590062139365963647268896451826829155809804520459448840080225011926359601156381315436464238909571902235277566595357878789112090930487991996337321551215863555307453684758875123124280035708266637557844383752735999056160231277382534518729958129586673975057972928000315778340932827389985307524412083758229203287948186905313355805452237280576358651174354915565677436084302101062977587430084417605874643068698319799899807507852792289026935626442656320692124340364160107164992016662394928314325502473075501050256056046785530982655281148611236486550573662493147362585187839353302671917316243634284875388429063457899796469535293123750977604264391809293016066618479292193772102296615076354275453649328782144550974868984224795573767935625290364665785408242225584355962872398006077750572190979721958963954995550079226262462981281635897483117)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [68632568306578101658338376935427915050129780719781281552535978827760427671671292184199105716934519470,578212478047348017252301833633573551,37731153448606598181389297911817086713856497962169019331279805948855423300975995013642549277807173051612915673776,23417018484318924731353970279741602692564363954,15960489665327363830944597513886876538509728542252988083012541456175594997471778724112638938626695245179571,8589247504806682855256206004,130344677828255341261105335255549409440254998969465399849116535482557537770695258606143263925341203541350525621,69691375925493147428529279969975,38313243082525698025324901408893797280099000,4605853694097565191907200040306954576849474094897874517369680729807142795280724092251723359277061810201668281,38313239094111395236626066630860337257163450,38633434286525470610154940322049100553494582443213039322973308053468334611627393116579978334785082359136575924923,394058244496425811391294627614217153460130462426757436535770446214526922475246797287192496105441336708827837181831868,130344677828255341261105335255549409440254998977692922635722565693332383683482011131056943253509102858093570749,6446390659661771245310269177222861638105938518967551602255472749468439793478334,4605853692456860129564123280251109218000060786397585367587866937116140539669921266313787753440405948209408704,52816219448777510499701924799536762355127275313584330264018973029502578228566534860,8415804471172030877701352282197020572632450544419691806016793467584282375682224684517161460279889153145152919092439757,570911791224741243513593725497486031,8136552010708908563933803169977568067835680015849076905950653573510614538057586375121587465018724065338130782476151556,1057713086870115517201311244666040772044642049822145933405391912568819048761788776920892216518722215067032184007432,11419293827322253826058686129186246988870691593,4605871622991756238255944121707710259991805894827699549032022111848803537665458529536166022414573868173863692,66674892863083999337248821467649316884358891354478925257537730134788667561043808608906832994424572661980843622128637029140,3644650234838800511252675734309,68633102490748370598102041799514812343507862435745375875590094425416633455109277647126015458131684295,562240188353485868927727553919398225096651055904195225960397627795079075853426175522640637205151307901897,170880134158404274163000056371296169616690684919009590553550,121244073073698707877603220492267132816581716153164468337419787084411251221914316644827290017792932473907293135,265862476152238097264488883459977358307,4824300363350366962886643133633535761059484389956690435172563232569358264564316944953333589597966825340073805674952351553851337727]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1076650689206977280920104342718602581131480698364463662884254321127772964194691069060290648415436119765030899598657731452257423257976924772259560370639127596664533918748411228492670067108906840657965467297665594269137120891772506730788737424555720471424384338563471505166223971929298955700522587763392077411477228873435976903419758855691816073778681359648942168374056583327757925451169416096723786949279531330998614748774868735399102566339204236714401698060804705995773359991202190907742041498022875930745326202767220375866290886787155086975291498242906681313857175513341844679313533177393778844368310229619051302584191421294511354295157232262252100937594987262461892527768916318212272519978136487020124262008535741113021208437392167764438582885604540981980998211081870515283050585252174175302409985222443964723721491198819891829566254900736184987917185470577320494405653254211934893297367463290305415925301391001570691829501494797042486849313009273971422045555071363499226402451861535978682984216646355770712594688543599529614360920608685353324827868737644929253762648839695464279132181005258344581639866803554518677304999008027369279457921745239490142502645754935293450693044357654648904801265692772044547171845435652431675217732509080090519963555946946818793102938594472504523545567783710186652825769592341225932599472123118039615011787534592622186057451178522344545784981411472513777749156843623040303093483417174613815239649152958664358201819706991449722301115511681743674714654248474766808175109950187939685791777897940748137994201326752740437509736595927525881217892760102763416147363034902690037379300104965379708450525584488845685226518711996767819364120397755541364761951246162611251510409936960439986197970913137189187364073047037126211858655946489046235106879513912822393808209905392808657045726907689505112349617361236152146007257221048676546416139347849071854226840445488519886655368497817157313667767927815835871941791845325820917601806819278302184804394747469191180332697477787024104737285277774536330451333888814321824281430505250149795432374782905912712177732327698436997774181757639647451708662522720303956978876100956778480373271127840755382314665249616588584537618122047980454010482701954310169523255584434467036034124459506275872402289585541727212415931378551663117285972456816220902894697990883553512532030099047642398083838532984928697908417194289456841041237959371163949362215631440357967893864544692538839243221322399342585700854127401200226254702231251475421047878353357879848156329373826697475731314208032998484958898410370073130201915811990696048866993758587106861932135618417052582521198338943573505982169124595249134068913547330297857191285466716893518665726088269299023191562257904118819670952523071220019433864748460510572970845297212190908574997770357478689877844284296597847490092930180498320355814092609009686888306721243181664971655640)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4473129085298880212068995412460729584858201889726080802386687245632772480656373976747276521536100714206945114988721137896682269788,32453885830527166613062892896103578,96520816230111262747611744572977755945775098017699129021614913037344511972367043248294561335436487842,993532060070334865586495435789041387172941506092983589563593429039853360417638600725382954889219382255708287380651,564792225430017750215657050363372996938017689348472163689956698727690556343665812698963688492832696438901504480835908275383479,69610099754461496045731121771666508710220442220693394707835135461907995022808810111970655908796962952382059949974993611969,4605853692456860129564123280251109218552227483707182279314625137423003211517596705965743414718990945729227971,8497326629944645514221233130894508031738442283391071862546497507779792326582965294690399618055263520384434109621054660,15456547098604519225937393519945255764858625069953414120426118779602172918669968327628502638329948576787653,15001878915675239180415406681748612721389630282914842563885500213217185664715761922672223900826530218093768,562237999567487808784683017608777980739861286506498439638397652301638427156784364869469002415616387296458,581486359965356931629577908792773542682256943470184368261259239933381163297440552895155991066679136421305643977350989100461261,37902568708151826247070095823893582158885967204198874750385864022233942997654967749146283874650554608214501639038401532930741913103655,993647065318701522503327207981775948107923148660388787515726530397014674999985849447082520788901699984500566633769,127867697080233852104184796735168684413463701280511644520840608861533275240231730754089667755191984753861569845,1047492174452146457830484141980873194711210759118977073296068900109647689224374192763367654363992748116328746954040,309093609050985252301941128493605574359912432410408463415446327868658914275807993602813013523976097950442023899213115,1867920496963753044998791985759861359211173190862339550971935882903605197198961619068937295576982203711,993532060070334865586495435789041387172941506092983589563593429049353388669231852061184604730494493663809920675202,126620038315632541239439224033516416910128983646310383077833539281508693872702377986658751354184067425344007555,4605882821715467127276996908919113102213156058194653464315263559123500199285970010588462558776354140883889541,2532094845345671186857501724619616865459959489341868667665813463223373079629470405825376160989511802637356342152393764230,2532094845345671186857501724619616865459959489341868640699284576902630142361002303118088542769855922195207242165944167816,2532094845345671186857501724619616865156402649019943223798937661712885926025175833388401017039703332761689573604945145225,37731153448606598181389297911817086718379847546553920604072338052402506343849593102110839548133636253379824037258,37731153448606598181389297911817086713856497962169019330642209971219606824223933894980379229442907093168073846155,37731153448606598181389297911817086718379847546529237232145313343701945810732980152013578094883935851464789962124,309093609050985252301941128493605574396967711101342757641893442685486664953745185932748325560055273176135003598335373,37731153448606598181389297911817086718379847546529237232145313341509559523040850989573026945072878310141408161166,2532094845345671186857501724619616865156402649019943223798937661639317155482297676461510702583979368598126760894824295823,2532094845345671186857501724619616865277834280694602153037082131708678566529147149247395501398826277225445410824207314320,2532094845345671186857501724619616865277834280695706567258885583104951321402222722446152643121204496797852861466270608785,4605853692456860129564123280251109218000060786397585367605817464173902322692077622744193917084968162787700114,37731153448606598181389297911817086718379847546550629394016877324807340657909063449666013845629407538731649445267,309373782523862311112186629281189663752146996943409765303220473538076141638623732123686531277346946544497602099621724905814470036,2532094845345671186857501724619616865156402641782937646466670023637146193187123304825142456910681133612494827200161361301,4605853692456860129564123280251109218552227483707383220132937359766278660080728408812052151323123948613381526,37731153448606598181389297911817086718379847546545693884754754151685843369300517978695176754279787372749885910423,121294807778161806946206934568087884290517962482957615663540836228944626354478851163856030135292977217552887193,121294910806419947125200620210432790438954756078650488457419441628443270688904925510680639541355920906638175642,121258210349074621625406425961223395911013454795532801490140570407034877995303767393429628482751172352439070107,125390718571409391324341936657196103998554986093712652345343835775588793645883894988907379885097833083300851100,2532094845345671186857501724619616865459989133926848346320374119830006870679793789555061790636438116744156262470651063710,123753841448556755611411634907462223811021942047535515265103813462805608388089190732328315948564628960740224415,125390718571409524823531681714076253687411621690719815014376483066565321297572628862772526921313396410479127968,126198030084238296993998180782982887668285283760921375307997408919982573453333243262943467524439287306502909346,309093609050985252301941128493605574359912431306088606362044473534408683426743351174738976376908244723530541482225059,37731153448606598181389297911817086715665970455029638901905404301521054394657607732427489520660675676094773439908,4605853692456860129564123280251109218552227483707182279314613444874654012422291760517752565595020544102739365,15761152383273514807794379614861315331672868106477388756216596518476583533587996749629121753572631241665958,1057713141914082027556866188594058669729476307193388103559915450407161159727565430731698740840680862248093031181735,121280769051554549021788993748016198044532279959216439330327347039802674188941121769997228167515798430912982440,37731153448606598181389297911817086713856497962169019331132653444915368731893906395563503672306360869455199841705,309093609050985252301941128493605574359912431306088606363049104087135186064987824330967965987318636100775067789667754,46359081917350257300038507990217044011650751749386796805521416808570319964666091133885888836111659060460049713290973792021932,173312598874189043766690375669801842828977623893721451383736156604594714356767719252887535143490428845593896004959232583314550189,4605853692456860129564123280251109218000060786397585367510035396743561715385363045509651412739377731572182446,993647065318701522503327207981775948107923148660388787515726530387514379095890749221096335296487319099214640819631,309093609050985252301941128493605574359912431306088606363049300246564416898761694199387441226892958707761989879442864,4605853692456860129564123280251109218220943659063243963635860441544870999573601252874549757501345887233879473,309093609050985252301941128493605574396967711101302317721892716725797953434268517237997891236033911531831870821084594,4605853692456860129564123280251109218552227483707182279314625137423003212847230478690915438941675516304928179,4605853692456860129564123280251109218220943659063243963635860442436966145716958986075711075043328427810729396,37731153448606598181389297911817086718380068429401900881995321060777132494543207694232953371295187886035980889525,2532110859324944630914274720883287229866355201732478573303484292920722043835776509828339817139254330236488743248203984310,562237999567487808784683017608777980766821233173649079433063641489040723288949458916382397024010384813495,121262421062626628453772666356788831275293910396276849795154128240282311000973591591985881869295769719396216248,121244073073698707877603220492267132816250324485437227874258953782316600494568299396456873004581378073695464889,8139014636096183218884570609983827043720736817913721565704957370694476535932000271034107719581122024404618431269285306,37731153448606598181389297911817086718380289285284998380977337289571573481459426249453698725939547546130910916027,4605853692456860129564123280251109218220943659063243963635860442749176578496387710057211130860405488894455228,8497326630183288091519912325642884364040581325768169255511796461342016476754143846767326758838280645077237499013737917,45038472948363806144714237496866187616491270144732278391620219332501766887516786903081678366144583773453219077214310808792510,121244073073698707877603220492267138244777610918555724899705533741842661472901718820947634106897584395158400447,123739399567895905682235793747780035245066197627604836694974042274465751422252618569950587327625551087786896834,8497326629944645514221233130894508031738442283391071862546497507779792326582965294690399618055263520384434109621054915,4605853692456860129564123280251109218000060786397585367605821849214064867272791599288041788439901256477158852,33137962547702901688634509584595293132602013448061096831939243839547842477409805724227383550585912829987310992056206825205190,4605853692456860129564123280251109218552227483707182279314613445276100095097315108255497335493531629948874183,8136552010709007114889876641024874305143961252412485551147751676616866328036921582300062738258292388547617951435566536,1392033862544618952028476789696621116914789285234228383313775357852629556182644448709732064117076105741777250468554753056804285033929,4605853692456860129564123280251109218220943659061235217517756856033705989799943495111024520868124157133565386,20742920973071738362736654128083901361848230985128739996502575243955253279774004925700133323737052888135630271512938069208523,129115367049574147286490356370552051976876596376916288902892291272572816744453805322719634992930612339865136588,8139014636096183218884570609983827043720736818465888263014554282499057872798621156874325269239627464146054865399950797,309093609050985252301941128493605574396967711101302317721892716725790645301595657632782844583965607623846818077584846,15306484200611497964397209064599133788886106700892657756999979953036684310738854941975216557345746735705551,1006909358621814893325913270962660773909625534276457280991601603222065173182430429026170730317690330959901140037072,129115360323776633305451557804943895197064216411397394941650529032782786292631303341713103388857140764274175442,1037271317163285380945282989315838455102972762256945149034277391342348240080394963186150098265728647563080217243091,362233777743949010906398364196523879892,37731153448606598181389297911817086713856497962169019331304325877510035813386010373844031343334479796740940738006,10750244246116578343970461430548399188575759833,37731153448606598181389297911817086718379847546545692880344913703757872459362044265551294978739248181924023348699,3287702413315770187040777977933774701653023506721608776896728023939134122355118150797864413,143573257111492888054181585656402390497,129111906643947482578985045122228573730466898434623061369360870790526930284141495938675540037471973862507916770,127881935140567346152127951791758448576026449958298172934723797474693854633411148329776494995630951757993061869,993231446619751571672990046779562630698881926556380168911439125700517680566307359363395243047954046762530629594610,165028880642615675193670507594013681700649415974251428007986634271521748294185213122695531226099611353422750933864470250606526255008620463473222069759]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2134719614055734401286618834071741842874469951591534064909608309241048828224053073820350318819890384920619211892451769282638236069225915899994810929296019610490086527203285017803925379680869779160694977867462304523468177152359496487723970188606285685895723579226571736100158938883586494008921265891548630551277011359254693161034715904838001499815169519354281500590903615621517597841698583605747429391953858914387699657956034631173904205281870122879314377876341766888391516299685771389558056711596788065731715728448719552761970227533524931381586962774203151788845234565314532611046302238114865894809093665870910441070950357310749773415468307134541067926953807428532443710963485993586880064887253546217251590315522526188987898003550204157403842913022376896316438358851616855073948358047902018165191592765700774998434862755984745926772344284741982221216627680757006432186199214904153636390126107985960976852836929937889225047492956298325078094961327826377562674841976132492863939560560849299755964318335752603990666416448206813778895909504296124445087129700874736014236113210548099134015255573110061064034520735982915058657122430136670604599869278535393213168841144134512435455367610951371196253249557728094835462858220968124034486894082364082141506490628849488065473357654413297713838666802400616496920092840180310213858637307925567177361051948840614178322942091062448338347273257853111532619363424567587327196880130943753436631767698794371123586952369270954499562577004750181145918797829219806488018932739546259384642999564821153276203365070459548707492413237960003226016235868235172603099081759230403553415873142152962926620046326844026175087441492049302070585617857700609237788312362095678671161810430632508028010495466688377192403964005763931804524471150775547828394696445641092391735966490976268208125303297111884414671796327957573906803872270752119765166603604475101607989180930446316680170912853539734215166587060974177070018380608682358974036185755907943103127334422974680031557233956154687331259683589532606941527638845585168720750904984228173535177368123562756797052830414042136405094224335391869707077134905374033874947087432895430956018051828890779266204658024190321609379829674007924882524676361022469301675621472603717846871678477124925214587753575711760595087002074885987416826823235609147777363395939470947635866445166513780981615662676009325284539654958350210019422421838500773421402109748584289289482216887208001364762023890557164569256374194490968362579851116295598922300259294803190349956701766609034763773951914029194253794463651437594414787896175207659072022906516865134472370898295792559799486547431650423184353502536938813256090107558313172681301441369666545034736509851108942447394083508340719958661011548717280711797079233336529530721453651917170118267430806644928504435952741450482370731739477103340590276095045342857427525063306193512172631585566021224252454891781979064482943513564887334204976500199564987938237344919522499887413097172474591368133144668297073642455539664070876755674878740832591535779233537710534422775046450548905342576787750844648803577836179450132775164272642083820696937040327051422033902923230581440399154232522255182850335828145880765578239394111177130886337106651658089465335954155285525935308611737718160605878272)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309093609050985252301941128493605574359912432410421948325494981941926874031611680510248750049010588349599461478084223,8332330728997295148836302387631554502933619327964429115400786184260710166964530390689231752377548078741261247651622585,4331965722297816709498611700504880852679,156866754053535973918000015406222684061,8470237750684698223526700806024162725674204100406006076046521933597480798351801844461094072260034709438552770732994481,1806677476669828711116361923400567960981284446797329602752014305924126513221379093218678926620336697335,8582055433275667090684767410931825039987490039453394887739075705508861245329809984163428743071160561889860003406393336,309093609050989733158857688743171185323782607473610560153195280685277236249264263868071552049791451998944786968063997,37731153448606598181389297911817086713856498096981917708122127299223075226689483201053475942661571080463533060095]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2204232180759248254613535273264821188607937350912666363155774137336637202609884675646658020159924545225331512205468851835194511761255500346430325913995876902184863684603541763290479495105173145150983451803837169595871869917957012849849936337954962126999355066011004384015346169761990696710843661016060674921216149873826634688364276268324138298267801256256682053962939642976824802908945084675442790964884118592504898823198332283550147600575749481182011021881127504558611004310615512044998881356239965375412523831939217859269609282802299857023824055216208946136958829463489502256060443049402160653813743246786198392722261664175232050531008410250695359558801363481780514055509944261964673433845773016774952176943158919825808933182451228977426043790485572054276647576848643314398217102834215104691323206370196829568329694323054901557344231220546614813496404815608363128219671571083577499907578374861351517529598194010036575481738743707743369825221643276707451094437648538640646308057593666076593181980694876560856644679058954264664554689760476842210613283715970344854981611127625086989807662872151958701889790018883861041264189934520740794056783708557646665727747575709555099325915681971068501937524883662082970961537867306953295597201027282839662964168237544921834636825637561446219809891306306968320768611524985448859617430584519362504508032363480080627285461099684732533325393657323455071640833602828390403068254188464227707020734526646957698695649971498423156643270481581585070315843470365263766527398612653643939180560230655687074511566015501380942527054757289565011774961714474458648725564556287221112289122930372267687043427483630295624329503963857339141212589322051696840470605214873005716816506111759214862286137368840723343565270788709404202823168833663494614385613825293006309212380244356320559424573109632447609130762751170287277817295288463560348344769455466151385949657673096279521493658768582268773617561281279855295734451383173026832240450547492577862140187252945714917443259054045239543133156241342737339374886990613193994898272288214321729910790255852230637513000632764878672019300791846647561769016066021548086107247495152194224257455187224839218642935660005855728321512356971426153704883252715496386157319916165474462435527589726177450342054630936799781274844369843948604228104994431172764422079868642222851085401391075069308435981655338955889806829795130180563290696714845161016025122865010270525667463620747695585133820087574805759490525643651316376863531952525192470914840973871505860314992916396788376413538644637703304312917579773697208479129193376707966930284125091963754763950710705806156054322544058882944109557467577042469730707664010747506642718677513045097822119416347542163659073502911161654907878139452191809490726434101982329583833621058448509938543529846540732212)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [362233777743949010906470421790561808386,575864912907254263941376334247595326928385273307609401864505150566721324371479920883986931300856960373982062308911821426372952,15456548739576559572176564319920681529617037113481163420924609291416888128090272658605605193470571865813363,15004118660684602775404790179270430020678052679512014914376320981207486960691575816661565384689083939402106,15608849740805424121476473539782661120760596212665432587843397259611045686347745805343222084030161957794173,4605853692456860129564123280251109218000060802854237976950843380774951978697974862132211545223910856151118206,11419293827322253756734043929204951594519736703,15456547098337427142792368373285909703085764224232667687585428550291263455231520560366133456088593879642548,121280769051554549021788993626591971635830355958382417397685335164432556328774493492174455132571648485255918006,1057713031772378180105029132738331845698504624450972717260630024738017045211972403171454038786538500894809575764407,1037271317163283740173491427694252975352080282451928616250531639814793925448214904499178866580561143987109623869920,11567308832215255063624913848289125662780099811342950224196913162537302795047915376255367498152969711296073950102782170886822294011578243639225219676287119864,1412025003930271078063170004430644252662646561577231766625980772065320624982306719789033198355505290142109745756191673653080178030739785759923553930686975]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 968517283592839213688252155049887275821810276380653477971342976743770990378428833935658966556331603099832896183352706530286441733457802081044778668113937548208842198522894603770039565593902585515932354904054457808019045427793165890832289451185742059867126277058980554092124752168309691931938254500068729147170021894486766275121523007933942313134841011899987442218789890791472391755454103027068610164653690836351234460374980409427663603275198875293252584017322190660035586336741402679998049799293881950457514362941993004291663619507783257443235440067688705857009628761350331060156600023701687085146403597392642771347226335503614484711900603018821798851721051419941884139239071848529494402693305170035737439641899927204977804273759856100786753945707761519835390804718782840375386122400661902933441344738682701560682197399685908814677824115788673971075659744211265127982688923923048249128583010614963165962275608754587897853303548411688102725145295578948880374801929573241106661571377671348510994251701906244052608037465338581908437604144443076302051382367019769868620220336450933414238017513254102834149949793194850903884352485211258698037915283229893871395593707771004197064147208761931512755002153939439795053716345721573399380929542594062068246523803494334176749506670679737073249910618069463800284825595831377593272438941274483749857457567121856205504887644046655046182499741033685475222866365912133313359174012760252837503577391180334452275718790592279150703493505267848713531506600687093464992145540044770958491909549005029518124142380756516549350892012818809869772656045578153145379764826210684154579199671896348950469010745645195309479543473245127444706644283120133809602946915148385801322637322808340126272255276582427409704119683009851815900816372535745065079694947089911168852730659758218301801244204668121680851830456713631434631934088173721140495313429900789850054331259589152278692267573177135151516189192960410596730824255423157180223710104845129630076001907568768277657727237958698140233126012468268204923585721942842686167663640588120336924957721440887729996803155900585114171358543856912553609411310703082462948177008104472575561180660789418569607456130902411898945394242504719096656148465576179234963673628282450572169808665983757803066189008209236861852724541766176128009657204655833174701501121511275498555266815302002764938062126846897866571918270114967334748795846966210737694953309908072930674387322784403813063180166939427356467050141712135624775552131314529774126128747279932526810392609504861263631169792299646109182831306720628549137214843210115406425828260033912285757582060972249049307375797591870737097974972540565533750855726391423170438666274702100353455653018946280866439491932250432972690676337037605912063879585541155627462742948424992384428281549999906069625159386146217328764037835514927704674176047081030175154593778388889993741284)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8377999060861584675083801412713199566496879536130264327785029505335882694580636057042399294239511]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 280 s17 12800 (Replay.Compact.unpack 280 12800 20295513994444124941536103887716277755330923419722994827164586573726596483830671819881143860963312528073449753205750714656137814419823859202936812159715445930577956350509354874222834307264760110492132627243164819346427121532470983423711870820830352964720729876608556860250168409452628755373698042036181612980969234253915676451415479832913207447173609258513125594250902344223392690620811517850681288658348513802376512738494365003965033688890025834619430604752391698862001514762222279440201664603819570898954040222291795664023864503674388589784753378896739509446205164439475211916892345876786137752222292477196726604275254335278924774769000709532768462158606150961081818737379405026338899834185692493348172269766572252877806646296646344403089058148524283282792643131585028924871145875655042456479526047761403510835870611012467416815267731593589121823301438418026510845928395261152221674505331402275265211865582156899386899191121217531081761086371147704049249875246370810505337902181700786205005580628302646350306008111056126284348733259315430698168641074377682553031915232620431110984289584071944346361770775078400291809895437228982731440794236721407650657309144849132719420753279893412355154468734339268798380942794951355842364515164055699134851616812934771259400231221609065562839529598954036596626573351736634342958675886836003716431519233133294905409325111668231226709913705334338365444148777334848230954214580263744978623735529493093476831807670416752379298594508596326990081796598078619371199656874064182895716013714303849194386747802959880)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444194788976842197895440769191672810020287683199768404689512 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13079
  rw [show get s18 13079 = 3618503004345704444194788976842197895440769191672810020287683199768404689512 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444194788976842197895440769191672810020287683199768404689512)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b50 : f 50 = false)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444194788976842197895440769191672810020287683199768404689512 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444194788976842197895440769191672810020287683199768404689512 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=138 ∨ z.val=155 ∨ z.val=156 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b32,b49,b50,b51,b60,b61,b65,b69,b77,b78,b84,b86,b90,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
    exact eq.mpr (j4.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b32 b49 b50 b51 b60 b61 b65 b69 b77 b78 b84 b86 b90 b113 b125
