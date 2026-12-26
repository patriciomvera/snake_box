import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 466329117457)) (.fork (leaf 37934023614467) (leaf 85214231748627))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 123710025212121) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 4342095) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (.fork (leaf 4506053) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 68727329300533) (leaf 4309325)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))) (.fork (.fork (leaf 86322065858587) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 57236277))) (.fork (.fork (leaf 141304358904001) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 141303956250857))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 96211495673895)))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 66528037642281)) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 4407735) (leaf 43219853397))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4473219)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 123709085524113))))) :=
  ⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 57731273482311) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (.fork (leaf 601) (leaf 123709890928797)) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 460020114175))))) :=
  ⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 35737953542185) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 99509627953203) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 69826438094895)) (.fork (leaf 4424173) (leaf 102815008776219)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 136905775456473)) (.fork (leaf 58384681) (leaf 97318390046765))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 1178595087991454503742496931932)))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 132507057856721)) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273)) (.fork (leaf 119311441764505) (leaf 4456857))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 4587983))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 48934106603593)))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 53926305)) (.fork (leaf 4571523) (leaf 4538779))))) :=
  ⟨⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 4342099)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)))) (.fork (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4391269))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))))) :=
  ⟨⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 44535523156041))) (.fork (.fork (leaf 139105067245789) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 69827243728991))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 135805190037703)) (.fork (leaf 55614063) (leaf 31339772813353))) (.fork (.fork (leaf 53565813) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 1267728283084220674326203465856)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 123709085573265) (leaf 4276601))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 453979579121)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 4358513)) (.fork (leaf 141304224751841) (leaf 62125695672361))))) :=
  ⟨⟨⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 96214716899367)) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 136905641205941) (leaf 57662313))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727))) (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)) (.fork (leaf 4243795) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (leaf 50601672770))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 97318524477487)))) (.fork (.fork (.fork (leaf 96214716899371) (leaf 127007083520135)) (.fork (leaf 66527500738601) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 4342091) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 136905641238745) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 631) (leaf 4276535))))) :=
  ⟨⟨⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 123709622509721) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 96218744217647) (leaf 132506789388457))) (.fork (.fork (leaf 119307280507029) (leaf 458543538941)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 101716972740661) (leaf 83022322917507)) (.fork (leaf 56908557) (leaf 4424129))))) :=
  ⟨⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48856629288) (leaf 46734143692805)) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 841863304062539150880236142612)) (.fork (leaf 140204713140347) (leaf 4587985))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) :=
  ⟨⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 121506572230797) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 4506055) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 458812007165))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 35738356211759) (leaf 473846227747))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424149) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 4342093)) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 86322065793051))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56531679) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 55401045)) (.fork (leaf 4522421) (leaf 69825364418591))) (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 35737416605737)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 4424169) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 141302345474257)) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 105015105904807) (leaf 4325759))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 4407703)) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 29140078370853) (leaf 66528440279095)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 4407731) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4497955)) (.fork (leaf 52229017165851) (leaf 4587977))))) :=
  ⟨⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603)))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 965653078595662189055595044870)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 66526426865737))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (.fork (leaf 4587989) (leaf 62129454227497)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4342049) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 99509896388659))) (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4440557)) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 114908697059469))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 4407719)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 454248047345)))) (.fork (.fork (.fork (leaf 629) (leaf 4210999)) (.fork (leaf 110512261111943) (leaf 67627683438675))) (.fork (.fork (leaf 141303419347153) (leaf 141304224555201)) (.fork (leaf 138004616012003) (leaf 4473241))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))))) :=
  ⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 653673446877058986333161201670) (leaf 4596271))) (.fork (.fork (leaf 56892171) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4571537))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 4260105) (leaf 599))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 96218475782191) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 132506789159081)) (.fork (leaf 119309428007063) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 69823350956087) (leaf 54122937))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 16476099295160590435) (leaf 44535523156043))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 132505178595473) (leaf 4301323)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 56630151028807) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 110510650499207))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 54335955)) (.fork (leaf 4506063) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 141304358985919) (leaf 4522391))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 4538755)))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 4276563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 4424117) (leaf 53002939))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 123709890961617) (leaf 96217938927759))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 105015240155183))) (.fork (.fork (leaf 66528440164439) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 138005152948451) (leaf 4555265))) (.fork (.fork (leaf 99513654485043) (leaf 136903761928345)) (.fork (leaf 4440451) (leaf 18144022454295))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4588013)) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305)))) (.fork (.fork (.fork (leaf 4506023) (leaf 58384695)) (.fork (leaf 103915459813421) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 100615582834823) (leaf 105015642742935))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 66528306044981) (leaf 141303956119745))) (.fork (.fork (leaf 80823165411331) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 35738221977645))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 4587979)))) (.fork (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 64328208916533))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 136904298930389) (leaf 89619526868995)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))) (.fork (.fork (leaf 463107498759) (leaf 1104319288916514748262167855166)) (.fork (leaf 4456929) (leaf 72020360470531))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 69825364353055) (leaf 41743278143)))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 4587991))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 120406925860891) (leaf 119311039013061)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 66527500509225)) (.fork (leaf 54628696190) (leaf 132506789404873))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 66528440148023)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 4407707) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801))))) :=
  ⟨⟨⟨(endC h 38 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 1143923699357457876775989264462) (leaf 475188568873)))) (.fork (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 4555249)) (.fork (leaf 132504104607917) (leaf 123709622395033))) (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 4489709) (leaf 102814740275227)))) (.fork (.fork (.fork (leaf 56695539) (leaf 4292929)) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (.fork (leaf 4309289) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 4555259))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 135805324288227) (leaf 100617327796375))) (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (.fork (leaf 713101823203226734181090525200) (leaf 67627683438643)) (.fork (leaf 141303956250849) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (leaf 478275953455))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 4506059) (leaf 140203773255855))) (.fork (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 55531042054213))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 4358523) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 40266702889))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 5218508) (leaf 66524279136309))) (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4211019) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849))))) :=
  ⟨⟨⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4325753) (leaf 103915728511021))) (.fork (.fork (leaf 4440571) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)) (.fork (leaf 67627817787491) (leaf 141303419347177))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 4555241) (leaf 4424089))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 461630923525) (leaf 445120127705)) (.fork (leaf 58219437) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 69826975031351)) (.fork (leaf 139104664461493) (leaf 141303956119769))) (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 4522395) (leaf 56875785))))) :=
  ⟨⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 4342101) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 125908377215173)) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (.fork (leaf 4505991) (leaf 4260209)) (.fork (leaf 141304358904033) (leaf 62125695688749))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 69823216607263)) (.fork (leaf 141302345474265) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 61027123585063) (leaf 135804250415303))) (.fork (.fork (leaf 66528037642313) (leaf 119311441272983)) (.fork (leaf 643) (leaf 53762445))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 4588033) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 4571583))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 118207768879239)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 57432909) (leaf 4276569)) (.fork (leaf 141303419248833) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 105015105872015) (leaf 48933166964745))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4276581) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 466329117457)) (.fork (leaf 37934023614467) (leaf 85214231748627))))) (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 123710025212121) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 4342095) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (.fork (leaf 4506053) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 68727329300533) (leaf 4309325)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))) (.fork (.fork (leaf 86322065858587) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 57236277))) (.fork (.fork (leaf 141304358904001) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 141303956250857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 96211495673895)))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 66528037642281)) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 43433863667727)) (.fork (leaf 4407735) (leaf 43219853397))))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4473219)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 57731273482311) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (.fork (leaf 601) (leaf 123709890928797)) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 460020114175))))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 35737953542185) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 99509627953203) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 69826438094895)) (.fork (leaf 4424173) (leaf 102815008776219)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 4260137) (leaf 136905775456473)) (.fork (leaf 58384681) (leaf 97318390046765))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 1178595087991454503742496931932)))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 132507057856721)) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273)) (.fork (leaf 119311441764505) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 4587983))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 48934106603593)))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 53926305)) (.fork (leaf 4571523) (leaf 4538779))))) (.fork (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 4342099)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)))) (.fork (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4391269))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 44535523156041))) (.fork (.fork (leaf 139105067245789) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 69827243728991))))) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 135805190037703)) (.fork (leaf 55614063) (leaf 31339772813353))) (.fork (.fork (leaf 53565813) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 1267728283084220674326203465856)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 123709085573265) (leaf 4276601))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 453979579121)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 4358513)) (.fork (leaf 141304224751841) (leaf 62125695672361))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 96214716899367)) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 136905641205941) (leaf 57662313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727))) (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 48051224604) (leaf 127008828317795)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)) (.fork (leaf 4243795) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (leaf 50601672770))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 69823216672815) (leaf 443643552467))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 97318524477487)))) (.fork (.fork (.fork (leaf 96214716899371) (leaf 127007083520135)) (.fork (leaf 66527500738601) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (.fork (leaf 4342091) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 136905641238745) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 631) (leaf 4276535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 123709622509721) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903))))) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 96218744217647) (leaf 132506789388457))) (.fork (.fork (leaf 119307280507029) (leaf 458543538941)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 101716972740661) (leaf 83022322917507)) (.fork (leaf 56908557) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (.fork (leaf 48856629288) (leaf 46734143692805)) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 841863304062539150880236142612)) (.fork (leaf 140204713140347) (leaf 4587985))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 121506572230797) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 4506055) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 458812007165))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 35738356211759) (leaf 473846227747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424149) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 4342093)) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 86322065793051))))) (.fork (.fork (.fork (.fork (leaf 56531679) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 55401045)) (.fork (leaf 4522421) (leaf 69825364418591))) (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036)))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 35737416605737)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 4424169) (leaf 1010224360840251973481320841240)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 141302345474257)) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 105015105904807) (leaf 4325759))))) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 4407703)) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 29140078370853) (leaf 66528440279095)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 4407731) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4497955)) (.fork (leaf 52229017165851) (leaf 4587977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603)))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 965653078595662189055595044870)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 66526426865737))) (.fork (.fork (leaf 67627146567723) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))) (.fork (.fork (leaf 4587989) (leaf 62129454227497)) (.fork (leaf 1084509830362490931464203714614) (leaf 639)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342049) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 99509896388659))) (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4440557)) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 114908697059469))))) (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 4407719)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 454248047345)))) (.fork (.fork (.fork (leaf 629) (leaf 4210999)) (.fork (leaf 110512261111943) (leaf 67627683438675))) (.fork (.fork (leaf 141303419347153) (leaf 141304224555201)) (.fork (leaf 138004616012003) (leaf 4473241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 653673446877058986333161201670) (leaf 4596271))) (.fork (.fork (leaf 56892171) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4571537)))))) (.fork (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 4260105) (leaf 599))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 96218475782191) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 132506789159081)) (.fork (leaf 119309428007063) (leaf 56138415))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 69823350956087) (leaf 54122937))))) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 5218380) (leaf 53582199)))) (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 16476099295160590435) (leaf 44535523156043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 132505178595473) (leaf 4301323)))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 56630151028807) (leaf 55433817)) (.fork (leaf 41877512257) (leaf 110510650499207))))) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 54335955)) (.fork (leaf 4506063) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 141304358985919) (leaf 4522391)))))) (.fork (.fork (.fork (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 4538755)))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 4276563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 4424117) (leaf 53002939))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 123709890961617) (leaf 96217938927759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 105015240155183))) (.fork (.fork (leaf 66528440164439) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 138005152948451) (leaf 4555265))) (.fork (.fork (leaf 99513654485043) (leaf 136903761928345)) (.fork (leaf 4440451) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4588013)) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305)))) (.fork (.fork (.fork (leaf 4506023) (leaf 58384695)) (.fork (leaf 103915459813421) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 100615582834823) (leaf 105015642742935)))))) (.fork (.fork (.fork (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 66528306044981) (leaf 141303956119745))) (.fork (.fork (leaf 80823165411331) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 35738221977645))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 4587979)))) (.fork (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 64328208916533))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 136904298930389) (leaf 89619526868995)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))) (.fork (.fork (leaf 463107498759) (leaf 1104319288916514748262167855166)) (.fork (leaf 4456929) (leaf 72020360470531))))) (.fork (.fork (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 69825364353055) (leaf 41743278143)))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 4587991)))))) (.fork (.fork (.fork (.fork (.fork (leaf 120406925860891) (leaf 119311039013061)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 66527500509225)) (.fork (leaf 54628696190) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 66528440148023)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 4407707) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 1143923699357457876775989264462) (leaf 475188568873)))) (.fork (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 4555249)) (.fork (leaf 132504104607917) (leaf 123709622395033))) (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 4489709) (leaf 102814740275227)))) (.fork (.fork (.fork (leaf 56695539) (leaf 4292929)) (.fork (leaf 127008962797667) (leaf 54712833))) (.fork (.fork (leaf 4309289) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 4555259))))) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 135805324288227) (leaf 100617327796375))) (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (.fork (leaf 713101823203226734181090525200) (leaf 67627683438643)) (.fork (leaf 141303956250849) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 931005867666333557035696324664)) (.fork (leaf 127004935774343) (leaf 478275953455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 4506059) (leaf 140203773255855))) (.fork (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 4358523) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 40266702889)))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112)) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 5218508) (leaf 66524279136309))) (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4211019) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4325753) (leaf 103915728511021))) (.fork (.fork (leaf 4440571) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625)))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)) (.fork (leaf 67627817787491) (leaf 141303419347177))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 4555241) (leaf 4424089))))) (.fork (.fork (.fork (.fork (leaf 461630923525) (leaf 445120127705)) (.fork (leaf 58219437) (leaf 457335431929))) (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 69826975031351)) (.fork (leaf 139104664461493) (leaf 141303956119769))) (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 4342101) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 125908377215173)) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (.fork (leaf 4505991) (leaf 4260209)) (.fork (leaf 141304358904033) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 69823216607263)) (.fork (leaf 141302345474265) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 61027123585063) (leaf 135804250415303))) (.fork (.fork (leaf 66528037642313) (leaf 119311441272983)) (.fork (leaf 643) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 4588033) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 4571583))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 118207768879239)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 57432909) (leaf 4276569)) (.fork (leaf 141303419248833) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 105015105872015) (leaf 48933166964745))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4276581) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,105665760641232717844510,4376341768697282874661108975269075587139,64095750325580225478420028559436,14383355602767949,127596536630518583380,116292382422731106390101,8451416384296620163979120728,8448998237527640862274719834,8448998237509485726276882523,8451416384296690532723298397,559878120757257931113495510918467709,4376345500660649946568466981563312214147,147384471694,109803245711,127596536630519107734,122368679916897112215,8313575523995877288760840353,3822993396831870252159535780002,4476666848432160529054060122275,4476647504438383016675815592100,36775956645,40534511782,44830003367,45366939816,49125494953,51273240746,51810177195,52884050092,53420986541,53957922990,54494859439,55568732336,56105668785,56642605234,57179541683,57716478132,58253414581,59327287478,59864223927,62548906168,64159715513,64696651962,66307461307,66844397756,170744811709,7933077041195102842633949374,1901354979520,1907260625089,127989809984170758339,15624128417435854,15575371702440143,1038482444534174224814290,8451416384314775299976958190,303476245283290184458277107,7824191961460051536177631477,14334971185565949,2414432684983263628590879497600139828944789905182985,1761687081226,6992121105294975251100876247308,120541450510,122688147728,146312696081,150605435154,148996395283,1807715524319600500703966713974811319767319,145238757656,147384996121,7824196683826534405822845211,54766539037,281811264703101614960239757234191733022,129132171553,114098213154,4375833734901530607620329944518863458607,118260847290719539505,121467608145554379063,117432083801528930629,281815159004974887521045105129060307271,121503834853592469833,244597424051107799771622916636940865867,252573684006177816238196290913606439244,300707184746433506198922790395136668961347834204,8153984033592630577723019615,4482700129461215894136961126892461298017,8560440773122258826367439206,106551312390378294972775,281815158975264327168581929053797486952,148461097321,150606221674,1840079802731,959924146214113622600290669,535943926570914310802371699988861294,543083334751399698791601132441538930,544868186796521045788908490554708339,3644632100508856551023087980916,328339924373105307060460657119346495861,15324652449206649,1797660381564,1803565961597,15320253865824638,1031704150026294503215496,145237709196,1798198038926,547203061275896807994572297112228257,1798735696290,311057201673539447808240220712296157604,150605697445,148997968294,126769088193474859432,567164715057864448183450861143331243,1846523040172,1852427899310,121503641340619854255,1834710438320,15126698479161779,15478992077164982,1028742545615871454319033,1025495918658898573234618,1022249291701925692150203,15223485031092670,25151980588367353846827924534792639,14682453367886273,14682447462109636,145239019973,281811021314183953288591506789509632454,121467801659600867785,15474204284391882,15421421283807691,148459786705,744514928639442165427915797643880244210234799951090451176727767535983890903,123125328636371276248,15131114779873753,69235813989854400959545846600155,126764729727234609628,38682501290526603175637321275183071092642274,4721985020816235739213540194724495856102,3268289863133344097525284803047,70581075010332554258768285503979,1051739546661867618931183,567179788214572678761046820105851383,147386044920,300707217791043185134338097524095799099822019068,4615343940339763719919879950845,309730488805481682230601140518833459710,1851355468287]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11248175527913058631697608722469708654207625627859698790682930486281944842521379670885660331059474766536309286435077714510617264914050245009842671180833108537737183037148855581555630281077741887792573767456526164634951575514429837439522093269207706114282356135009374079007156878278454158954282748422219044030752671987430936901052633653862976013772048116297256638112793646627261645627349566833693845411541334887826122409418862886183489518590656514903161123134835792638993512033759853928464705998307157735743925966049482479635622032122922366815582270036637016170345796150404974175336048147188908153803407535430886114962768625489224482860877787460565446702051772220121128965179454373305151719336994097699021645598767527825438425552552455311641125529196318220977226271162217982142006878005143137339558161527057194483322922885894855403586626775121259149769782672291136985029881702962990675500457676473994123831384301982450826112846672735098934517109807710065482784392535015294594756591221673733291290649183851656522817253170833147022591409385682935634209477825254293543410736147464202841403077356599855687678992731554539569891296253894795287163579053635910095065470151421508670809563017645098653052575751281567417208937910185342161511179677014908538852612606066728517307412985424624314892888102820106820941270819114893021660017865246249577291787977617934740469005575003796322789024156635254027335450237434301344252705719186553060429725153452527346136723732060971101053159292275249071918257195753839497556415515106874161092993495632518731479115178288338972464500989552345214981863977553351073922114359033972906559298248597985155951740007448291390372484521418586356514167379005240419463117688859732805666863618326059869632759498804891052568968090243129426608211061906660392970106914304290598767634538141509241169854821780279264956733037266981416687575600840133718566287882313835225544704246715102397500956037994108554895452818529948811686864914681770126743682472967664754506854831690709134316070687661305266080655211617372603416174893364644090840381396794290909453447263799243863762792655102261513241560430157668749471337333322457835314114470904254586405827329676344705672881111318212093304369135169849046847512281224932775873017545204531944537842776298956404307750620609466552702069010342541333201611964223280589893201308236598055533576233138120690809213748870493865881398122452536922475431927987471488008634854784366500814440026962095805833188558489536653608052326497484240257102384079658588685170747159126582104348529075321418770704772460267514889274121192640917554314899295720754833004651628936861217261428410763425099888023058890402036724244034698593296134201247008665164547354167179154237487252768483005296482705403498114116429524684998282613352664410707239754887798912661665175484838480150476921631408885141248171038549065156743669733726346433642884587652431706844120564442369510157631238358292188440631402519606108132265023434122136217642940573700379900975102647519373748898859149850704268671364995013048160806062173120955499737265990556797196108878739092683129759114018156893901877833414917454916868624910764617271551720205143398410474447491858608508699783243728440770792688725592415022117368171249418875673486164894056012603630671009030297331552944473260641387560229492991710077556414213322738080817636411605999083232137487442671266824362)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [148995609090,122688934403,15025548778312198,2595929708784708785157147073648027818684162257457721,148458738234,114098475579,646592081830609853978688502948010107678567147433103935,14928779943711298,122296565148254540355,135573836357,84776730019711454914702035512877163176652828840518,127161046494980149856,1051739115552189626389089,8398524109233535368553402978,8345329897430965788102201955,4406449951068604389518596624546099466852,126372767029025149541,8371927150906203168004215398,4479558951170266225448576537063611011688,128386126751916298875,8451413137669663191098036862,45110495644783211040979675639321215,1041729071504341245629060,121503834854666343046,126764681347112178311,123918058929422537353,4971874301383395579727426818698,124314230557874655883,8451413137669733559842214541,244591987919667144500475095206665294478,121936281575574475407,127161042247548441232,3367337155829698736964179202705,68800059097207241285037682954899,3367337155239348876812875338388,285804384960600707011213509683399037599,4437010451524426632295009489569,69235813985132034476676201386659,8533844405090736984523903655,1870148244136,41945271053836209382297112546185898,15122317612913323,69907439983678096490954147074735,70581075010332608579074835452595,70581073804653415921418541830836,225985960004830868458990729612585734837,15623750214062776,271179793743935201531046476141237637824,145237971650,14981562944295619,120674974606304744133,69235813991036703948119510979274,319266656012840417694990799296415335179576429826943303745020990168,4736615763168766612058005986942802563802,120540926684,36347989611633514874268631266464478,219333248337025400654317630065960129250,69235815202176403069772645077732,69235818830280045900932190638823,4498792517521652513444419076240152007410,147387618035,36347989618887512621907166960292597,43893531317140859200334999466349303,303082401606292808860307489078749958905,2439314832576714665409562650273912344023803,281815078043705989663732045959830704893,15623756119839486,121900248380509000447,4736713942984869075854294350433337348864,4179563652427549416711757435649,679525195555207792113570218077626380182373975724659459,622643550625912682247584977696274170711936828149601030,76006292801014731719675900597689862230668741186313,46710264586,148457952019,300614889263531903454988079865652624839596413725,14827588903342878,1045270882404120682926881,127596536656289436451,249914985150582943811691784691282252581,4377674729290289191532623603213304697645,36696158793412051756081438883673414190601007,38050785728366271037101402263578900571460409,300704310045651759818437364101932021663586685756,1038482426519775446143807,36347989618887512621907166960292673,69927249525980883532012458185539,24015571421208787734643801228251975,1798197318472,122296560900822831945,1051739561584473791107921,21332305900543458188554369938436860055361648922719458153,14179337922351980,8451390411280832438460289919,34400759437766595860423767918941077,1845984662423,1038482372476579113145240,196739374185455023465907422772568724377,1845986104218,1857798706075,2579132422782734257734509534039403179890805988987814,42269611266746657269405941041075112,67015208347422098322408739607476,271180036934751020713509114522490377142,244597423456874819511891398246761239479,1031694024579704590013370,1363491271099000420213231721720951174097424172755920015170048958,36707436011432756142875011244777478044095423,36843219267795362675362925625846765180785614,99063206863,4391787066999378865508989894490392204244,749590583038794669515907003058926655749846031936172483281515592236866311134,30506011840789485154589468643824609,212692057483966287548131021742082003940,64987088914085874998857036829669,8451637450077511537241461737,14836409692427242,1640337199583885855718865682745492379447347818059535343,67237149145333539506497916461064902861678644302834,69927251863552292394157164565492,67237149145334869059041965596307346540899143783414,4683857179611954934390440186812949071432664098561463948279,4017082708472505085783492550499162749850844883876392637423001785280804350734734335]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 479515769151699898561586530339097310052733107666777798158661095082629136799423294070317156255303449853953438791680636909539520116257467712518533353879903540945642637302765844485507427749734212068640215105750170397668367029495283128790468543119997119954953124982066308803128264900914585524521278565358270015654137721143271018068924235390264949718381676882995472303840225650320572159708942170437159180375675972035044573291649109410735272918079587950997352372269486070925238611773908634219468383951336179293402426852164317189384773984309080161111909442299313281825625684191025295000927905963486095274267776905291907134091579095554812996745002484030253957262396143010438612672444570752252070802492810746486755314375824122372866558353093920627359372353502934425807530784778463476774303167877963052417378975531654392363675007534605190808115055120947605830747000403858046200778816622845489780417468975125487704975918328960629218850949911289717307646899741421001856269859119113777700211294662424316570639350759122548456776018637187025881206100665977241492151806522061852905893298476112832618546063934047695027001327085616287241428264215144709559297449418230932921109644504073349045545398173169273155664977196419191205155718000524947456173300194874091411964928624917308196906674505873220363860221898873176123083452640827254326342313827494366106933985966500739648977964436174403321341549957163079361389322596583730195646905797948327819579497396286994589653203000315423724642131557727821445614927522554483597498869657411134772810327608149657548690547990972231539858799417875469953405102733723412723232414387015101925915580664723500883848926583681839519810131386843048512467807581352348170205995967202952586996155907534583063645993186987466808211863859435525891487879353516296632386870933646070720070737250274011115998424227323935256699118896335549508310249329060138000853456695254180540549437069475081897810410773128941487925144094314666429862324487346430787182710876269455326943719963025467653726363496814940652832964347100066236602630125835621585363462940777570270374851006891478439680902244782648455044656481711763384484543064952996631188924587651853019108776294035977558979039000461135476964560098365207770861091491401945553390893434887799627861081549335047912476325293513891391032098301875639046833422561124088414516600183561709363856486434921452254663400583066365004219340623738527583032857766663061900432457958182102891361916518778206819685778038867431076338323210804638545166529734481175277491525602694606663259967558772693349875276976351605298978576460764033434921603073284664073738174388642128918783154396399390618740216665285199585820684052332133098653038421657606918167019255367192965982929392380681949434036803672940135895548995861682118710733766973730215574522931432316523077289964163526841972053021995931516872058629122150459109714718681204335490563834761406059665073222242275235719760179810693081645514762807670011237038482281809245943165589346426750793003096154756725506045598932031681132666080458161316197455600336734079228718752633663735519447894947030029157587033889388224447501058611051795928261523147321617621198103773714922329747176214068293644545365279199808451106185862307381389570840117833445915400154310285284786308168350710453416276762205314924364972832517221960407454341330154927640963714373)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1047162827177465457821361773076964072335934343231253034209951387573876592693693767990534214670,4575714142308980677426222142479,4833217762395335503453115126877,4391785119888056914948629195554268746850,21238985383766180546053229042178595757882350996345763598169213832247205901828317668193751967067074595247673744123487051683103,7879807271528807347859330340,95142064855619948178544558559587375517633175096571710443643378153395506,6384874897317932092037975580067101329828071595817324211666987142834665893762391,25151445798269497118827035401327961,8507248037779784481425691998,36707069096801454345566233332024195258881375,4391781874544064005652832688806975083880,302755760807913678040264730096114691513589536107,128386078372599272815,4391781874623292168167097026400519034230,302755760813230590023404393587729919754710914426,67037232481264139153659410847124,66819355034349912225277164983701,36946601296606124274756002221073070804800920,37066380689762294613895110082889053215233433,37186160082918464953034217944705035625665946,37305939476074635292173325806521018036098459,37545498262386975970451541530152982856963485,36707085047537403764556708177708918623016352,15276268031677857,4479510922186552039165387749262180324780,8345251977951424170941322676,8318655609919902329097786805,8292059241888380487254250934,8265462873856858645410715063,8238866505825336803567179192,4575714142308998702820921644473,5358039045545741793034449819067,3971546201546115885147430688188,124314375698778887615,123161357585078851008,147385456065,559878120757249813249022404493907401,281811264752620426343080500554430125516,302756109267691229047530643574943158126480823771,4338039321449963725856814863836,4337971620718603565688125330909,274454940333379726998607332,27585275527173273435002816290231783,148459984360,123918058931033347562,303467979844908465599124975,69235813991036703948121926899184,8451637449356935600889206257,36347989608005851935651821093950962,4199311454362698736779508880883,2931588308253025844315112642037,29857420400348812579478538015905270,30506536735829361033118351235913207,2069083619378608670623304015164262036444664,37970849813664483375029323816408569,34400759437766595860423767918646778,244591987919674399236038446894653281787,297767923898524739429878253207264695804,36997363477330665144080504037938685,24015403004543931401038843736167934,25962752096817538778953089885312511]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1153759755919813386314621994807831869867257744622795618603281647661501073560497663840827977427898023510684359355346766056263564159524992840179105423077351032847309404786823945065706525883211871219107011150742336526740067979780293654441314130074959050228524560041789663601699173329192784278256571152065581411011957665880510589674530982719995826285886929803603083356390781718631760303558329847864752125420717195763039384905983261628488404394401386822351478632071271645793942726312533559807034106441855034088147331746356738200460992300040353341808259905987787653408198481154551465374410912474421257227866376618228506283379360186109930898296095481074797282013762460969703583011876465979218212586827074586402079905489094562266975519224660218324584554515477444700142548420265588212756501744764788290304463540456581596700464192508681118284611940408249807890351080144270615881006722455797054472707607086090546959507166293607420209817736439410966333610914821613403223776123905175745131460180787178222046197749133004900369501797578132959477095871759935982476856582336555811173217447571366010427629421708870841151230490942454403939804759726438805383785341238695170291207347766800778527918387563546200514102656414629544432411901461517966642032901991474234458641826540573468644034372638359080986581098907276294807744366979946291110215937490316158877600505726859417138567725708702194424647605146798290939546123930788729340869249559034877891330143223313259449878455385300598195443857090557111683733575488411994971770631594150640632245867919403735079709530642794009575288289553026720383247607983148971879275663953625658208319346215457502109176341285785765887015187709615206093752181048183317584409478133017256559533998750072235296922747480128413459742871925392238053587962623655078120458172266199257419115461804145340753770701981026795203340548734603419642615812341531404343349721462130099532154891495176802781829232872457647025172813081833767703664049226755093877588341331843009750460458091492161886556998716778263011810423764259138267377817515305548292718853250143693475609674971984964684330888094062920563748361537883165412953867227409276003814433017374000844018820409782212686961975071889036164256850597156670665762706578205702415891615693917826290827827217743625983434611726195192943555743793735116969223714989883884215673948406103858461312824028696891166406378401234347230374176021239635892417568903796661730484973167407035487617865824926298161018929038970559179924480641618960771852820980840713027297303404053727687943303700484801693654890926152342332459754286463683735034932605442965539442354323308824254150430766669187633061725734227252147018172287210968535266640014664770574538460988922297738602772862863154527223656271662842903924476309312037990262837752127495032707765117807967621006675788630423914521796788766064413870613638219852399026551289483025729638608988723846503044729675462759118552056981125212802204616376170915239242973446758686123319302733173513167293761001326678581105366390079778457148)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2614616411533125878225601500672,4912437462133768681051288770049,4516285764802221305012859180546,4595523601084369933857034868228,3644650234838908665829292250631,3248480404358026903089244673544,3644650234838872628229737813513,3644650234838908665822849799690,3307908780684086572791647114763,3723878398533908756916214699533,3723869935610413541557664486926,3070166259093691435659924542991,3723878398533908756920509666833,4516285765982939033117443495442,4516266421989107470946063881747,4516285765982939033116906624532,4516285765982812925730270483989,4654951975344502349295367427606,4635142517454610866996138087959,4635142517454610866992379991576,4635142516864261006841076127257,4991675297235325671585865274906,4635142517454556817199781778972,3723878398533872701730916668957,4338039320564501984921908876830,3406927058127680724413459469855,4833208089955706870690890389024,3327718239459457803827758503457,4833217762395335503453114078754,4575694797429831507103957063204,4575714140242945341170752362021,3367337155829644687171580991014,27585315112239720600590357585597991,27585275498158020602459598824805928,52645795209517865554673097560528563355726451677443516616169832418502297460047713833,82949852973047826185738552011429001487106196379178,200236474558579816371931846038268112725488876131883,1774036620845,1810011362862,1810548299311,1834173503024,1869611308593,1881960846898,1894310385203,5486784809631421341623958738484,44947780779418154409083135273932341,44785719597174923942692205560665654,44461201043516497215909049540089399,44947978874004137306083783570953784,44461379309302662587322272380753465,44785977091124784314196519618745914,43812421430149504133847051557017147,45434994447018386152554990564087356,578212002633638396551788109022762557,38803245693227757678421519636638503999542846,4736724327786593931330864671223300691520,350936555694264008684753275828303763009,146312173122,146312959555,5397653126802873961831221794373,44217812128272677170821682524657223,44217990394058842542234905365321289,44218069622222537542325996582737483,44218049870799285927118155486926413,44218168734806821381909232891008591,139865986640,139866052177,2836760639152245844196677129530331121489491,42269690494910352269497032258491989,42269789607494636109080268566763095,138791327320,138791982681,138792113754,145236923995,145237448284,145238234717,145238627934,145238890079,145239807584,145240069729,43893095480028267547037878207059555,43893293574614250444038526504080997,43893650181148394655126076870432359,150606681704,150606943849,5556109451831402637018309695083,142551324268,43081085991640702926038158618203758,144159577711,144160364144,147387094641,5437267208060006130627993769587,44542588175880964269109152603313781,44542568424457712653901311507502711,148458673784,148458935929,148459656826,148459722363,148459853436,148460836477,148461033086,5476881289317138299424765744768,44866651141003547727387346268788354,44867027501375695995801217406473860,44867086978116139380684467528078982,148996068999,148997707400,148998231689,148998493834,45029366006368604359283886634178187,45029465118952888198867122942449293,140938811022,140939728527,140939925136,140940973713,142012094098,142013273747,142014453396,4482841781572202090898263411151802996373,125503519517135869591,125539552712201344665,126296249811261003419,126332283006326478492,69235813992955435547764557420191,2496253717703248936780789278260261262172851150100129,2496253896109210525350292964204434170142899218519715,123125328637445150373,167569803097213810891766147466089669820501531950235544295081,36962998660951939142250800645802330245306028,124314472455802132141,558093268712135992523297119877666479,127989809983096886960,8615846824533484254498002609,8589250456465924819005478580,123125280256248846006,20317609429279782822321067702287476302017735682907281081,36843219267795729181776880734129774940722877,36843219267795768795858137866298572786439873,2512330503322831251735285340336399737344138510702275,554523564621892117937061686239762117,554523564621893003380777224298436295,2512330770931773634589540869252659099299210613331657,124710789224084608716,125539504332078913230,4586521565243464228630873813984763254481,125503519518209742546,125539552713275217619,4601143073207005451210001295472451393238,4586521565253371375722615702271308928729,8424816474508384708024342236,127125013299914675934,127989761602974455519,8533633080181671171888518881,121467801658526996195,119053577583770801893,119089610778836276967,36456603330169700518332240666495774925887210,120711007801370220269,4453598765664926688139461968050586982127,2463369306589456000296122675194262613427158792640241,298786750894781312776087301023970678516867602165,3049092192575986951805936803254530428999415,2967424424514961720574726897470906058249978,1796777971756205066891312161756930212206332,4476666850645913948481252333310,4476665639506340921022762555136,27422946894268903300566948704786178,304413576891686010984105447355374999301,38620203875945421084130091742369543,34401264526975211570229864595396361,34401264526975211570229864594413323,281815159004980933183323050757121480461,34401264526975211516177872167638799,34401264523347696187571036261455632,34400789154372610601545474997753618,40080557174451331428278888808519443,36186334530543126292360011998664469,36186334530543126292342419812620055,34238985495088146722386423364818713,34238985495089327422093531833014042,25962752021863695240988312292726556,26773998937976510772478590708946717,36835133924361464179372770690438943,40729594281769365617581106337093409,40729594281769217737377141439010594,34401254644007079032566122948040487,6384875891277245816547763529850613959524784987988661452859054233584342000572201,2221506862569480368939064468023699483399979,3005520094411442905564027346306787143685933,3049097510704993905522597597623754572601135,2983763296256173720537629672996855076001585,38803229741518084215638617454737763683702581,2918412455503597612644984853413215176398647,2967408469316297797656129390274429104002874,362234994638955640049776236956856424253,2967429742643968674291387691840130201851712,359576538647385808303968622836295735107,2989207814126987973786964487987984642774854,2858522758925512443075430922505223971182409,29856826167367814509814035403675467,1132580026283603082657978900539700616369997,4757443903971652270412137347760225573182325500667321227087,9278111914186125189591546844328878103845148497,9634972838023451774994857062778854842825447251,84776730019711454914702050021020106358311085152085,1050918240641103760443818902854435432830810,15659832777078005272823424329455454,34400878286055439148925267734697824,69909253375505328485190044751717,8533844406189608695457748839,271177440578341782070598846770808887145,7347256914216148301961864997782483290867953478203401307890090423097205,69691375927705657841269740214135,2381541227160701566647584386968103480880569019111289,271180036964486970131713954655714940794,29856826158901496777631729706243963,37212347222892514637212996701470864545585020,1051738321682768973371268,99063601029,81963795899049060263582316836150626851599763541182996311447432,10005346179083137239206825704513470441249777844325100296074,1200322533848503397653905543565075848527577961305216910,8424816769656296485252339599,314843668570594936916518883328865733766395893653,568949567110239497726448377653204886,8478009210553279853588748185,565379863012743101186143503030163354,567164715056655078543100153860986780,7879802549162324478214117277,121467608145554380702,8337787474496935696624022807768513709566877693507207796641,4601143073207005451210001302069521160098,4601143073197098295116248308012542859171,69909257002875334939249959606181,8615847119681389467405227942,51629039919294467069362854459080588832932747856416997452388271,168599646088449903547065063702605376333050233733291840739251,68344497162750221343874805241782,2463651767751917338978543133861146590904469015336893,29856974733472189069246165476153279,317876058045839865010221306329915910777189341120,304718574845161923883985786782936213939007100865,308643157535005524251315497354529103360836081604,565232676908339335781865885956937696,36711272118320581805234073728503995969935334,34401432883192891425335827228760040,30600755633355940208287539752824830126945647043871465400009338703879653777072024459254,294727530659368134573613321104687364525334304760,294727666776302586936353454073241758413459920889,1051739150345117590460411,8315993670693051880072976383]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20996271037651467017242321224225825934632608758636116718785253654501898222507305872312317349961445481021821640855585375951475744402460795146104556744559497605788491655918545301284137855301537221541193614859826007371228159928639581390097720091438397060610281103870456113538680145802374758548990225085900030358849967312915974735999382853002223165278302979622438328226946099252608949297458828872023357138856895070158306417480126565052808999509528874779804194321513359864089464965523377418613599152788297395252897993892483788900305375527999179080583363540674590668082292804349012117358277882710516683808586979412982458378537464724643721771649834700548286363490059269039909918482095075689564254340178435816558224346835458293762412323856649520165728751761617255305321821246640134546690235793406775741577803283882031419613479604058983989011042703574382963458370314442724820696182347765796871630950886146451324455004666126862738932682547780795394140715456037204962304993937257790965132957163688675952050010787691673210347980029220700587745824263559988042235975995446975257468493253571365623366652113739219569357655516956323728322121934989263359761283333588185082733146532624897880905906624629629833777634684343407375603649132019903583263753294844376520624615808297320467619211490646148233944203884585186243178209091082438336528521352051267269631491789217478562844154650580248030402259856100505889667303808779135041094026732210633724569565835256650665250219522627301322660019815758514404714798552732586950495281544739421306428194430838064114395485025883715220050872682530631936908456086821196969274470847776831655013109177024522652198449867476638215569746244196386032905394841092540043404072506338993210662650283420249909217389323929758453950918049955201242165305658892210265616656461541586863225541421356249476083839283794675073231283739417596371229478412471008436760111111762925003715219821510473172348553383040167949149178000963012008912624710524729666283452791423697919899480691128314688872388392410140968709113399331434316178289977408511245309608839076611945316927167019093885591595815772984125885667368663735962373661437568613157119408634007428922718262898903148626509786370801596441997582469677821601224146412301545058108422329433772178589282925691938383728461042118901981705886659645726548624303987542108878519580033173247311507503307346133071357132963091727654459080106684713900541621836203267222762233526657590665551692777174780215502425513607245419864563292014758088209403993318685841572453234570074174765720897789721283442520961183770691663943938322842202759843418966463735204764499266729425757614189373399127395857871572835961191494530279697058057298253110437814188950319264866310312540641859989958376680852346790337191259588182368416643052620044653097776414115625056573911358282680962506596864785588443077454503513628435480177683665742087770514288724111012915920495572383258767037660569909193289930382292238539857836773763089963894024583509226094805469136636017605370038389418563709261480778406502332670134031153583496596107289252580075542558544441234170386269372025761364914554569222486765988426330707862735208518372828827714148712933469350272064754278052950544924370881066080917205212233437091279656078266725826172904861611301311432400047842917516106712625208176021460955827573654060518606113888634739781559918116383627324459270522742484449987504983927515044243391404912713110222204526705780160399254633962480336351765258522548190785623124867541210829242534505544369395808641280435786196889265700708205720737103513678006663548945226229420589315463141969250663693547844633547426069635488359432373944082200579180938724981177260787553541815673897198204140577018861103955927323238750051507979519143736478831248580833812946513805224733816145746177444555133667241000898301618138597796948345990)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8534839054684247048303482883,536331471165347983835383557687187461,346273872907291947653019630327359215623,1017796322570415817121887926671541647163846713623549960,8533626586927744031986620425,34481918767396380456047135513384970,985574056089770304439594369315493324265487,8163058316718297840106513367656345928785991706,40729594281769217791420337773320221,168599678995253297879594115882938782982772780623556805498910,300739710484288531277291737538220368965737846819,20718694437217847327955067775029860144195463892674123821,1048517509072986083399726,559878120758468183801602772959041588,49622210463121140461475457206893209447422902730765457310635513814156484012706732095,6302373032638299344324263604528877272834833533833218365515,298786750894781799593531869921193022049281185868,212686864563100137711684613937781184589,25962752021862809779258375456331854,559878120776602071095822210579634255,3644632099475280368362979760208,44866611522087620568610942036580434,8425041082045989695397926995,44217574414771062262949809348253781,8424816769656296485252339798,8478009210553350222332926041,5394926129280656670787960911492895205910105802515981801563,2945651004599384541626406700688271872792668,11502122458035283823908565029661628143452472971715395179718285301856,4601143073197098299838614790882188073058,90988111978367792317067710560064309191848798460005,1041729107541934894618727,1048517509358860717889640,69909257002875335211928843458666,35992595757355259388912373816960181220776043,35988392737945799721885320467704800186833012,8507248038050211569595914360,8507248038050141200851736698,38803245693227757678420338630653635521321084,29856826167367962137818616701556861,1051739150345126180395135,787004677630720081713821830196985367291061184246530776508413762473637812366,29856974723800044138110248872810639,84777220679661965473161648715970166599701682559122,567244099596145945448374876422084756,124710595710038120598,567245862637950685594807562069448856,38067225435891838160488710591369944214870176,764385595246623956326301184915872945096282719087472437685883599717451012265,68560266232704719419555097450667,20718701016250022022946881583839483601746658486751697071,2529427459355003072871142133728968144494813825046709,69909260629505039838295317289144,29856826167367519415952051579295944,570911811031784087508575155484432585,88065599320104341757138029657291773058649797695694,82950254386461399736955099655538590859119355762896,88065599412657157875626114214013716116204518119634,20724095055425530968592177802433269745991486755665516766,225978901399467791160198382917081766111,317876188718921790901635134230184412847604668642,38803245693227777485462443386645882029971684,20721706229928632769135362788915068366131907546857347301,20721706229928632769135362868149275509494318279295408365,570911811031784087796875900380322032,129130600691,38803245693227757678422257506401452381608180,317876188718921790901635134230040244880822671606,570911811031785120832558426624694519,43893660031469478900555529853540601,570911811031785120832488057880516862,570911811031784087796805531636144386,2529137504543194252440372186996377630115109632317700,244587119893723480044744531532855023877,38767641652717348960163913403250045420081984381952366811890097359984038790874434150833153382854749647813930368599324297892639742728464,10750195240802875717249189663365845424049068307,570977825789833797331625842996746517,303082401695424491688854906256226359575,8533845291507447745933613337,70581019604872646338391249361179,2529137682949155841009875872940550538085157700737312,70581019604872646303198287337765,2529137772152136635294627715912636992070181734947111,43811916353031327337919755433548072,1269244028017125414454648172805413959995572137488816427,3307929330356966651036255099182,51297154795950634884853992243849726455626743509564166381928263390153799399523850550,29856974723800044552443613345651000,6261870096556031607330743099259136651840803688236640870045065239401900258990398,4736712725743140097447671196215941437759,36347989610424589072672802137446720,90303078598085995632721248341554668179359770436418747811121336738847041,2601949181111749847287841209611016479100175239688154760790533485369671,679528483933924459735915155114169722990865994234730830,776974057034190855927855643099066392565681657778777533542708413402299078997,281815159004980933183323050761953778006,317618740827749517847076151343322163489963219024948399138318850400,220668398984575424452448896747565357415,220668398984575424452448907742681635176,317876058045839864891368178683899636210820618602,37451935252869928556408701797450363463965037,21332292747296113372095643974363116738287460643491944820,679528484469175005624969197049721457440411370620983669,2529137682949155841009875872940550538085157700737405,7880733741073656191928867198,298776765779934936625173382496860678180902181250,985574056089770304439594279225908590549381,8073828112005269128414157296529625817807329670,536106195751264281188677644730866058,271180767418438420582623331999615293838,362234994718233369408034506071582579088,2463369306513232750105832442453505226757634267388305,34400759437766891080393138379135379,4199311454657918706149969074580,8151539913789796376506341782,36707063115356602951859854686460380541196695,36707063115356602951859854686460380541196696,366887292782708737477606301156369897882,2967429076082324603288062675563905038326171,8609084113712498059213715764769947221540739489,35536663516926800410136914683992482,50309848824289352348377934087498884595986394517408421973877975073813443033690118564,910015046636752696604320808494055418587236256774228684961701108140,12114131904622434874249428088745404909941162363805573257645,27658131886978054422606817686592451912893433169539966796251951047394587269089141486441348569522,317867902244478330172398832519661052210325756340,2221506862812869276928591581545175930640821,8832129679317390516057406966863084139629975993,889033276969251199371915828103569751561429202558917055,2482854356379633701165256825573220401912257,11182308758318382635477957915395671665306306704912591624642,70525929269966228143800633502545062859100117277133,86177978830,578199039156478248738738522048010707,6106192650954706691718751085419825911500346727732819892694,578199039156478248756772711766792671,359574915797112685091926811352596945376,34400957528725801172453352184945121,346273872986520110167428100701165328867,8615833542823565050775149029,2480459036722801457340908011232821476273540279933414,2529435344557651205417638598729455035971168517593577,4331966777151479587148907540714623179245,1050912258384876745964016805034154017692146,70580908382811221358903712881147,20721134342739961807856332660203071829789325905876851196,123125231877737224701,572681986048918154105028406223673855]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 35819426660531727612446513461225937829640696852003317710103268785248763110188868278507775223287995475365178325838089111724617560455128142335231944462879234744651135305649085662263578826234420496337321633320887821203696828105373664459001968988414330387087323268767748181355570159687945605343415782285331843629831136466739191571039663959882974796156256986104858557433370424394933534704227010864866568304237559686484010570664936509326803021220711817022198373046789093045824049659912408419411233785040831468309508501177983703151181700687994289993769756297058397180283835703905308916735883540942174279915573799156915323518098319817531136165126020409937686703483531365627912934151285990568677611531664248243511591855120545533030551413061407479501286014171426077289819331035548832704051838548580203429456539217253470838460266179979656611830864520412352177264676608822617791967304795916556816918863928181140172578676701369500554347614926858240796312805717306757123552930883102759371272982037664891769682530721142541644586404505375263732279761138112970246214945625398188824163490694973473469517750845127090922847945531624399210206458965467278660041612239456644229619750580740488201250089400548658140157684318451014605182239398161059095339440583116364516916626235279099407302672014781722336613943343875392803690797420364469482252620649818546288889671892814696074719264361738370404760436385326640436894404118667344304795088663750938731223305131502136631527971926652083199113906645689719499263845675750434670831612060804787390835455356570405568445381397683342963466547902139857184313280716649509236655608320144645781685031870919411514013447322294008615809669059000920499483161533630861316855463407274324186339741327176227835720160877670839315587604929412829619784099697641032576526046552881082483974511496111502400198286322963513176938866362534523275849895967995992040686675224390381065398517877590869534699000328271447678929629152360622377985202953942086808259291463223344855314217255796940549008433712390589624300081175151232362464663550640453675052205684335174279796240677792754538107392658537204864560386196287168500885371211674217928619211142003395676557515924242750386869627925423624689545998809231187487482140888365811589021727539499079719016877878444756249643811851915983819311502831616280276031150438681753354069994845341876025370674388348830966712315981988323072902141008515813369415919461237267378383136620178203293362783068992564067464426807668102777412138409443610728016566431516102236349113684557406562899609405883773789793609718457298291651264178894306690015892253779434818905840934826049169959104854351816881788638026223028085373338650671529557930944436145065345646660538937924248645594215438122886083979937549723255347547764465608658941695388753025200542963237464805501023344269172039306860509359314681004578695568252221668049882942684600651516333314345927053412766384468670993816570719055359190202246921252289989369001440715952354918430201017717378135779016395435323426989916125656948793844418576185203595275351532575568764808267251033065889368098710175235558441317786634274092652518933713209687289021320218106936492137264802995042870038508793334364628099736107413338769480909532083451002881136795658577221481124838058917397484075256931813976523169506634743896241787422291696175916796379736226039216056790173619406162173634069502621503668440571761165498862453621761078223670054748837830)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [314834761338691853084510382245084911214282152451,38802204917687013895478422843031132371425803,8369199392813455730207988237,8451637450077722649916709398,225080656611151526718445731506947163629265906939097586751554134814068337348224324160199825121450528,37484279964356260222635596507978273,352924069576128116292730444448106191395,69909260629505039908664060516902,24015403003335005581428613681814058,49983776694267837962003052808898025328976991566852881620711362972353833068054387243,2579196478429477144937530850459446735497214658124336,21128777551428141153487557716368384560010608651451800116,69907498015659915682935819311673,69235817621356081910089396623933,70580937397474190655024633322051,8533844848983805534307719757,21268923135684251970190711016741449685021720282282760784,70580937397621764607614309734998,297767923898524738987066316845128391255,271177359656683338692977124710313368152,577750106658907797129185770701959143902121952145611228929926816903473725545380735864995667069554033511114191981462400834575006,2480459036722784841422815467813261747230369340562081,171016477228976841759180617838366397257465014098596,2480459036722784841422815467813261747230369340562087,38802234160702921163622904360303588893792936,319032975355870600150449218270614526640,8832129678652614258888119817047789031479515825,2221512845718262144488152022644055622818483,3675256192697080500,265862476142304351442991720774760929973,427196300093375676588255518995942716067071879207222954180522349411559344410519048133308,567164715075998335477670298763926205,265862475865004571503547563730488793790,48615614181659172022633423147729262877022962398257164910172866,28383364787032834444002042172955938640553072095535384421189438224422410991,409297564186938677620020333074755392772588904968321146622689204884865161026221342038814,4824313316760908504570665730471779644315988137581243277726911804633385387880181771866138336955817998723561392693481327839808690996,11944421233732326291437192980922333648966009997856909255914995180294339092970662123837445952166556920689550109093305817414105384752474130877626704384464362475,239950500793835506833228031159296157419829684809039007499464454089362391495707210268490825369918414774682473236151488283831886063865421255536406373575697327353916477122046331028732159040502,1453561692581046078637203532791591059095922333061748820753346106490098985347433424671820257564575761854170218241901576225667480621624851266686798377622527]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32918349967308376322797973101722430206948167088921274255729834804774696599891752339872093676836477733282774951736418931093281184349576517025975382538140230222205251787475070749636585461350649767474913828760327240330499419832660935542694073271713193345674800389498999510290915073064323269249010702330016201501292928515169959744315684360343190183981033292834648191183872812175514823548405807446665028061675261641312700314011532717360167326118918506445165275208308455358477836807587163022903434943745688151139441834396862687396844348432987407996166571921139695456127939259399659258534263604089478383780416825676120492455162895533868789987151485794230720520954570731044273243664137654808614704345877535588029070637317436675769457045754804484155647697881499793830085874663230749830223658855617822359869829415567292963884560473783871545925687470129593784146029140235885452957268923385214328810039650200192334947206310483563819610932164495610416424067257686308377564127846121283343019375671153132590695747118110646933810071017331759843887447491502089901855512065032001373135616935185536333901775706904167213324982698933114583259969783921695746193719880753649991976266896762193267604318281017422956545274008182832643339427209116891726320748463718881065670391478790157922475259831087263703028477113762501877900930580627901589574636006354908535625841001069858462681880928323105974130418405830637216248659750259392167895167672989809233803189417713639752454942032748635816822166186179563942065105133866279166897291893426782093775412516212603998254772293492932091196869257830780277370042848615609427076095313646679613294331783494035327973494552128607588748096177128824563445048436496246384042710041732049073110744703476628779662376257409532668085445648897186093516647302334407521042022366761667915847033788327959878356035636856067445300738880052446262291677660538335320280471307151829273043207529480541960593095851725009132824037001723160983609574273978116299990273305873142961452589315366226841257628496178726243652673752151965729510805339205685827791219056864155563464074872925088906123380409044151573195698175264304611220878013129975268474883567620720403626137707686154888222816599398152492497211198553062628694597122869425893999634469824815155011537665470571296350282266540141968024614026488956103594283531259533981103963558224669712568138822942831636205523524246213224596367616132805877349268188042377091947518213585965770326240831998598605095611507834227378449406607382973570730685110083264956031887098422252167132308490644824779680330903206311005700596734137412022477223159816765770566789137150217329325580772914428896751049142915874878837257753676369484766865213577803313196025074727142627871650948028068671913910694264336466752936109259028628519690813855255504924673380142416099661594030224102516968669044644356793073235377045354414103898859227095142780132027748910331852025024089521683844893237499497811548)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [528804429267223776993679060678843439,308768962809821606156657475602095009107030416435,673541077636455971290034972110179822462631420034030647,13364714111732348604591701054101844184423554263557134720061,1333511111276417141792532387433457542743558707792844255872843109554983402123468260158578535915146980583375363324162910041932298269400169792343640096480334,82219369828660965871706100871288183960341790071890,128285918017291921441741362632306433273,21726775358960728931673675480231539767764732636129885586848335846540828275580139227930521695468034140917271842789660937086964621270884999093132538,172890909871692433360442463759846275409420460357415422836000305667026703968732712437917192270897098553781629664493057323522338472833323596244072897821,29856974723795912049418941108755745,15964584697831688126929190326676567985145233683893626290274750148573525467359818939216980770660937857735978,172870731302553859429618958401168811448161672775153635609693977379650160484663565622158409412403108651396782083190382478591275401428378600489646923253,8369199393371902084001930742,1048517509077384129650168,359575808550015500569336588244876369401,3431947826953344917865758199658489468910625188125442229487488083009633937535105054590901759]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21323532892307728483354679761230628754897120323211173243334282339395079285731979011091186299726933636507036150207886203485317482917840509897399560827555821666555057456732667452660947855217686022222504284836894870562255395668781666520001196243947274235100341070559496026766010637647085891091030363757501349326720566771462447894022538672526737409296347211985751186826328062083683569644482019181458054453895147623098190581916861931168204775225404268122262669052302572673894036688453029165449395216570808829585532858382782835306417675546329424779533865779743453328392133415949267136052845880489093629998093849413900163944468587252202187282814139809696175310541366367917899919986081622298875445220861189777923274810927888539948496902899165410850208220016945082908692272393734322254480713534708708101118996616674931321678763682269084614010752922113248903622816484383739697786808798677640485786116769405210268300207181200266609489865273747177136059824415654954677932614214098798925546373596994605703901455162526309459806502945361853620996324940663444010041164101847920046853492235855460997141261071293629986195285934921150035496781937616535753493411355785738686002505732608550381027972918003838450713058491625943135593757162212970708446904064733685267323098252731670032679762199516603901291607609411120578511827769041847229612475261990888155855526478121024016404091729529335038636224804267942581374092327636979954335096161502575868406322279575245231977771315062106668532530212631790542961450880334472852434980284782256322628309935884159925299499537711227072194071162186174549484023645408921091877359334535047524638073212100872504493330517626481101447815436289810285628089768146164095238794974144161825603215810463843567627042018800134438860874815002149847402838705152169721494133138160368739703717722894360651348849561803683211149536608803433861289049508583888217716331818153037010444671469534198109814622784813127332094952602462305911991591299304876334209193856672050496801786753027271250684399514286412992569310467765338059297749566163551356481073060412716478477991173660401995262994763470543879908222379948611809031771255357769835035128182120528245813038922065190506909124767885405821585056740501965112888605873594969574999341131437960737250946384987948866092523839674418598327120263315682781174535332368523565477874722535502962779760750634645988806368039958938586521934879228131050083305693658285365235100755273344983292604296248634434286581159228238707095355046066590470794615887306630773684631796830212474539140926332705348968523631015271367019873269876699266013076718674851831080820843113466537017485798280002064356871297315183896082758289296084258000058190834041994491187006782336091185771186166006255663292590777039920169021656461432230314055702599297726220341789528998145842625798020743709814)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3544849902192642756759846916344306539625190661459050225307118548487315327383662037607489505,5517594624257794746663287080293029215327017987863965343716,314450028422568465302208930372432163545591207303510211091626587664627866964721888967101393481665353805101418354482013044564615931686395877,1050912258384876745964017021217931247755238,5394926129280656670787960911542416434701737741766495838184,1017796322570415815792254203466390226587223114773536745,364887933359519907732695522460077662186,124546605803699486307215083292259925652131106715297068360416728717035234264333482899621763553215678330129457151]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 199801566598900588954942891532362430640065527739137179188117837171455509670484962335957010593577073887226282919643331243676408099586105470981902176478366776453878954238920293988785183665718908901657513808401521413183902875547817001740761400581766753309424739804482983263572418684458638754079688787779625513888143040405512864447247762323244289044562802802175546620681348116434618266282118582881111784526733723674969908915412885702542587095968489571766496290809412170321477322092945215646213789888539416794033105128767453883374290041864487313884230996002814122897308872406605479459337910875089188133005664005173941424938469573959002654989987586151105897335858139201401828115153617390017326310376302847871295048008157902675935233750791710990202530792513197220595658801438824361119439326977280675807565408757045166329406430916984701446901801270410820411299851762745621568426129421339837254615186854885516393525136150800227392387986126302808955060797806377326981184399543040990324833364017323750851544619249178427746468365317508116590788871978427289942741997938198941373243428495768638706062108899414749364183133971623672037224754876377860253597402793304635128767090071440053707011407399717956080193463882305507650761188847525459028945962443837064756364442510486791872972639024820800232401396703394638980008714191889143470285057451894390817474160103549559074394178195681296726505968759105043497720279470030032957781993140897203726728904631160176730289669529309937698139084988389472370527273369745105794052508891711814523775731100882214226617996062694458886615536708745792746472996167040064074089913442377152742595216914825814169203849640115178416619261637044242022496161579847519684824119576648786540036691907386949286007304985489748276880575410687203269726189248414587987145794685740375945501888723002124791228307175627274147681784965120923678521709186182216880817603960171962922867468474121473154991903141532187760967705779809788926483213631442649165709363205043943418071309668620780115302841697730907719127195372672745095223291138542955555135866778877323007657701470755200974741009691170884413516544250925655914980722356580195214085119078192320493060652065113284021092547545559963303000067054578025771175403993934010949785294703311095680157739309697916928032396344271110783192111395303593947528585641265075883472950449800827715428937973766411339079732164323058549441466494711447705302275080908741615820310326352268961256639737935381112402906476961084908697099329440786332137234763709062132500933001240631713546367643928064700296116882809448770225591756103405421358227875607742349505626867530682618782209249924962837597355766127669782279345097632233054372401536999299915693754435928545824405443435317732838628307171971490118482674583793)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [985574056089770304440184719162450488336417,2463369306513232750105832442453505226757634267390002,297767923898524738987048302446618910771,13364845814587690340936718302864637510997961252926511751225,38385013234928676509541941939113002890593976726854083360184642555828945779135968341061479831740689423376024465023529022560884341448765,2652194257685633823169860672553444413358871910911636579477549931372519513710086403125163499962709131144269017254137047897113497808580238221387,308768962958695141654769240839640405331096477780,25962752021862662169265993644679255,2575974632821028601578844883887830901704411630905048385382697166667910287790568710702530775878227771870580159616217149192343643742981383626847,35977482434556397132400526019354019118555232,317913134349086468231935497489267435783545331815,21332282148376205239172555490542454286806323231849849153,4736724327786591513478630894235364532546,6462399356009918451928854296343966896092790578718205634332230005630124748198449683682697512334470222338710047112418049541306032418124562973757475875110231933669049737727]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 549366111730000485539705555961678455656569470760586109330023518542332116505654715091238145692042602772776057271982199752085815029531978297359941160390760751555030865913663507670138276694840709761190719617125221767257753404873671027277952297306277554517706023782988073703071922993551306564895594110640541512888104184401818110139297724273579993036868120804544931648657153665401416178183335267836978197398589242697536602005516392029522596362791922457329276215227251584175706731187353296015157269795099049887852343814482319298385324274613674211036702486856515712280180563857007072447324789704336155712010644369309941550868637226703822361448956107401537829426033444396716159133297178566230228803423759897867032015893952854426150574841673328559032222900462810241239500543685679381673433379239651602005833716754048915377796642931664483912576706439106229130234178011213551171383118068098065746992346491415696930489222343424811050292959660157009100920473548556949753255243087306303097600282202589009658157209786451343709594695209636652237078593338188977137865950859109656334669374892716447680290397925015210835499350157874626507129122875866595361020324594452252088748612585626988028029759629213959186789794531139888093082653862571275699262978150403135187412412314757760450093517804603175757497474535639424367871346879962424704953052537186156808779856435078001463833465931823809826704793004487014302961356268905725724875234617508587210644923619572072074992761099763301854040214378965864045003767815439194751447230324341844290350682409459857088240463685456134057918894072667221783459199680617311035318374441330840234213185039708268211674841755110779071253768929064957167826074352386935239837974857925125416442953587269218313840678564900038110270390743323221659905447985533913084273451238296202473985708666784901315698352236696303790937366857586742627656167285328053220060130904012679907709694326069627294981856216624897204047780043474688431895674106148490321608098705134136599423498131021009988060485921936949969257177909348371795193552680777870620183854464882299650606200534273292558307681710909641568828969804790471574556511738588272271858388502779213225782131613005067606485753096180488131105957949020712102208437268555117022981801063251789580919703389570215815888200547630865392805256404807604143889796638286597342301543177167234588337572663195239826755978734553152180288350013786406547711119674280474617274954868733114744128818918560678301768996467845329880247261550847294275117773057560961595661242027893689457797839412288768474886362373209901458110276362904312807912323347178575413949253487723895830631545549267516512063275616364996047207476521223744262546634726490745507224429219673806724444811650743203823835966256967826565715433281294889514201360140845936145732176402366686491050889362112774813325378831605451742149)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [116933333980505469993678699723026270669280420078158,362234426592839871549865009257445630626,4685670560904379456731194084364380168898243822240776366915573885189388586493513999607256741518918722926297194041147050765251093155,8615837084598515163938792100,554506273035526762797588609878532774,4762839590477077917178206327986138760738032496573179409956692552515812680036594536888764768241348713307939536887527386804719297195,173989520115593537323826759069696340187965920407617099037325720888135718989210992382277213055560857193703244572000720754921546416,8451637450077652281172533937,559878120757253355600389289494291125,36483881088326772420108729667962233527575232,37676166691284616340421477379406781850165953,579418149290538179639937018722546996308505455194182160604476924264892719242023073592115048727116194158297579933839695026430670,38633434255168223299830188537816077189410037825216877357082155808942585211794509611538713125434459353843757064950,166441856442468040765604239753819551809475003621173679465212,20317609429012179340412580355327443634461669660211389183,92122473483556238502292437002513046574920453512103763036269887736619777,4601143073355558255924246935057416069891,570896480361783624690214555511235334,29856974733472189069246165207655175,3644650234838350151290476471048,4736722380605930410362078749169836008202,4823762508560787230312637743903353012529068485482670569735178852078151397028512834282827084763044671579616247801953095187158901520,36659106227549324213615794808021286599012543143111797051974566913994990718728552077852142604574333674168919277583081202955451065541395,265862476142304351443135855754046087973,34401264523347548613618440947868456,11676239042863870748044996318398380126958168975128512892606802810188486648256774490134345024882560084795483763193244342608012835769393994,29856974740725743986936139547648848,11676239051664508890799231403393416060420322148996224007854823047977651908947254524939205045260953097625328019704897548303130961880654698,95651750355607172577624192793849902642470914872336463195855107103805468948928936320174352877564780152441893278430561378442348478972978897822,783579138549642500780428287532916477501179263459692266276643310130054895518374721181349093991845097258900841656204039776588292225141668824851424,783579137959074946611471205710773712925148919380263775745612632880419311462006585074042494392662878162618048550013610529921642529542447296521196,27046672672382326451417886015546971412794734688344978999376249778291295196721652942455383010956722352812679586850529805072404085487486218164744573877545538254095176298517396452118995967]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16579639039592436034713131708115069746941323304906051068856493629648104651807395822334959203880997164903651032590358519851148043902660654952787437235706500523608070442642114247944627037005991559956889807901747927698765663586072631178501627494031325235852139833154580861699161984958882095444919272948987822607271644723124168776236503415819827137314921122205561071017662699583506173164803623881225846589662549349141798940566228272032378476538892405013368947792067110675446414552530715714378745560485466611323015109729483409976198561743540033273683078242924099224471676501863018959594457852957136142706204839343490285559128599750163527643849418041319999361524045241387076542958411745464683485073996879598561837838326298220971216070080765526559086238835729781563955376632996789436913876706273438218116258029520707350904683831393947910010116535419725405196444882399249717414933798479265313214754627164775184492783993026432889487365043399840018123594427671030353558559874810636357391895384468657259327494541714427236207905884282099798835581798451279332533390949855450897698693768558780663518954692045749072938878271944657416939551664351194018085131908516309755160381982342436128181162363805816068828452607349976846241087632089234695577892246395599625717862701598283209703338581601109388685999651066360653135130389358033099595378672094001941609110534940616597203875213630631477187181044285362052040852675350359395378042662705349138616392649076109325951755265763652164531985095436566126380233903499432865364492873227823967007373460363540168325233592655779462293078144020654126532170700538397294555593140564085389953928751804541315657499658370829704042637599930071201632051206473157723194635144653880597962006477280833568179609147313831921217690125060947271080174514462044775192728218982903408361173835313792461033472306579752591931313846608710454701497472521677119873194023404065096475329971437861465441499306816399737652182915054966056632905496846678357170311410727949463555859113627132928161824137897085059182004864678771346617106291015656962621026732855708460181849063774330994217864071000038141613631357846695975211656922948455768480438638727126878775729062148669104925481963825947121491429810816916838902886873636058294956017576246987021407398035252071480947318805361751646168850372879661806926887989706770958038159370220744539670854635714623718693345978356738963057393852893261365438139329334951801773769636323362011769405893746082627068482363889834776319158485861929051634336448438469577039053692676809947517807364455297324382664176956931658377527139272875270069303743596812512739127481908278487744593773836189849485605117996922432924622587080437396820808559012324284578878667525698246185958618154003846678021810512688523358662601999966708208395220216044888868743022809724640655550789525558619729433365421602639947829996146770044716341313376054159452165788867933264064)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [281815159173344406041517426980057293867,29856974723800044570458016686973996,29856974723800339790471362243765294,34401264523347696187571032771798063,249909548939921379580945111863378224264,362233209648263652449639572422368470331,173989520115612009569684190816512616197387726771502205323145459217242279983958313576142282645189557229840796999408488476074681698,2931567749430542671314674820451,317876058045839215854260861830085731347832415590,38803245693227757678422257596473444929021287,218001829662727834747757170540064908648,95651750316780996221709309351495446698091274174166562776702188526463833080158319006961598044256350038957436988218655373636882984371633628579,11676239052341430202840445968720197496556262704928762335736102561002349994557748218283906299069473095953720760869101136373760888680850904,1425322148787093582392898756926974050532022828232523291936139711556531093278010144770704405010099277124865241065927335174292147119588,11676239042864366570271246295823298100837096266543265195320055419691831152402017382760444857216721712969608750755610121480728638002406889,11676239042864366570271244491995781501061065874040543767063554102851257789135897564930511539490262358265109690355300617190406801554777599]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25247815296351350939922420080411044079449878575466733452186558340393539792430295298159045195290977596229378026925485164662310234749586237276535756978513651399382494486204761539335847476037723432855655311981399240594530463754397350348531141246210790147643852146298957886597747975296015010255553965057356391689363233785745362555861008392588406074614444150855832857044493012657741597793181859193578494339061811228102923488986169528854649887204038528988096683208974330095448891532363409418185114981769272450606778467902111734567208400822982455140022193122243957721806035324647658530444442356280024741141537890594016939626807678029966782611456360474401696454237929332066729062950010821279747144073391524152739174941391468514634062517739623914912956823744000161040791655786368207152630646745087048096755830288174388815301583527046089376023917296842289970892833913591068553535532288109726245532877196065725326671690653218185535569485135055994303430665248826243622411439938890718858362871040550539369545843302873913897469118020655854906966144287089661571028890274199364654274979783289278029542064010921165601521926845683884954489060083463208222167484605484122025375255009653055483033226949861754280359741055465095550137385710268921970724814806265551948957967504370844538087822260800637112813343755334340349587683525596216235659701559070929267267227834849094258008959932185081518655977852193813758332936589039066385396399466095627175719881487800133484285693077086559954802205862634102560933653955336467357548882578225772233540031014070165909029076572037099247109771306185249012784359125566911773324508679013211267041165186903685783447900825956271815517561389008101996522828602401167436871755559687525438136757456897668186618875822401222296840250419467200231464503191722270504692866984250481997140348682368711778829943245390833098929562788913987179004475500028609439642232471277858210132302599882679898122870466461261442471155486735028546456693710679239821060945758849375974745974585885493199421889460694615194390937717077960321585183792440030002612680253614434195214961309807341320567886798727925894461533045585249200488620343708769696865273700576237411085409873261183528372957800499976405172745741798064148765541899087374965778578766008263582493768386340252148853332353645282673828094349745070795957206042472809567420740198904141935394784993088335862359518880355517078497977653577188758591862829039058027752007116008215206504109884046560905099820745645499680424466357274668319533474025351798613348421802492135781479561225224264829005269984627289270149236678751248360079935505963694598243320427181338328492475415724626818530482014386087282681565333417239361128398583288620137524812327920957539906089237576471300688303529718898137273249232469410757391605012577759037258096964831691235147400759013238547321426714612215423112228668021431722744417668397694346646260016)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [764385595246623955737822897223371623486677460602310828625836460278645106240,572760915008339202055508137424528971,572763808951891156921604470799705678,95651750322326334370319665563747351215232633519955111279116084205160312145898185214871018763409061191765958407477920268534187708064431449683,20721706229928632769135362788909023146341698472265557588,4671455213351513950859350445569371381029866694505474880271603170015721110607758261137346968120631793319399152766185829473768810069,39139179391729689483372759772911603449554518167335841210516134552953476206043171380437421682198802304994654781373950326630726986999383,38644596312481027397035639163773817359196475303336446079774966540088274481496384558785308824032560996779509844466862428865208783054424,1661573151674277964757801140661587331064878809238436004503396040492250875132893070421082302963128582763399776934969207908733128524280538733848153,1689010394792289615228928460064066331798997347601702352508994099707708243931113666691670930822085055166171693321778445805275151748024283428922970,1661573151810698890867863065774098348449952581281334534041746477354430546047655664849186333249230224476807115269537179309687323755303293058917979,1649378821536027046214028701595218792568122119786549490483702895480893937692890955395591387534138458964464041319844184689001980100306073194440284,1692058977497378502502448976221297238154528735018297142936855432038272066934567438483173697536959638257664800143769665861400682892796342720112221,1670718899380281848248176913795746997976251655359524787171928726897403331398966602511278512249447406897657082397238953874247136265528453632206430,2415508027308756684818763802231373031927899413653087,1649378821399606120103966776482707775183048347743650960945352458618714266778128360967487357248036817251056702985276213288047784869283318869370464,1682913229654953692902011277974626553858082116854309830729972308770939939753731311964873457964539172410000156346931948494932479920525673496684129,4823762508560787228057614842773618553864685338021258592086287725343159212353977766677408602102408358540138839268191461227324614242,39017181925188353455724136994835951079734783662489037080382126752241855781675459681301928208893572641018559957562470711275945925387875,313496052594897816786329025259742645113616449625751203021840854234987153273399542351149226895850603566946349647926621672480466532051297892,4671455213351513953865650083420229197877237837500288025572214185297590661353999811095010378714408971859114912034513698404077512296,11502122658976185943749156494594208296650597813285572285577795053161,319665597570100905791987300966253191230432989714079663770787921666522771375157831692367160498107428187512323820001444219505300215854900842,95651750239130674026010461273440811474115061600680091934844274789837574377411242896039503037255989962056336837340643530028872531128854095479,20718694437217847312003195763052415730980318623819736758,13836373154138436550148925238407193248729666531665117969362837189937276706580484225163090291502563361401962490852621108847682040502352641845113235249,38803229741923663077021279180273104057444151,1425322148786982626345554151040709286856270102370452120820105641466460441164260241673587029207580497822010980803001251655407280170995,1390409052723523023266517523841144436605894079945833375449851892,15503581738357131198491428221170670191797789361044016559107794989763121804562592491814417215051134130038783]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 980046678105356779655276622716183628941302356702140355924232058393372562985184341641468553808074648342962721665823510501153128939383039220822086500740486482936809444941560316752342061202310746956345210563172039884841656781430310825437448657216241431178544187131110661435537060319624782008256529721038874186993859694165232760194242812027594560214000013792249962463108193634279305565898751222062321438882856564804920635870748461336239166844385817147618712101746011832290093421974898892530669161110833151197964177011598505840359128994097918459611972851450554747203449167878057124724112626289368115699683496221160887593304154183101092530639357459830924782074518107410650986793865364134136324557096830373790853952535552962419009283328005865759321789812420456101389897160698117273373063334597005934798441973587696697400969102220142990283840637886362486171059834837626162101881786831189138912986966296743684257426543266897390558381571980588143468403309223222921404074068034175242874114531579857246081187688589535859207563825707196308445136209912530038571320800634804365563114001882624800864491791716098744344107210965000429192361081429498242801471804135381189668542619863756298596894488930215790807072877097962319884258067673331672279175025710386471955272746215758848113414440686044435399834458806177214095152233187636109499337408542851138854418554552439631562746972674190270286655402235388454119894532041381122355555831009444451824614826851396510519621289112217653590931519465918421086815760243848280358147202073761886442018121257513991465260247935258649359319065221272347577876029927077430627488659933073311979318085072276925850998027126328885142591783097817029910791546044677808008592830628624317637483415438296007558282503472651847625523581872711049822008686445495830601755269085120702932463593988122878831221211716420859677002392320635261178520629869972054184255036444515748872100549969682901137823729513869310470546675445388299736894130543097269865757286041973385890652488961402294750519146093555716189247473516479537710248266085419676634632324607146051267278623031570521335766010875517553095856741421523757210607069600552585302150192078513921840774175564143132655256852907621260564188535378993045135898950925666883872678728228597191390565187658132169299220384021712236032075379923670240337023323075674641770442466656402494882836309830989958284335439152358668700652780487787958446185719955224412450618812264336083854542023392785097680481559633744255794897301907185931622764294503773927188666179672857392460745222269920484331692082761701199152344117871144076097616630752520675966002871936048578067000431613993723651925171604922629099156758148772872871979175621216255992312308388699695550261048397962383779470202753624834258066729687710359848943561359032025889404638534821156490003363722784459561039911132975947563786467413191523587693912839488217051636054372934858707559039354178099147275164719609051957997681396540822275757)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25962752089563983969351706162407585,27585315107403574456169878897961287,25962752096825803082427698349779345,34401353679209779051058353301924242,21238955092235539370883857598764473506280157694073325441161758518560518250833256765089086289208248574751681067165120314059198,571981269641647882901727971507178322110435902510833996887524625318055654090614570951581670109669397203762178798558182245509567,575617077469994250195963505701358562829492128267137543593590193692064885942414283353620210767087831270423930464695810716182976,783579137959074936454759112674123379895375791307515734443366088950779801184860907811385827810285060790795564756052906679996093274404250487728600,29856974738309073029397391865194969,2463368503615610914025252852891290871146131002337758,2651891483901817737483308055250669215005906395315735808437253613369663436140236774856113653832112483837566574066729163270090604820146465909221,313496052595576638634280511789791393145552601387274996080667229298596492396855538335828846024072353311587990514155326903600471232575810028,1038482426398829167847917,4391781955832158745288043059783068133871,300738741176666288055924442641004359240850188784,4199325962653197797241613724145,4437010450491282843585693624818,4199335635830786269336103496179,69691383182590831029883487758836,3169281252668782003083959249397,34400789154372463027592879684168182,249909548939921379581107241449963563511,29856974733472189069246165207656952,8609122225337430816290566702246038695731276281,35536663515717579442617106156464634,658560318515705160008296009709767188413260583718627835,362233209648263652449639572424784390652,658560318515705160008296009703722559315189636868352509,10348721926234308461267340090456555951942281726,3735443802899895044956975067483499771355669805160090991212077330854906504267180543]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 467886289193650912765049159077597484836770436812580540633881601240240099827274522234420212980339164242467287492998686407368357389253459575700486962406742841611846320282640303813429893809482749124467728050239444994420643143268239257049003529718283289968517196756123841975544401458730333852571062349240691983498344604467345056517741076000364802375487381103761610844044474372787839490904893393100790637090430898539699282068172925730044113601544103729069764803862703665872498146567242917831937212941518125033080479073638045866838440155114416905991759574260968839063657632497497909155339146838446409483753479379521853830487385334801602288856436324311543588572586602531466582029555950776200712858873160838737910402834670160234185009472886507439484223640314104877775912482199248848582884314609438563819339250087887933353432791271568064199385134773624125316659019394042286689650956107040718533706742921093651413598282681431752118401996088477554581135596511703253533776098920022679479780482674103699688621294540747990714275512082576944362444188931892787447192208315645426908751768627281198880962635047606230065565747022828728803375123874160100423165665837314438742001249348955189815899779369905449200779831999760977412085031089039116529398545998320433033318700179967317922178626286267932084382647860686376940881560509605822361561199012079155887213817079075446960453344140309855301602210881416178457875264524972649681407345103227251159715821994208510184788176022623394445624151419476263191511282736578734778989839323592883515866133796376668241922388231925745560956164317274990653263617020497421013762420651483795608593667453363022030552387625277563564340264998057189089044613041667760871385664748070649581844452746358553150159921719784529843798287771226625898584354838075806717425870776580448467429671720883691260808568890301755852196772007341914060569029803075610346753606577385690416909387815238225683149425923982077627264009576025795534269101398507613061691917990184233005309248924306970473962430832175329299863332118048314464814966314497371366796145362577489755446121404492780046691934375344427168250216130131801786900482071709098202431797596202422600787502331379123028180943982854205048508320783264365333633192659136022133647761012476830074136934767709930014689081381347256094628802061964643187432492507745778784354513477890316067141483706531812044951784174703506353517030833838232306078864940033188425579355548343337806073613198536847932280268800888282798263416025010536655117940987200119419450056445555315172914872609038642961272508736290139904082005091242876485425299601300587077759911417031695446151310770146430933578837529615888258501483061765873823865638085910623162286998026187009157848599143185221776539469829135184294538294131328611009772120244733816702861769167831576261045511243454796125656466960426355570666577929465401750629132582028979258117043656711755908816117074586753634405556490169766066339347636722394)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4580747757537991199105417650750923305452029224990548734922029820764041475565557357822877042356866157766035595829561176296752523777,126764632968600562178,69017936546041208619382311561731,4536115777825319220749055142407,26773998929514030035176186486008328,2945651004599344926335928168654102345722377,4199373110760162767775937899019,4736722380605915902956699162668294384141,673534500031469085286045786168582667868404149270358544,1017796328190263517450811250754072688138334700111505938,176312422497402841246179113496432228015948494773064702136306324728868879797185173536747095141407936552984283643774167266209935430563854100762636429844,265862476112593792713751891818421168663,8533844848983805534306937369,39143768241799899635726072829691754876083579855567466045541407989209646916950381043531686053782295441127857884381429410666631393290786,4823762508560797082016640644903358694968507586942262397686345933480878157903996873137760979924377048199593856203864872796507187751,4823762508560787228057614842773618553864685338021258592086729491034184660745894460382011627044606341530221373062638678820436159020,1686018005851772021353231770254296587552687992456704630438926092344348706810063609364812807101999127656171821129531785423447737755173338627549744,11676239051664508739467206214647675083853164204029837546161490073876535709837607217321126823582289349203519823973076368097370417920059956,69691375926674459633988532283960,10015352929669176714010042910299083666136444023297778323296719480525306303129197047769347964487301297441307342781454185927386424095189947159345736256,316585117173155137655116836816165092257581474565232047385091294872017682721173205663064899869057802639278025512258415171151796664486963779,323717222157337536030823155469747682134896172969940360653446562640037014945651173866486285947525638450267291060534327318069688481712548421,319628754331142495727430774810679037391538205837236125383450733905876113877872224815077772591410595125872765504856180011495399580711889480,24978201354536402393896881094274120902263286347,21038363958127922324164563478679653642036728220595748661199427604377205334630508340339806340480303737228628646149200435161887718856139565103688270,39027224730269699848892230491526400322725767420080814251092899815006913482506288987224907791380484667542383868655671872985575630940758,173989520125708776663828261954444857642513557371029450507339617727686927164027730448466948841150349375835376049117936834391943767,4777731859342003110763276339466748467963198018473613429018082682884789347537812220256898919837860040355829641003434872760938113624,20048215946388263435656073983938476744838397737595677277,69691375927707477293315879184994,1425322150109417373482356926704454367165530048996939138712672094101973129223200336992735115145950089123704530899763190650177513957990,4824311515603418565998830327876346656430955739642969252628031993110656104729242181212374263668085251844290453587551038602685295207,21449922604898091531830474523843733323184721526980265728745239145235201490468714301669195767328101310842192249105378811310555823713726219608500849,21449922604898052713777339496415185551158562727576696225907039636831770874235485727508767437294510872574490204251167413462254515630326699247381106,4450267987646695043695810570435403295350,25486208092763503542136033724065996994876883178258213003560384974954726935678838942636293879568141739032089421762131388755813753379990141,737268005475826293978226111810070957700319571781559411043010882177,95651750239130673447445264403889137665795032858678527193783806014686547197077417611137454427463993864625711935108106021364358662714848029316,21724391798527702538227824623042649185157466087981688186594835143317030152249653469619549862280478014364946667633732775312987774342919789587049103,4450267987646695043695810570435403295376,658560318515716057684262861067254671171509228814215837,673537787518096047293191189663702555631484034949327562,39516262470129968998109004780074021378374046511873269757570753715218551458019816361274653495139186437533545837649696371965253027736326,4823762508560787228057614842773618553864685338021258592086287725343156199345144781070641960923485218860259110137578118490758425357,783579137958958476881471605996660867941968210549856055833192963405276426528062607089748394793802678467721471970327026566885082515630051595234069,37641937756904298127174626324312060860440278402079332120487188652500492525119655619103470196255019077622863869456590300554462106856214,4595499056278104435508555716455174559065830327020347406704902757466934297998483071537046328177468330798245224084708659801956133655,1425322149861390226986644933282077797630283804247014856141927184603466854467683418638423251061644527590222666873888136504179400223512,202828753866489009369798327633330114232126360438880387136870281138891360320202387213700024135359491477165677660264943469230233885659994630937,205805885281203815193488357950439380804838875452255641911783264994735258844314865107644102679083067041702560948764209734045991613930800261914,38640098846787801591858437341952351574856240579056316821199901665534189488814645403414364959710216794801232037241396465420875574913819,206178026708043165921449611740078039126427939828927548758647387976715746159828924844387112497048513987269671359826618017147961329964650965788,1707301890204380582611779273994392399537085609159258922326069432714258011396204932963085775470761853914074623771950561944987912422261982027164445,4626639419799906676259383590870674304439026986420745802101744708265925731606251990104833516313651998721560703309571435141594721054,173989520115618166132913835677134566531783399473043959659112375004555206002121222985427818136886977598617057886904573796160744223,4716808941258275329742543088873741553377785025989101431464895369843777093879140659909384960064256958121938449909126500970615909152,4580747757537991199105307544895843395287126522088661387377742273819560239994016949363769204138478844705727019137787131604381051681,201340188159131606457953312474775480945770102932192759749413789210969411058146148266727984863497703694897236016015310336822355021524591815458,204317319573846412281643342791884747518482617945568014524326773066813309582258626160672063407221279259434119304514576601638112749795397446435,1425322148869806298430081121930812273807471061983473258556126148438696223201176291717714692406747439080906944246341420194541959490340,25122788730615700096861371820121994727700062497914553973419639875364407291622139980973198354211259956251708160958998299789046452565682981,39516262470129968972248882779166297817330385231242411537453673845341607737850898744720616085457272635892988852779864769769322081004326,308397479023872690615283346184445540294280685385551480887999825974094289632186811528359089279344970190732346646870263349669342513803143975,37646176638656334303623455234675095209956813693855769703169870041924535385681904358159056127047193990929845526058536272031737618475816,2543518739878983003633276213651034051555962639345540331650746272441635299257975480947660491032005913799535915325983274861002686047791362452265,308362754104560010257807150972602583084731041190607326410471286717028017119758775694898596529252731826632171230048880819971258557705333546,37641937756904298127173724483960275708514151791089770404205692042718247863415231785158942295319579633945731673893429023480037530250027,173989520277012480457983062129596371627065034382535649305926932932608373836331302051016237588981131794593452109815388317170117420,2651891483907363076871549684969826043374192562722608682587944464001138972400484469560778657464787105719832857160264859727507595065296928484157,323717222155304705820669004290398498356947434414354974906349039466575243041290957246993102678385697565798822955161737267844714297498381132,29856974740725743986936139279149914,39516262470130190912673684904114726123679907010639519485028252388461727588270006898918585333126892715429163312040354425272444022532984,265859798557208196424029894706068990852,190366074904532709244760587317419008399210935593871,4823762508560787228057614842773618553864685338021258592086287725343154190648069528678943311737136239972601010445936064044776663961,124242715843538027032569732757770131539221073210267,196734181878692968323995854476166867868,4823762508560814320394351567488014067048551399773302120072276762113795385282361230641036009954019541941080368354457725696252947361,2651903476768495311938210281234925831270191833024213810749734894459049026460713357009422780082454309948934732720119137681228253533478594915275,244594502938448324572290576019828878288,3609991063037745629023641962506359158310039311104315602276820407235865619738969188160341938516695587551602989794021916406169330963013403541526394757661159441943398394480150376983520,1984604361615910437228035294801814028852081117571393732933009891914672624193453141992216562766823031286980321938529799530685016696051605359641871130853504590764293167209272355391042494174178303]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 492004630270607117018597132189147316061760261014464795499062009213775417430047051017285360956555692728602282224576356129240938611127949964509876964970661108406508843672441466155265106147344494383459731041414977398032641967052630621503698528100236512127896254297422336464675492587764229846631728838950503509215734245907328265701270317622824291014979683182426197010723059106183755338676895854781490478960280927878853151995460670601334148761007697634469566084667797289882988261485443082630374058701363795494433686240653852109470121431176383334466779201761215988056320529405045597181197022815210656418017731260687336122541723701060853060318720247768554694950606854535493601597666606039095685289578824585334448298232594237746307917150402188952697296753270209465344572188926721613342099502432809246458358685653545390069431406107707255894597675499609936440608637684637278658751237112219578229960069560409586509977268868327000134812846735623856931877089721550545146296123319186528617214409138644061471573853826729259995610837930715443638094525157487856014606411043448717259661879035517032455711317110029435011727359364782256418800799644862215455909071690872991582961915546941834836727942931912761094599492389835270568755188475975592311627955639257274374796457916970900413735549740933081787772884854374932982973479592384956166445140096568632374702214654598815842722096396460601676784705214633278788003339645214438697475689793587067690470643767776109826731797547200647244571292087845680176335534686375448827601628260334354481655720919220910949622274391593899004961087455294762890025257309917889147115134894419094395174652683035230276567251349385688219847690805816273233706231088132029866233915059818784314531458710517158537726163324346677742419801530124732323133829363070582852879272543949066733584579935604649807264654935803988576434449737519285410380060676692265489082874342350225312450147329243888431515285339244540613028225480043837465911480324637869053837166379922902784147507763967364443357909952843997847274666519094028066888368722608007780173732984827707756309077619590424892337415710585002359329930883062591386449814198577839443353253429194824073202112541157755622314828048094905436900623936640005904150381733115183154321271508023367466674362959763512970342115043202392330939318794698477707534850962407985624906251540985066768869221784908971934776022472604101368851721718954304000521555131619639526882593147117620952659104327603678942739263438259180325299736013810748812924003153979316141540764827991597674618554675785611089458978924083399489357439228926787906336814600148421710356700438792754992762897869958878078579784920045383196751396491506939632476202567453323846330276503163537260375985196053467360482000391042254571326309859731700540279280292909525495933188690387710273245765625211984764908319007395970771605131810803408275038349361743735398743479703333406184542117829275470698136254652326411019508028115890902652986640405354580080985780854032709760880080037378671513065395527134171267965347117001534052652950677696672213029839022234214290912614897960207177747541633392714427918647047414822605127876120067378399790)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36429624334420296099530252088913001,23238743153941193326324049773864168777995889771,588838196845799222175001811862013983626060221926423167979283169597553001767140510270123994975882136967375754705196277882268789,20556035920771176338725608265239747536280749581485133598786113908136717548795314907887459917442222500236360814571558923500548100888152258233085049,20562100337462950398188464897344585972636509259583751222808777842071701798812211201951128931148828300507008296696190798553546471340614112495381631,38268561107775612400674929841277178358595758010955957400127057401731830233568691569927008389292262091336181614972568386795793037765769,313496052594899552058272960686082772640837716596493533398642987640300745898929111680290373271760705027874476955690117291923178300341595284,4671455213351533655319668456552411317152068183890743274697980467411322050676501800490080260141719500137272562182209692700204182678,205433743854364464465577548580887030500254164655067117511099450531837539055955633671666607469466463069537483132664520989789493628496496405656,38268561107775814138946655381010745227281070746258639408392124062134216375864997449968073516992045045091502772719603179659347697446046,25122788730615700096861371820121994728246875179110306954512765432143812632960432338696501463317702607854196410758842280594924746821446816,38803199170247925010986973952662101699308711,1425322149944022223086327848502852363093889744774732546930973605207429974991963268095312399576756285091690067204768763515561127816371,319628754331143074242185688554696000422523642902626861444452046931095377068520957923527247325367765415130369706985267290224392365817310389,300704239262931756275877380398023796158258850998,996467079677526591809877011977851366026427,2221506862813077259319000716559437752183997,35981706056431666090245471240706087855434942,294727530658701816853314156427919849426086112448,1742330794500916325715530794312111070489793,783579137958958472143022431797535723674237728188498951745574502832769600054862502995297439935769382829512767943825929610624816725566753870032068,39516262470378117191262592220428183854357442989494672931328926103371857136691914117775170049047210863942003340108893250271083417939145,364227619351339521777240319004015733965,21238955092235539113994091915875635793418852416367256620694799876273366579428561308732755819887259784126652069493399284198672,69691372300930018442830211558673,11676239057079879235796922737206710121203072220390673696968579065552029832780737739249132512909471980370704431239602200542675577994325266,8589247504806682855256206611,2891189866961377399009338745018427251698964,11676244604451766917495693871604300580699922163571195743501136811912838683052839712932740678299382455210745399944725128141621794655284502,69691377136633296910143003405591,69691375925493147428529279970584,38313243082525698025324901408893797280099609,1425322149944022223086327848502852363093889744774732546930975482536361137899500533924780909014695102279425575704695849992372229352730,38313243082525698008399644209923057177963803,38313243082525767351176026633343068502338844,38313243082525767351176027209803820805762333,1425322148786942257756788810292231817494798223554216974039810560376775627910110016517392372937013391471003401304111347959836532911390,11676255695807712820638152054784279046401373708384826900352392250119060174226393502714304315227102127862270528895182181585044909385166111,1425322149944022248945547788865002124744444004834118799781824981964810813043886310182070540067183942550579955593586695416024668417312,11676239053018351363564412300262127833890702333978895419813975122479256206807415276611968742911398267739286979109623246334909568553954593,11676239052341430051523197734935366558465144789194609024480786854782836573133995588689452556352109247623237496090879968108909481215241506,570911791224741243513593725497486628,2618770896924206203206895004846867180012978693338489121396882062573844041365489803148595872841167061727585668488159732586050203241406804372778,26937060402371098808935611470589227,319628754331141917263082105348891854347781491713260175202579320209912312453927968446587884152011142814937385012904480136620914893501082926,1425322149448230246491837571772316106038918962182000800457527767646173845083610877569033985446175746424256396442607063588987937598769,1785870989814090243561679597899646721174834,204621425512695762023008296170535939904626076265779,265859879558094800544794316312158940645,13811859503937716398925674661923197645682742037975560559140096898449378678486312746128059111763772468180695729326497068434988154691675753446474100202,4594963105090856704977169531679780103727596536573272735969872125209832670986163732834411527073275747865165024504819071800311918059,1425322150109286215282086170724231414071690002010405461170728063360622744088978374404169044873851068426249309328911904242704511512050,2526107681624566436673666314917123259850313064233581576563608137488072065914990161992215378349958892726624434602710950735878478045874428685820,95651886654506026932425836788831782551283428781421400013481347604449578607648808927488802059341220796667153805101362723435979941476395232767]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4826039474590923204954566445781424939888922369071111881938492522819156224133413994502473166202730016512067759367002918643007416782538369213081108734982111164535510674727203872605319347399825436389972615776955900664559159948794752764660070545927260597028005560546373874830377721265249268315051999296131434492974101925582757233618247974477394779349169315407492167886001718587907304521729470000505110851566448127782166169932975868147214046664318611664652332687267887960576295496648502668262061058767766391499377057868976490540168365525662262310095159130191886732631205676560092477855220577814725749329087052611050289795251746163472689462281104019301138113024958869667979062728331826490949803235939411425678057005589770870309694746237343876863963161986255161654425923677694771072077717933387011836547261283300242349855847383230763519690796462814006362136864197670349185951333428640165793973895343393883332305857224305335126884844430216819685474689947749756970314506750995191500694234560605220419374661005839516581953323947723095179024145134811418933369555085581749139870275295083275082003760932809191374128068163233252793369745705458216474319454535950543370238054121713415496679410441444977022547062896450043909809087413321754349422933584868226307625788665744058215193972143078263220921484450676379918338407944146016670655885733527815961540216792482519058389000532742287951670712153290233871977852081716141662811465413945786907315687404665951583087753882570175179040878344506409107497197157962067708887649863081925595928040595921784735785467854556211390747619245905066995142633421966080012005855292064929293041888122322158265693951998382866048135587092689465585733012453276796925464229570555187373298604219896278694699311955626790770207015268184660328453534258486230472165410786203949562633105540406112207472552111688640044495308270225571998661129356510261468140193580783613246223959871615122394196609727889535105715819573595145629563243139703341117448872895393621860091317112050770902596820889561635985138589960502183767654247459212699389922416261095000633419556167010338351767177767744805180716275284253562722818198664904838789083204002126118946066009331267760134205186293211726793212640759759212197271987869280001174548966227175354749806513385629034679399893157350845923546535693776390464664963413108018386898170250356404157828099720936558803404330507097704617022010106528804322835507951449405020140246348337754780170788920282554644890518505262756271562590209922302353019084734970569978226589896791567000977452468315325255448846607922217768053435290498045168994158068364446379429584704914727016961086067190538850810394831131543615280931847333877866492530314648252310369672781959010400320031361493841561804805597659012375991901540069850753002993386571907067225780315259580740643619178825372617576913551582171970876221346029491647320484916841788773726251228216308582637585424159989450684415112715144290825077587407259550240072889303781612893400609267490134530382836369630431413814029)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [173989520277012477451426534512235280038048095948535822896817390546950214924863540827170897476962349230876689136191758103237209676,1425322150109286215282086170724231414071690002010405461187011767661857711847548539478376001868056350954416262316185624691531097157247,4473794190235499002244254164128148514075056556446959475882116200433912523850514817597582084706561112245564009057031508380365205350,173989520277012477451426534512235280038048095948535822897921723887271173050973553822672486277303406298143254996670589305712914372,783579138685924765647465083738292596805994062901490284194142604093956602181533124447113599916741631602912496947342582133423456902686057189978063,169524216855498328057697685109154396116531319785074690254512765847980426237230257715873303130700373205806982643564772204016333589495459707883937181652,282481315050366579548214552828568023002,783579138685924765647217187749996253581387094660977995054206952337844996724301381148885697745028014848228050993427688901605610198176673430613992,173989520277012477451426534512235313420997655553924959912469707083081934732800745443438684997230411002654440551246653789317476329,1146362697569481269134188673057145666119534845240389170482776352667477840413616053221752613810389627227987593733235111724500896262885606458241002,6297455227228468270546280884570636101666163159879116723381963110822247259319874034449995207863433681832371596926410713074741117545989385099565418847424347049205224812543]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 10680268859130860006104678367527294061245321379744912296289321075619013648363847209999576842192390902596747457521080051832051172167486471900783786160803750819922924213219997381575475346300818310232119066872459087716967482803127462987140232032224117226198119332586607551679776532171738064173556635210149255669573662751612489970500593021286098835027654392184211174197533148961617635656515677047127104322903216332016615591691449041831425872427879960241126095447964355100338082617813019174850673758922735152235806426831923535675549933403798067480706387045809792940522798685505450975354418744834991622554382697594674238171841004343340928103543509929793724492581979282783639579527932803392976286775077958648824247908774961403660868994500471180385974772602559414653489334883682815815692015804162841433436902267565570875877352562633185911776967297926786336259020870610727701068561027459126840245712631552548487331475472768009537021189003865486915691152605161998721668806534246820198452021670469078386843792674426171621131907417949777041745981265154821099294098397396560930657199580031350386708031038832957260436259880070973003208964900957253893154936925111525004267177544223413949129756054039508993954070292100646978750035233771057379709688726752280132914671409650057682388706683947008652205583742723289329546255298425010218622750281145585853915176814561266962098978365163149012893263508119618199074721682034588121515501385191070874154542391325766150100506591567781212767830207054507477674495828237642602834596502905838491507635647848404474136598645496197728452969572645429222611631505231653190070165385608875758884149678248603431689308340888169535603240951661504441630611930248178127497800388852811464579314437222143687920921995151617788450310842288875708394552129833850735994620149778896488895015484259975027468780859538585470701898253600322817615816225803491238787781359604531506500090070467294910459474688706068816828837098057084076374925635684902705930088507829755447309044453943970786491493315780049630415645840123665889067389474681572975982222925338091110563911239664792245383051827787788261052088864217477296882222656616830552761421013299503134073567606510121264555601049254456559532460629131307495684247383567493795598373444703239092071245079832267307059886305692157505407672191339167263234319652914943702192604544094317083614356568187079414503161646102674430820732448690236572057358517866869801148826246376935968981546837781561205441696617050402639012613666121763515890657082100459820696677346823054558143207984647842066558511930549351818284487814997937158280606434718335602884908034521014515297387443876752869647589309235164296943923688550675906925536353300871518440685100021290069473445690933878995534688362866943462418627007643976439254456822319274126711359664739219159890628744820635722671457592)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10873576073915669069419865026592043511987023132007570421823247069284,21238955111939999688894840638700595707769542962467751818459154119500586994372609498381107376915066448161097091028346749432132,4671455213351515185629263896640280561352021241571772143570197436733196449913968560307999870824245399699965584878003064593333727558,36643776667020804777724743697229248476499353480472956286003819800697685569908628075085108443592230525819650119020468652396002832134471,24544295487223261894673107042539804752538274431038612167424841731438358223044237690096855214280176939350706340335713649799496,25701143432606196942838958831597154072237982626226104301172977123168568357707782545290936332549678687833990961379504526831945,26527463393594007691528852966638117872023488479931455825278788117261575596753171727572422845599322793893479976410783724712266,27188519362384256290480768274670888911851893162895737044563436912535981387989483073397612056039038078741071188435807083016523,27519047346779380589956725928687274431766095504377877654205761310173184283607638746310206661258895721164866794448318762168652,27684311338976942739694704755695467191723196675118947959026923508991785731416716582766503963868824542376764597454574601744717,28180103315569629188908641236720045471594500187342158873490410105447590074843950092135395871698611006012458006473342120472910,30493799206335499285240344814834744110993916577717143140986680888908010344171039802523558108237614502979027248560923874537807,31154855175125747884192260122867515150822321260681424360271329684182416135407351148348747318677329787826618460585947232842064,3022383956111803790477795287475030112700000445146095922505073023294376907117566753040795025075769214593924964163595364431220428616019,3022383956111803790476893300310216035508580893137673128417271605491843406614636205193677418070554437230890395211105597971239949939030,1425322148786942250367709956130831428821735948390867355572320792224242523984515129055473818163630910781574148791588173486401150628187,4676909069105394925903251599885962686812,4671455213351523804818119357932608247392043147987292004763162851049655063603150739059637385839066646570708840953299491043206607198,38645644186176244959849319710054204610948426188509750462615309285097804873726562534701510036222208027712747977410354065428088182911338,8609122225337430816290566702246038695462842800,37641937756904298127172972840245854514324411650419789452719743013750941587853183746855247230529040341031394638000836874101494670012883,3424326293974403435201646973657414120495711053293963979545417722573280,37641937756904298127173874790690056277741019288408513791802388897727936992944420584968420324898040069290986104367252676248922581217781,1379331386482534940264611605494746662240857564682454419944652948246885007165377497842574767137080811207507065427606541205564997674137624407819272646144505,8163058316718297750971202876062291514605711869,38645644186176164264540629494160777863474301094388677659309282488439496526429505847814571638475617937553509535293642632650863388242431]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 51173318915938163986381109687511874816352302707198482077270964107302410822556496741385212438088091900891036506224105081962944896780925154789500841259588666990522278417117353949951138939386122157619596888818563019222830307940083530554563900192163727642164272813499481543295167621248414361941244874331375901320274790182696846210041271778971978782054934942191761385057518348835027226121469159862065063715884909999876280872905211967009816511077883948394718082533323528447227614836460341479621080511502255902684869210903923781008012367275433699135452978506942984011039783770495286156347863043035754144055835940790401385602207040620241063647608126399396304182911055964344813624945051395459990507858270452648151684181043305209463023994224503168903240864361216718767528248129463314626125804284435171528499879258940895912722355789474949053218899653322961806423297710596699960698381253931084784690304964120137939731767671262854986229004991591753932714789263930614023670676085533312854973684375360577713109673851672428725652516557542798434998347787397410553274384735569077933713512675370743211566190768475417748995506561214832682983580730801346828344825328308652067854242061701519470821624762995448817673902285661390615553879325277656600566604853989285924571991870901686752227365124441244235909344412963883844482656577593918498776061675757506059342655451357818218035373347777142803632928107388781808852685894024386872868198534954185082558990581073559230361097175482893625406858972462589419469418689405885205619360942302252843531745631946534381204023139319697833223206090972272365749556525177604068679795739190338122925061542018497306111343017072315409196108218886829947345265920702571129720513669446635367476408545638697547152989222690300326716576334349690711343935966044857872909000473805150792529101551595842307808714487236082309965264326711002509256895524846109997621947269419234966152032781458299155319273454519297853980948364758319276299050155739471464265757152991004309474188022677952289807066949842148330589002806072437349351821831472345262268028877468935530072147542733669293268919490157364650505960554388460241898641884020771149520875264846064386311517152859375926487591443741374772416612075608191552145634765771882344130076002468737716731634067028204891024954734170324948816058218931176863149905866521622043695032869750197009880649189665240137986424658069978056327627004753910828323046880057493949755312769357787622033440107434321293153289600139287562769076308178453548580643992707949502645487603569164069549607010825803358491489080073561082658028444982085919481342720113222086171928280766217221470671240208452492593190806652264790997702018256021940247146826604458258593930802896683809121976018159567821365872045739349317225113877161967846535916874490176751449643507034131155129930851813658145312658521110319420622962993533747362115971239472570271277952987095081525149872088623151255616806521855428840)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [316585117173154063207140218783175105825836736900318363680918891571681628489208748544386317908251088535907276359048428995487769239467700742,34400779250852148744550680491176457,560908582164411218869283390097629407193310124071182286464506757997209357087406355909009750834804166182565025997139040993915408,564544389992757586163518924291809647912366349827485833170572326371218588939206068311048291492222600249226777663276669464588817,52585105802524981734121299160921933425255514714059463401964221920634882632520835229559015244574251619471798364828179291022214312266632797312695511659051,783579138731363277948229093779726013417088199794769792919251716625048819345418190294917415918895503247653952684078153567172583302709976995312214,165902412019195471670946948277115038089500592132167183741737,36144696122079058103001531131248308033951677747585418582046369460552946358755580300264413047384412374822331620219854161885095866250090,1439643069013172287785448935502040716682630169076926712593508224726247257754230043159342683125123062627008966621170140841559533296540711242710577041224703]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18548130606952400271681659110573072177194800720837748355666837811442357819795919539865493575326888511192293652251744345444739199329122562502113671458785063244827318783955103393360495189932967326967966826520304649314811964526628724350959754859400523192485187637520251230644987225916392868870577423189613931680500190722139252422103210334052502552356553140420365987988726478940053543628589270900960691084585879482734216376282578451097681896274103127771381724595597542628646212054888312300445609755180441206970643359168947419565926362556679700908598826369047196460882219043409125344014527324604795365291377981460655188538158294689874130860497885303494288504595245534395197419458845084829979094576269471785592330051438505652282487263318886988941518824140833011242079353267394638634102373699463391356261101993265370697636083218303970289734639372259577632459889062579180757104953729934210310260666472271213107779538721247664373548946370488528998245417668323373578773110297355547148284312599024477598929167490490725466175550158151652448136868157299392383928827066400151986044755362164408267723172066805616173569773740802893608774389667541236992319862619984093853604623672683597471717358589048731107597440485799910876399181413074414977078643926558812985509711877514906259183894389512773122737725436473555945013247581731836161462932361562734735523486885478579901200511862805180971851188440715004979210215696912554016205129575432912730657587648164846884298268473461100623147681237170042993008436704132488382707257042868778722523613368701163663689661883916612285916455321779751294486141101666594732521622512218699996946910343625635204376240299084411315679629068769398895704621726732345971475212849038481369051077395444402117633979027576366394556648980223009950678893067188041024860026581823213440050792112365486732576431488151685306568990341265801338777909513334502413635614031134868115440524791516045277233090219935112178120260294473840662454541512804220515687654540875959153729432659904691666285896739779446063151352583570797198372906069499446971723005714527034867551159027900173601491391970058908854151551981789330337269713239077323889021654813564068477871654109080167297321356689496994392818629210966804409073438618576850803027330075719306133748057345708157791173286538704681512662689447063828348580396956873362957898902335225019154335295615172189659962686817207536724493094818437883876869756076945943707691278255846770857927812410052558670738386164376226061570592788036382965127267183391014384370592976863027690462296752726318445186741272262286820699855739563919899133398582647671578329159461280790945205047508130892555170759794984575055427850770277656426520976011106724826429745805985073813673540080753558451502233632915816296803148182309503523491475648440985941042209890864594146297976463501450354)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [39017181925188222322153577313097150188938170375153829980783608092737295366792946494594991559576599760550228529998282463367229167744106,95651750239130672455780597437429932563723558004473736207567543733406605027826960675978625479472750105396922640385068096684270290941612504171,95651750239130672455780597437429932563723558004473736207446097283962584758549490426157850190272627093657097271612459500975293971273961550956,11676239042862630915012279960623771064907660889217984769734777617325815624280907003340764734903586666652363142364803769018469333537502319,4564356874852388021574080724272577723572274139507070859534707773883755859774788253113058120770955953657896413984012815648082211953,39022727264576675780751984039097663994615781630760861516838494508061393371588127619434946555452371010333993182101104951196828668376179,1425322148786942250367709956130831428821735948390867414866917732647669865516746510371189554040290914650920206514387302258415673390196,4809430484689981279787823762377220947553378521824760318100715264080233955962721576506503429351876821067086327813655737783898190965,306399659602470878676362714876669456274432982527291341396976227595571457269919606313947471745553565717079168986363603229687369105814959222,202828753866489009369798327633029464087793745733053007418193154286284191117577530424435614563660619096574872383032927739692746056784909808759,37897023368763413094257042883055604763769110027079463385960889123382078746416827882452122747737397634691618036537740475727684581831800,173989520115593536421839594254251883401090814012557057477767392789320859044116369049252918226759862782568330022082539975159690362,25168216150884175527520704558078287833423687281586196206477762979262602132845269636479349259285954043991077224068563957791085396028929148,25440780672495606797767025510733516306001188694118013258202346700752126779747474061294944459929634070386916749404974551802631016346137726,24759369370500726861763029384144981900828818186056970416988521946541562564153771158123166821189728631820732161025904700216953705223795840,4565710882740462648266883984802255846854602669398952448542107555778676661436688027827144564571239100490085492684043069741728904321,4626101485444752574982200550349355750787673710577474793270423458365746672519157798178143785488326830968550557012399934170919449731,24941079049541798374224040868113286416438174356371409312639797292018652355309832785439914555937902929753338936066605777186855833019987078,3066746671217736828230147927256505374763563886343686193619999278781677347539526215162317008568220670480448654586488055120503536465032,39022727264576605172360036963443830476994096117101551331341881109877549037375713642779281862553023694110537672181992217512762474083465,39022727264576463953104047055296552479162360712456374407190408349869148865230415000373538050852649592632210202098566536179695627646090,39022727264576685867665570536278130985483644727548300479099463315668873166765636050043912733861388740993149354873762786658951285027979,39022727264576605172356880320384704238009519633427227675793437402434097208660744154805724707574056564575859350566530414684827136668815,310488127426633667435702662799106734755425481030425087431235307486399384566882187032455062730970607005815101179745502864711448309432169616,1425322148786942265144664972116196669797118242331144540256560822528314190578572726346833639388009006892209658904910142987247716250770,3111109386323669865983402554202794714018546879549699258822726952071511288464416225130956599065886903730006913961870512269767122990231,2568159662857411038748007869527942210678546325737777900404247454362021622159564642111525257334080122059407610151805101575186854883295135642776,173989520115593536421839594254251883401090814012557041194063091536250943209205360691422186113856274983350941677327556169858921625,2510022013850457812278865338988732801793135372871994505952467243194710885020621585126638672538548269489906860349463946509735681552560255251612,1425322148786942250367709956130831428821735948390867281461764845864967726769834834713149867544093402069453050311307434292068718064797,319674181753443140039885702248464827888110236007826879990244163111010074001565686040782105008858900560473462323433804631392591346952942750,24759369368469053802196145483520394645547894189340242766565599708396757145514049255001490624243127964690023143779942859819454154282218659,1425322149861390251615454020358685235856627621726080283002548971257583273954696328869026401666725853710627580687203040357220639421606,39021679390881458217938303492817276742863830745587557133998151763051862979357949643518745343262723979400755049157613314633949268522151,4473117268923438083218554347902899258691792120964848407400612305112210553504575593294578512784957013340612985794619378218548966893,20145129265508126498807817068774661819430503984057221674713143133662693769193470943035114531305299245034682024995606857314546584959319394119431679]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 61740409798836750476097785519437718452253839855586007909284229128541922862949826354357306963561669861224322520109837567396633305240859089154005791737893594221864124095574340685635351494918590398260417015149757779248743902434791908966624477148965870134169442053691941418904437888983192784657762062781474421892724149792720552054894022077674878014530631312741564095330134499894591972520705321061553328311097063463411360523664399373721293941372231778443017511460304528318357101485851519682289625790243996772197991215674908882657565191501050094861941626203929474917136354888481237624621271153806962243176372476875958676085431528574462890551064951327972595914566002913778695454608469451417905455229343242637089193176914166703939581795350390612913699633531036446117162643424062005698139010925092420695244858225197199190111751923878121525289368835120434036547154760954792905839250180389380499910187164350939257096094656605260211238300416885725511080771108649975041616931231907556858785593477536508935140492425046112547583833376146805990420613852343024245088454896208494020042658919613885571361001754927836713802759441263308697342833256660090149437216608064919404387223882780253015174376148103079346581330192687284171590369078242936031776688227805622217042944380291642619610117168922568529713537660171043471485709297859832939872364973747852046527951754420258570554765585593859725115473846301411217832399545052587587624835633427703323370996833870617319943293607579511546217099157318266767935866538165204278369285536539767130719966151069372910437101842597098242586568860195418602644155166960833215270388994377304213731823929321178580749573124870251319216867596303667026648090239041072989446268394199789393941816196523172840108599409944047298932044610245355064781332639767705663656325391826358841728136113108755793520124294128296841102488604533823081187738079239990912499681995758076752643417206912098803557032433697520456799635539946447067223936473959638797880733880264989877586677700698695109485854871464525606955923527543561422571486005261603963333979871457461577368961156497714760562201489130291482617991206089001799590840653682397786671076490282394620413037589626847835536253668400026858057440799014805757082965384920950109099423791012309002602474442549958037015065409826872112213277080660017278100360496837104402112975864449313087374668575547071648788729553730807811123821350523517208938513652420144035547394440141113736368537023160879916438469413639139575824620225414032336631160268217125097098980924746442896383749284511133954078161775530879406430563774212524369201953362652238484724358342948562494186684249574079964646447051057058289600069045570977313490631015372994569962305071505886828083556586277707292174247072396525910558200077265180076889474020784119261331159642712539702268927904338218623780367147889672763698009237671402670355946870328582478148379689936919841710362246459212361058727940575497426596660061886596977585456291273642556663614731629837209009050648853786801879845553082073649653703571240711009397747212354525146790597540080374559840)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2592645885282658583251231823179898908750575989671901482255206876043223396178976336705776705746989383882593906721472755530]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 331 s19 13824 (Replay.Compact.unpack 331 13824 354939065193806847564521061196318978734770962448977706130163089612036215099593390703444118727750718789315550723213252186917904520965006216741664310374264115229688056997800536345098887524150310248807239726618570204845304801086495227031451564657635103353974995005597976703723999635973003250953938282217996250760484887843700395415994692371514848779894462693751871914246132864407965184361583869255511747541125383690264282797442059312847607209847318401239988934360455627741267225133029982401358677802528291367235611313309630874667607171162573068002363476766734670073180787161279048198746978630908651770458682483765431289204283402660883432468948436266896915926552379630011426637245346407822894819399058168240262902235939669340156840493174254935737339178791793518064487317249819481815184454315055676814041219961081251309278109894239710335247872419358825732986200097475198236454468319706987950655908279856686431993664367940950874912714063129277504668761844780648901254853296717556675019050890869087719748332808016336796459492728731839395090212460160003624091149810290631148870585450376275482523788738728337464261159281746709841685163901323744993815480112761071545311900432070284144953595891004326791928826560760645362371145006881864389505082612001856522747402989428025682218858402922218193645902768257385150600839577863042065994755365267329684111137195224775932735560635136645952884712816007608949494862063043124042470875188444623779081678604476377115475665226812526034850520298861606455965300445797360227897267940218203112857868188181827931479311716871096391188469796571849033832412322452211867724388704313849745116219433586636461042947405419036433695882352113906337918697399290523091011259704416153152645668919978383410169186769586483244295009954140283524273826461415711951466699716594085844827299435821770494714065545042528336330006740446145199134648318300156606176434491431383615720326331945044478128456592546247598761228793070483725063766120516246694619030433039876332705932887144289786892256376)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681478978121002345466765299623136581315330222924776491141074552476467816 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14154
  rw [show get s20 14154 = 235202681478978121002345466765299623136581315330222924776491141074552476467816 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681478978121002345466765299623136581315330222924776491141074552476467816)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b8 : f 8 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b16 : f 16 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b33 : f 33 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681478978121002345466765299623136581315330222924776491141074552476467816 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681478978121002345466765299623136581315330222924776491141074552476467816 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=16 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=33 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=66 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b8,b12,b13,b15,b16,b22,b23,b26,b29,b33,b48,b49,b51,b61,b64,b65,b72,b76,b77,b80,b86,b90,b102,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
    exact eq.mpr (j8.mpr trivial)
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
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
  exact block27 (plus l z d) result b1 b2 b3 b4 b8 b12 b13 b15 b16 b22 b23 b26 b29 b33 b48 b49 b51 b61 b64 b65 b72 b76 b77 b80 b86 b90 b102 b113 b125 b128
